/-
LeanEDA / HLS — 深度 2 FIFO 的 RTL 降階與精化（roadmap §2.7 P0-2，承接 §3.3）

`fifo2Rtl w`：`fifo2Step` 的 RTL 實現（輸入 in_valid / in_d / out_ready；
輸出 in_ready / out_valid / out_d）。精化定理 `fifo2Rtl_refine`：單步 RTL 的四個暫存器
== `fifo2Step` 的對應欄位（對所有 1-bit 控制輸入與任意資料）。
-/

import LeanEDA.HLS.MicroArch

namespace LeanEDA.HLS

/-- 1-bit 邏輯非（以 xor 1 實現）。 -/
def bnot (e : CombExpr) : CombExpr := .bin .xor e (cst 1#1)
/-- 1-bit 邏輯與。 -/
def band (a b : CombExpr) : CombExpr := .bin .and a b
/-- 1-bit 邏輯或。 -/
def bor (a b : CombExpr) : CombExpr := .bin .or a b

/-- 深度 2 FIFO 的 RTL 實現（寬度 w）。 -/
def fifo2Rtl (w : Nat) : RtlModule where
  name := "fifo2"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output }
  ]
  combLogic := [
    { target := "in_ready", expr := bor (bnot (var "r1v")) (band (var "r0v") (var "out_ready")) },
    { target := "out_valid", expr := var "r0v" },
    { target := "out_d", expr := var "r0d" }
  ]
  regs := [
    { name := "r0v", width := 1, resetVal := 0#1,
      nextExpr := muxE (band (var "r0v") (var "out_ready"))
        (bor (var "r1v") (var "in_valid"))
        (muxE (band (var "in_valid") (band (bnot (var "r1v")) (bnot (var "r0v"))))
          (cst 1#1) (var "r0v")) },
    { name := "r0d", width := w, resetVal := 0#w,
      nextExpr := muxE (band (var "r0v") (var "out_ready"))
        (muxE (var "r1v") (var "r1d") (var "in_d"))
        (muxE (band (var "in_valid") (band (bnot (var "r1v")) (bnot (var "r0v"))))
          (var "in_d") (var "r0d")) },
    { name := "r1v", width := 1, resetVal := 0#1,
      nextExpr := muxE (band (var "r0v") (var "out_ready"))
        (band (var "r1v") (var "in_valid"))
        (muxE (band (var "in_valid") (band (bnot (var "r1v")) (var "r0v")))
          (cst 1#1) (var "r1v")) },
    { name := "r1d", width := w, resetVal := 0#w,
      nextExpr := muxE (band (band (var "r0v") (var "out_ready")) (band (var "r1v") (var "in_valid")))
        (var "in_d")
        (muxE (band (bnot (band (var "r0v") (var "out_ready")))
            (band (var "in_valid") (band (bnot (var "r1v")) (var "r0v"))))
          (var "in_d") (var "r1d")) }
  ]

/-- 具體 8-bit 實例。 -/
def fifo2Rtl8 : RtlModule := fifo2Rtl 8

example : checkModule fifo2Rtl8 = none := by rfl

example : emitVeryl fifo2Rtl8 |>.isSome := by rfl

/-- 單步後的期望狀態（以 setSig 鏈表示：組合輸出 → 四個暫存器）。 -/
def fifo2Witness {w : Nat} (st : State) (f : Fifo2 w) (iv : Bool) (din : BitVec w) (orr : Bool) : State :=
  let n := fifo2Step iv din orr f
  let s0 := setSig st "in_ready" ⟨1, BitVec.ofBool (!f.r1v || (f.r0v && orr))⟩
  let s1 := setSig s0 "out_valid" ⟨1, BitVec.ofBool f.r0v⟩
  let s2 := setSig s1 "out_d" ⟨w, f.r0d⟩
  let s3 := setSig s2 "r0v" ⟨1, BitVec.ofBool n.r0v⟩
  let s4 := setSig s3 "r0d" ⟨w, n.r0d⟩
  let s5 := setSig s4 "r1v" ⟨1, BitVec.ofBool n.r1v⟩
  setSig s5 "r1d" ⟨w, n.r1d⟩

/--
精化定理（roadmap §2.7 P0-2）：`fifo2Rtl` 的單步存在，且四個暫存器 == `fifo2Step` 的對應欄位。
前提：所有控制輸入與暫存器皆為 1-bit，資料為寬度 w。
-/
theorem fifo2Rtl_refine {w : Nat} (f : Fifo2 w) (iv : Bool) (din : BitVec w) (orr : Bool) (st : State)
    (hr0v : st "r0v" = some ⟨1, BitVec.ofBool f.r0v⟩) (hr0d : st "r0d" = some ⟨w, f.r0d⟩)
    (hr1v : st "r1v" = some ⟨1, BitVec.ofBool f.r1v⟩) (hr1d : st "r1d" = some ⟨w, f.r1d⟩)
    (hiv : st "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : st "in_d" = some ⟨w, din⟩)
    (hor : st "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    ∃ st', stepClock (fifo2Rtl w) st false = some st' ∧
      st' "r0v" = some ⟨1, BitVec.ofBool (fifo2Step iv din orr f).r0v⟩ ∧
      st' "r0d" = some ⟨w, (fifo2Step iv din orr f).r0d⟩ ∧
      st' "r1v" = some ⟨1, BitVec.ofBool (fifo2Step iv din orr f).r1v⟩ ∧
      st' "r1d" = some ⟨w, (fifo2Step iv din orr f).r1d⟩ := by
  obtain ⟨r0v, r0d, r1v, r1d⟩ := f
  refine ⟨fifo2Witness st ⟨r0v, r0d, r1v, r1d⟩ iv din orr, ?_, ?_, ?_, ?_, ?_⟩
  · cases r0v <;> cases r1v <;> cases iv <;> cases orr <;>
      simp [stepClock, updateRegs, fifo2Rtl, evalCombList, evalExpr, asBit, nextRegVal,
        setSig, muxE, var, cst, bnot, band, bor, hr0v, hr0d, hr1v, hr1d, hiv, hdin, hor,
        fifo2Witness, fifo2Step]
  · simp [fifo2Witness, setSig]
  · simp [fifo2Witness, setSig]
  · simp [fifo2Witness, setSig]
  · simp [fifo2Witness, setSig]

end LeanEDA.HLS
