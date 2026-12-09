/-
LeanEDA / HLS — 資源綁定的共用（roadmap2.x v2.3.0，C5，範圍縮減版）

兩個加法運算綁定到同一個加法器（時間多工）：相位暫存器 `ph` 每拍翻轉；
相位 0 時加法器計算 (x0 + y0)，相位 1 時計算 (x1 + y1)，結果寫入對應的結果暫存器。

- `sharedAddRtl w`：共用版本（一個加法器、兩個結果暫存器、相位暫存器）。
- `unsharedAddRtl w`：未共用版本（兩個加法器，每拍各算一個結果）。
- 精化 `shared_step_refine`：在任一拍，共用版本寫入的結果暫存器（相位 p）等於未共用版本
  在同一拍的對應暫存器次態 `x_p + y_p`；另一個結果暫存器保持不變。

範圍：兩個運算、一個單元。通用的 `shareUnits : Schedule → Binding → RtlModule` 列為 v2.3.x。
-/

import LeanEDA.HLS.Basic
import LeanEDA.HLS.Semantic
import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-- 共用版本：一個加法器、相位暫存器 ph、結果暫存器 r0 / r1。 -/
def sharedAddRtl (w : Nat) : RtlModule where
  name := "add2_shared"
  syncReset := true
  ports := [
    { name := "x0", width := w, dir := .input },
    { name := "y0", width := w, dir := .input },
    { name := "x1", width := w, dir := .input },
    { name := "y1", width := w, dir := .input },
    { name := "out0", width := w, dir := .output },
    { name := "out1", width := w, dir := .output } ]
  combLogic := [
    { target := "sx", expr := muxE (var "ph") (var "x1") (var "x0") },
    { target := "sy", expr := muxE (var "ph") (var "y1") (var "y0") },
    { target := "sum", expr := .bin .add (var "sx") (var "sy") },
    { target := "out0", expr := var "r0" },
    { target := "out1", expr := var "r1" } ]
  regs := [
    { name := "ph", width := 1, resetVal := 0#1, nextExpr := .bin .xor (var "ph") (cst 1#1) },
    { name := "r0", width := w, resetVal := 0#w, nextExpr := muxE (var "ph") (var "r0") (var "sum") },
    { name := "r1", width := w, resetVal := 0#w, nextExpr := muxE (var "ph") (var "sum") (var "r1") } ]

/-- 未共用版本：兩個加法器、各自的結果暫存器 u0 / u1。 -/
def unsharedAddRtl (w : Nat) : RtlModule where
  name := "add2_unshared"
  syncReset := true
  ports := [
    { name := "x0", width := w, dir := .input },
    { name := "y0", width := w, dir := .input },
    { name := "x1", width := w, dir := .input },
    { name := "y1", width := w, dir := .input },
    { name := "out0", width := w, dir := .output },
    { name := "out1", width := w, dir := .output } ]
  combLogic := [
    { target := "out0", expr := var "u0" },
    { target := "out1", expr := var "u1" } ]
  regs := [
    { name := "u0", width := w, resetVal := 0#w, nextExpr := .bin .add (var "x0") (var "y0") },
    { name := "u1", width := w, resetVal := 0#w, nextExpr := .bin .add (var "x1") (var "y1") } ]

example : checkModule (sharedAddRtl 8) = none := by decide
example : checkModule (unsharedAddRtl 8) = none := by decide
example : emitVeryl (sharedAddRtl 8) |>.isSome := by rfl
example : emitVeryl (unsharedAddRtl 8) |>.isSome := by rfl

/--
共用的單拍精化（v2.3.0）：狀態中相位 ph = p、輸入與結果暫存器有定義時，共用版本單拍存在；
- 相位 0：r0 ← x0 + y0，r1 保持，ph 翻為 1；相位 1：r1 ← x1 + y1，r0 保持，ph 翻為 0。
- 未共用版本同一拍的對應暫存器次態（u0 ← x0 + y0、u1 ← x1 + y1）與共用版本寫入的值相等。
-/
theorem shared_step_refine (w : Nat) (S : State) (p : Bool) (x0 y0 x1 y1 r0 r1 : BitVec w)
    (hph : S "ph" = some ⟨1, BitVec.ofBool p⟩)
    (hx0 : S "x0" = some ⟨w, x0⟩) (hy0 : S "y0" = some ⟨w, y0⟩)
    (hx1 : S "x1" = some ⟨w, x1⟩) (hy1 : S "y1" = some ⟨w, y1⟩)
    (hr0 : S "r0" = some ⟨w, r0⟩) (hr1 : S "r1" = some ⟨w, r1⟩) :
    ∃ S', stepClock (sharedAddRtl w) S false = some S' ∧
      S' "ph" = some ⟨1, BitVec.ofBool (!p)⟩ ∧
      (p = false → S' "r0" = some ⟨w, x0 + y0⟩ ∧ S' "r1" = some ⟨w, r1⟩) ∧
      (p = true → S' "r1" = some ⟨w, x1 + y1⟩ ∧ S' "r0" = some ⟨w, r0⟩) := by
  cases p <;>
    simp [stepClock, sharedAddRtl, evalCombList, evalExpr, muxE, var, cst, asBit, nextRegVal,
      updateRegs, setSig, BitVec.ofBool, hph, hx0, hy0, hx1, hy1, hr0, hr1]

/-- 未共用版本的單拍：u0 ← x0 + y0、u1 ← x1 + y1。 -/
theorem unshared_step_spec (w : Nat) (S : State) (x0 y0 x1 y1 : BitVec w)
    (hx0 : S "x0" = some ⟨w, x0⟩) (hy0 : S "y0" = some ⟨w, y0⟩)
    (hx1 : S "x1" = some ⟨w, x1⟩) (hy1 : S "y1" = some ⟨w, y1⟩)
    (hu0 : ∃ v, S "u0" = some v) (hu1 : ∃ v, S "u1" = some v) :
    ∃ U', stepClock (unsharedAddRtl w) S false = some U' ∧
      U' "u0" = some ⟨w, x0 + y0⟩ ∧ U' "u1" = some ⟨w, x1 + y1⟩ := by
  obtain ⟨v0, hv0⟩ := hu0
  obtain ⟨v1, hv1⟩ := hu1
  refine ⟨setSig (setSig (setSig (setSig S "out0" v0) "out1" v1) "u0" ⟨w, x0 + y0⟩) "u1" ⟨w, x1 + y1⟩,
    ?_, by simp [setSig], by simp [setSig]⟩
  simp [stepClock, unsharedAddRtl, evalCombList, evalExpr, var, nextRegVal, updateRegs, setSig,
    hx0, hy0, hx1, hy1, hv0, hv1]

/--
共用等價於未共用（逐拍）：相位 0 時共用版本寫入 r0 的值等於未共用版本 u0 的次態；
相位 1 時寫入 r1 的值等於 u1 的次態（同一拍的輸入）。
-/
theorem shared_eq_unshared (w : Nat) (S : State) (p : Bool) (x0 y0 x1 y1 r0 r1 : BitVec w)
    (hph : S "ph" = some ⟨1, BitVec.ofBool p⟩)
    (hx0 : S "x0" = some ⟨w, x0⟩) (hy0 : S "y0" = some ⟨w, y0⟩)
    (hx1 : S "x1" = some ⟨w, x1⟩) (hy1 : S "y1" = some ⟨w, y1⟩)
    (hr0 : S "r0" = some ⟨w, r0⟩) (hr1 : S "r1" = some ⟨w, r1⟩)
    (hu0 : ∃ v, S "u0" = some v) (hu1 : ∃ v, S "u1" = some v) :
    ∃ S' U', stepClock (sharedAddRtl w) S false = some S' ∧
      stepClock (unsharedAddRtl w) S false = some U' ∧
      (p = false → S' "r0" = U' "u0") ∧ (p = true → S' "r1" = U' "u1") := by
  obtain ⟨S', hS', h1, h2, h3⟩ := shared_step_refine w S p x0 y0 x1 y1 r0 r1 hph hx0 hy0 hx1 hy1 hr0 hr1
  obtain ⟨U', hU', hu0', hu1'⟩ := unshared_step_spec w S x0 y0 x1 y1 hx0 hy0 hx1 hy1 hu0 hu1
  refine ⟨S', U', hS', hU', fun hp => ?_, fun hp => ?_⟩
  · rw [(h2 hp).1, hu0']
  · rw [(h3 hp).1, hu1']

end LeanEDA.HLS
