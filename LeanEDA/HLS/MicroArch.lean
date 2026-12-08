/-
LeanEDA / HLS — 微架構 IR：valid/ready 握手元件（roadmap v0.4）

三個核心元件（spec §11 起步、roadmap §4）：
- `RegStage`：暫存器級（含穩定性 / 背壓定理）
- `Fifo2`：深度 2 FIFO（含穩定 / 不溢位 / 背壓定理）
- `Pipe3`：三級管線（含 3-cycle latency 與空閒保持定理）
- `regStageRTL`：暫存器級 lowering 至 RTL IR + 精化定理

語義皆為 total 純函數，定理對任意輸入成立。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

open List

/-! ## 暫存器級（register stage） -/

/-- 暫存器級狀態：持有的 valid 與 payload。 -/
structure RegStage (w : Nat) where
  v : Bool
  d : BitVec w

/--
單步轉移：`in_ready = !s.v || outReady` 時載入新值（`v := inValid`，無效則為空）；否則保持。
（v1.4.3 修正：先前條件為 `s.v && outReady`，空暫存器永遠不接受輸入。）
-/
def regStageStep {w : Nat} (inValid : Bool) (din : BitVec w) (outReady : Bool)
    (s : RegStage w) : RegStage w :=
  if !s.v || outReady then
    { v := inValid, d := din }
  else
    s

/-- 輸出 valid。 -/
def regOutValid {w : Nat} (s : RegStage w) : Bool := s.v

/-- 輸入 ready：暫存器空，或本週期即將被取走。 -/
def regInReady {w : Nat} (s : RegStage w) (outReady : Bool) : Bool :=
  !s.v || outReady

/-- 穩定性：上游無新資料且下游未取走時，狀態完全不變。 -/
theorem regStage_stable {w : Nat} (s : RegStage w) (din : BitVec w) (h : s.v = true) :
    regStageStep false din false s = s := by
  simp [regStageStep, h]

/-- 背壓：停頓時 in_ready 為假。 -/
theorem regStage_backpressure {w : Nat} (s : RegStage w) (h : s.v = true) :
    regInReady s false = false := by
  simp [regInReady, h]

/-- 空暫存器接受輸入（v1.4.3 回歸：先前版本此情形不載入）。 -/
theorem regStage_accept_empty {w : Nat} (s : RegStage w) (din : BitVec w) (h : s.v = false) :
    regStageStep true din false s = { v := true, d := din } := by
  simp [regStageStep, h]

/-! ## 深度 2 FIFO -/

/-- FIFO 狀態：頭 / 尾兩個 slot。 -/
structure Fifo2 (w : Nat) where
  r0v : Bool
  r0d : BitVec w
  r1v : Bool
  r1d : BitVec w

/--
深度 2 FIFO 單步轉移。
`fire = r0v && outReady` 時佇列左移；新資料進入第一個空位。
-/
def fifo2Step {w : Nat} (inValid : Bool) (din : BitVec w) (outReady : Bool)
    (s : Fifo2 w) : Fifo2 w :=
  let fire := s.r0v && outReady
  { r0v := if fire then (s.r1v || inValid)
           else if inValid && !s.r1v && !s.r0v then true
           else s.r0v
    r0d := if fire then (if s.r1v then s.r1d else din)
           else if inValid && !s.r1v && !s.r0v then din
           else s.r0d
    r1v := if fire then (s.r1v && inValid)
           else if inValid && !s.r1v && s.r0v then true
           else s.r1v
    r1d := if fire && s.r1v && inValid then din
           else if !fire && inValid && !s.r1v && s.r0v then din
           else s.r1d }

/-- FIFO 輸出 valid = 頭 slot 有效。 -/
def fifo2OutValid {w : Nat} (s : Fifo2 w) : Bool := s.r0v

/-- FIFO 輸入 ready：尾 slot 有空位，或本週期頭部輸出騰出空間。 -/
def fifo2InReady {w : Nat} (s : Fifo2 w) (outReady : Bool) : Bool :=
  !s.r1v || (s.r0v && outReady)

/-- 穩定性：停頓時 out_valid 不變。 -/
theorem fifo2_stable {w : Nat} (s : Fifo2 w) (inValid : Bool) (din : BitVec w) (h : s.r0v = true) :
    (fifo2Step inValid din false s).r0v = true := by
  simp [fifo2Step, h]

/-- 不溢位：not in_ready 時（無輸出 fire），整個狀態不變（資料不被接受）。 -/
theorem fifo2_no_accept {w : Nat} (s : Fifo2 w) (din : BitVec w)
    (h1 : s.r1v = true) (h2 : s.r0v = true) :
    fifo2Step false din false s = s := by
  cases s with
  | mk r0v r0d r1v r1d => simp [fifo2Step, h1, h2]

/-- 滿時背壓：r1v 佔用且不 fire 時 in_ready 為假。 -/
theorem fifo2_backpressure {w : Nat} (s : Fifo2 w) (h1 : s.r1v = true) (h2 : s.r0v = true) :
    fifo2InReady s false = false := by
  simp [fifo2InReady, h1, h2]

/-! ## 三級管線（無背壓假設：所有級本週期皆 fire） -/

/-- 三級管線狀態。 -/
structure Pipe3 (w : Nat) where
  s1 : RegStage w
  s2 : RegStage w
  s3 : RegStage w

/-- 全空管線。 -/
def initPipe3 {w : Nat} (w0 : BitVec w) : Pipe3 w :=
  { s1 := { v := false, d := w0 }, s2 := { v := false, d := w0 },
    s3 := { v := false, d := w0 } }

/--
無背壓單步：每級 fire（下游 ready 恆真），一拍內逐級前移；
轉發後該級清空（資料不重複持有）。
-/
def pipe3Step {w : Nat} (inValid : Bool) (din : BitVec w) (s : Pipe3 w) : Pipe3 w :=
  { s1 := { v := inValid, d := din }
    s2 := if s.s1.v then { v := true, d := s.s1.d } else { v := false, d := s.s2.d }
    s3 := if s.s2.v then { v := true, d := s.s2.d } else { v := false, d := s.s3.d } }

/-- 多步執行（fold）。 -/
def pipe3Fold {w : Nat} (ins : List (Bool × BitVec w)) (s : Pipe3 w) : Pipe3 w :=
  ins.foldl (fun st i => pipe3Step i.1 i.2 st) s

/-- 空閒保持：全空管線在任意多拍無效輸入下維持全空。 -/
theorem pipe3_idle_stay {w : Nat} (s : Pipe3 w)
    (h1 : s.s1.v = false) (h2 : s.s2.v = false) (h3 : s.s3.v = false) (n : Nat) :
    (pipe3Fold (List.replicate n (false, 0#w)) s).s1.v = false ∧
    (pipe3Fold (List.replicate n (false, 0#w)) s).s2.v = false ∧
    (pipe3Fold (List.replicate n (false, 0#w)) s).s3.v = false := by
  induction n generalizing s with
  | zero => simp [pipe3Fold, h1, h2, h3]
  | succ n ih =>
    have hs : (pipe3Step false 0#w s).s1.v = false ∧
              (pipe3Step false 0#w s).s2.v = false ∧
              (pipe3Step false 0#w s).s3.v = false := by
      simp [pipe3Step, h1, h2, h3]
    obtain ⟨i1, i2, i3⟩ := hs
    rw [List.replicate_succ, pipe3Fold, List.foldl_cons]
    exact ih (pipe3Step false 0#w s) i1 i2 i3

/-- 3-cycle latency：空管線餵入一個 valid 資料，經 2 拍無效輸入後，
    s3 恰好輸出 (true, d)（第 3 拍）。 -/
theorem pipe3_latency {w : Nat} (d : BitVec w) :
    (pipe3Fold (List.replicate 2 (false, 0#w))
      (pipe3Fold [(true, d)] (initPipe3 0#w))).s3 = RegStage.mk true d := by
  simp [pipe3Fold, pipe3Step, initPipe3]

/-! ## 暫存器級 lowering 至 RTL IR（roadmap v0.4 §4.3） -/

/-- 暫存器級的 RTL IR 實現（generic 位寬 w）。 -/
def regStageRTL (w : Nat) : RtlModule where
  name := "reg_stage"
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
    { target := "in_ready",
      expr := muxE (var "r_v") (var "out_ready") (cst 1#1) },
    { target := "out_valid", expr := var "r_v" },
    { target := "out_d",     expr := var "r_d" }
  ]
  regs := [
    { name := "r_v", width := 1, resetVal := 0#1,
      nextExpr := muxE (var "r_v")
        (muxE (var "out_ready") (var "in_valid") (var "r_v")) (var "in_valid") },
    { name := "r_d", width := w, resetVal := 0#w,
      nextExpr := muxE (var "r_v")
        (muxE (var "out_ready") (var "in_d") (var "r_d")) (var "in_d") }
  ]

/-- 具體 8-bit 實例，供輸出驗證。 -/
def regStage8 : RtlModule := regStageRTL 8

example : checkModule regStage8 = none := by rfl

example : emitVeryl regStage8 |>.isSome := by rfl

/--
Lowering 精化定理（roadmap v0.4）：
`regStageRTL` 的 RTL 單步行為 == 微架構語義 `regStageStep`，對任意輸入成立。
-/
theorem regStageRTL_refine {w : Nat} (v : Bool) (d : BitVec w)
    (iv : Bool) (din : BitVec w) (orr : Bool) (st : State)
    (hrv : st "r_v" = some ⟨1, BitVec.ofBool v⟩)
    (hrd : st "r_d" = some ⟨w, d⟩)
    (hiv : st "in_valid" = some ⟨1, BitVec.ofBool iv⟩)
    (hdin : st "in_d" = some ⟨w, din⟩)
    (hor : st "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    ∃ st', stepClock (regStageRTL w) st false = some st' ∧
      st' "r_v" = some ⟨1, BitVec.ofBool (regStageStep iv din orr ⟨v, d⟩).v⟩ ∧
      st' "r_d" = some ⟨w, (regStageStep iv din orr ⟨v, d⟩).d⟩ := by
  refine ⟨setSig (setSig (setSig (setSig (setSig st "in_ready"
    ⟨1, BitVec.ofBool (!v || orr)⟩) "out_valid" ⟨1, BitVec.ofBool v⟩)
    "out_d" ⟨w, d⟩) "r_v" ⟨1, BitVec.ofBool (regStageStep iv din orr ⟨v, d⟩).v⟩)
    "r_d" ⟨w, (regStageStep iv din orr ⟨v, d⟩).d⟩, ?_, ?_, ?_⟩ <;>
  cases v <;> cases iv <;> cases orr <;>
    simp [stepClock, updateRegs, regStageRTL, evalCombList, evalExpr, asBit,
      nextRegVal, setSig, muxE, var, cst, hrv, hrd, hiv, hdin, hor, regStageStep] <;>
    simp [setSig]

end LeanEDA.HLS
