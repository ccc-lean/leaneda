/-
LeanEDA / HLS — 證明自動化與參數化生成器（roadmap v0.7）

- `hls_simp`：模組級證明的標準 simp 套件（可附加引理）
- `bv_decide` 整合：ALU 等價性自動判定
- 參數化生成器：任意位寬計數器 `counterOf`（附參數化定理）、
  任意級數管線 `pipeNStep`（附空閒保持定理）
-/

import Lean
import LeanEDA.HLS.MicroArch
import LeanEDA.HLS.Examples.Alu
import LeanEDA.HLS.Examples.Counter

namespace LeanEDA.HLS

/-- hls_simp 帶參數示範：counter8 reset 定理以標準套件 + 附加引理重證。 -/
example (st : State) (cur : BitVec 8) (hcnt : st "cnt" = some ⟨8, cur⟩) :
    ∃ st', stepClock counter8 st true = some st' ∧ st' "cnt" = some ⟨8, 0#8⟩ := by
  refine ⟨setSig (setSig (setSig st "next_cnt" ⟨8, cur + 1#8⟩) "cnt_out" ⟨8, cur⟩)
    "cnt" ⟨8, 0#8⟩, ?_, ?_⟩
  · hls_simp [counter8, hcnt]
  · simp [setSig]

/-! ## bv_decide 自動化（roadmap v0.7 §7.1） -/

/-- ALU 的 BitVec 直接實現（與 IR mux 樹同構）。 -/
def aluMux (op : BitVec 2) (a b : BitVec 8) : BitVec 8 :=
  if op == 0#2 then a + b
  else if op == 1#2 then a - b
  else if op == 2#2 then a &&& b
  else a ||| b

/-- ALU 等價性由 bv_decide 自動判定，無需手工 case 分析。 -/
theorem aluMux_eq_spec : ∀ (op : BitVec 2) (a b : BitVec 8), aluMux op a b = aluSpec op a b := by
  intro op a b
  simp only [aluMux, aluSpec]
  bv_decide

/-- 全鏈路：evalExpr（IR 語義）== aluMux（BitVec 直接實現）。 -/
theorem alu8_refine_bv (st : State) (op : BitVec 2) (a b : BitVec 8)
    (hop : st "op" = some ⟨2, op⟩) (ha : st "a" = some ⟨8, a⟩) (hb : st "b" = some ⟨8, b⟩) :
    evalExpr st alu8Y = some ⟨8, aluMux op a b⟩ := by
  rw [alu8_refine st op a b hop ha hb]
  simp [aluMux_eq_spec]

/-! ## 參數化生成器：任意位寬計數器（roadmap v0.7 §7.2） -/

/-- 位寬 w 的致能計數器（counter8 的參數化版本）。 -/
def counterOf (w : Nat) : RtlModule where
  name := "counter" ++ toString w
  syncReset := true
  ports := [
    { name := "en", width := 1, dir := .input },
    { name := "cnt_out", width := w, dir := .output }
  ]
  combLogic := [
    { target := "next_cnt", expr := addE (var "cnt") (cst (BitVec.ofNat w 1)) },
    { target := "cnt_out", expr := var "cnt" }
  ]
  regs := [
    { name := "cnt", width := w, resetVal := 0#w,
      nextExpr := var "next_cnt", enable := some (var "en") }
  ]

example : checkModule (counterOf 8) = none := by rfl
example : checkModule (counterOf 16) = none := by rfl
example : checkModule (counterOf 32) = none := by rfl

/-- 參數化 reset 定理：對任意位寬 w，reset 一拍後 cnt = 0#w。 -/
theorem counterOf_reset_eq (w : Nat) (st : State) (cur : BitVec w)
    (hcnt : st "cnt" = some ⟨w, cur⟩) :
    stepClock (counterOf w) st true =
      some (setSig (setSig (setSig st "next_cnt" ⟨w, cur + BitVec.ofNat w 1⟩)
        "cnt_out" ⟨w, cur⟩) "cnt" ⟨w, 0#w⟩) := by
  simp [stepClock, updateRegs, counterOf, evalCombList, evalExpr, nextRegVal, asBit,
    setSig, muxE, addE, var, cst, hcnt]

/-- 參數化遞增定理：對任意位寬 w，致能時 cnt' = cnt + 1#w。 -/
theorem counterOf_step_inc_eq (w : Nat) (st : State) (cur : BitVec w)
    (hcnt : st "cnt" = some ⟨w, cur⟩) (hen : st "en" = some ⟨1, 1#1⟩) :
    stepClock (counterOf w) st false =
      some (setSig (setSig (setSig st "next_cnt" ⟨w, cur + BitVec.ofNat w 1⟩)
        "cnt_out" ⟨w, cur⟩) "cnt" ⟨w, cur + BitVec.ofNat w 1⟩) := by
  simp [stepClock, updateRegs, counterOf, evalCombList, evalExpr, nextRegVal, asBit,
    setSig, muxE, addE, var, cst, hcnt, hen]

/-! ## 參數化生成器：任意級數管線 -/

/-- N 級無背壓管線單步（`List (RegStage w)`，頭級最靠近輸入）。 -/
def pipeNStep {w : Nat} (inValid : Bool) (din : BitVec w) :
    List (RegStage w) → List (RegStage w)
  | [] => []
  | s :: rest => { v := inValid, d := din } :: pipeNStep s.v s.d rest

/-- N 級管線多步執行。 -/
def pipeNFold {w : Nat} (ins : List (Bool × BitVec w)) (ss : List (RegStage w)) :
    List (RegStage w) :=
  ins.foldl (fun st i => pipeNStep i.1 i.2 st) ss

/-- 單步空閒保持（對 din 任意：無效輸入不會讓任何級變 valid）。 -/
theorem pipeNStep_idle {w : Nat} (ss : List (RegStage w))
    (h : ss.all (fun s => s.v = false)) (din : BitVec w) :
    (pipeNStep false din ss).all (fun s => s.v = false) := by
  induction ss generalizing din with
  | nil => simp [pipeNStep]
  | cons s rest ih =>
    have h' : s.v = false ∧ rest.all (fun s => s.v = false) := by
      simpa [List.all_cons] using h
    obtain ⟨h1, hrest⟩ := h'
    simp only [pipeNStep, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, h1]
    exact ⟨by trivial, ih hrest s.d⟩

/-- 參數化空閒保持定理：全空 N 級管線在任意多拍無效輸入下維持全空。 -/
theorem pipeN_idle {w : Nat} (ss : List (RegStage w))
    (h : ss.all (fun s => s.v = false)) (n : Nat) :
    (pipeNFold (List.replicate n (false, 0#w)) ss).all (fun s => s.v = false) := by
  induction n generalizing ss with
  | zero => simpa [pipeNFold] using h
  | succ n ih =>
    rw [List.replicate_succ, pipeNFold, List.foldl_cons]
    exact ih (pipeNStep false 0#w ss) (pipeNStep_idle ss h 0#w)

end LeanEDA.HLS
