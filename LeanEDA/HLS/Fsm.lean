/-
LeanEDA / HLS — FSM IR（roadmap v0.6）

`FsmDecl`：狀態以 Nat 編號，每狀態一張轉移表（依序嘗試，第一個條件成立者生效）。
`fsmStep` 單步語義 + 狀態編號有界定理（可達性）。
`toggleFsm`：兩狀態範例 + RTL lowering + 精化定理（全輸入域）。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-- 條件成立判定：條件運算式求值為 1#1。 -/
def condHolds (st : State) (e : CombExpr) : Bool :=
  match evalExpr st e with
  | some v =>
    match asBit v with
    | some b => b == 1#1
    | none => false
  | none => false

/--
FSM 宣告：`trans s` 為狀態 `s` 的轉移表 `(條件, 次狀態)` 串列。
依序嘗試，第一個條件成立者生效；皆不成立則保持現狀態。
-/
structure FsmDecl where
  numStates : Nat
  trans : Nat → List (CombExpr × Nat)

/-- FSM 單步轉移。 -/
def fsmPick (st : State) (cur : Nat) : List (CombExpr × Nat) → Nat
  | [] => cur
  | (c, to) :: rest => if condHolds st c then to else fsmPick st cur rest

/-- FSM 單步轉移。 -/
def fsmStep (f : FsmDecl) (cur : Nat) (st : State) : Nat :=
  fsmPick st cur (f.trans cur)

/-- 可達性：若所有轉移目標 < K，且現狀態 < K，則次狀態 < K。 -/
theorem fsmPick_bound (st : State) (cur : Nat) (K : Nat) (l : List (CombExpr × Nat))
    (hl : ∀ p ∈ l, p.2 < K) (hcur : cur < K) :
    fsmPick st cur l < K := by
  induction l with
  | nil => exact hcur
  | cons p rest ih =>
    by_cases hc : condHolds st p.1
    · simp only [fsmPick, if_pos hc]
      exact hl p (List.mem_cons_self ..)
    · simp only [fsmPick, if_neg hc]
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- 可達性：若所有轉移目標 < numStates，則從合法狀態出發永遠停在合法狀態。 -/
theorem fsmStep_bound (f : FsmDecl) (cur : Nat) (st : State)
    (hbound : ∀ s : Nat, s < f.numStates → ∀ p ∈ f.trans s, p.2 < f.numStates)
    (hcur : cur < f.numStates) :
    fsmStep f cur st < f.numStates :=
  fsmPick_bound st cur f.numStates (f.trans cur) (hbound cur hcur) hcur

/-! ## 範例：兩狀態 toggle FSM -/

/-- idle(0) --start--> run(1) --stop--> idle(0)。 -/
def toggleFsm : FsmDecl where
  numStates := 2
  trans := fun s =>
    if s = 0 then [(var "start", 1)]
    else if s = 1 then [(var "stop", 0)]
    else []

example : fsmStep toggleFsm 0 (fun k => if k = "start" then some ⟨1, 1#1⟩ else none) = 1 := by
  simp [fsmStep, fsmPick, condHolds, asBit, evalExpr, var, toggleFsm]
example : fsmStep toggleFsm 1 (fun k => if k = "stop" then some ⟨1, 1#1⟩ else none) = 0 := by
  simp [fsmStep, fsmPick, condHolds, asBit, evalExpr, var, toggleFsm]
example : fsmStep toggleFsm 0 (fun _ => none) = 0 := by
  simp [fsmStep, fsmPick, condHolds, asBit, evalExpr, var, toggleFsm]

/-- 轉移目標有界（toggleFsm 的 hbound 憑證）。 -/
example : ∀ s : Nat, s < toggleFsm.numStates → ∀ p ∈ toggleFsm.trans s, p.2 < 2 := by
  intro s hs p hp
  match s with
  | 0 => simp [toggleFsm] at hp; simp [hp]
  | 1 => simp [toggleFsm] at hp; simp [hp]
  | (n + 2) => simp [toggleFsm] at hs; omega

/-! ## RTL lowering -/

/-- toggle FSM 的 RTL 實現：1-bit 狀態暫存器 + mux 鏈次狀態邏輯。 -/
def toggleRTL : RtlModule where
  name := "toggle_fsm"
  syncReset := true
  ports := [
    { name := "start", width := 1, dir := .input },
    { name := "stop",  width := 1, dir := .input },
    { name := "run",   width := 1, dir := .output }
  ]
  combLogic := [
    { target := "run", expr := var "s" }
  ]
  regs := [
    { name := "s", width := 1, resetVal := 0#1,
      nextExpr := muxE (var "s")
        (muxE (var "stop") (cst 0#1) (var "s"))
        (muxE (var "start") (cst 1#1) (var "s")) }
  ]

example : checkModule toggleRTL = none := by rfl

example : emitVeryl toggleRTL |>.isSome := by rfl

/--
Lowering 精化定理（roadmap v0.6）：toggleRTL 的單步行為 == fsmStep toggleFsm，
對所有狀態與輸入組合（8 case）成立。
-/
theorem toggleRTL_refine (b start stop : Bool) (cur : Nat)
    (hcur : cur = if b then 1 else 0) (st : State)
    (hs : st "s" = some ⟨1, BitVec.ofBool b⟩)
    (hstart : st "start" = some ⟨1, BitVec.ofBool start⟩)
    (hstop : st "stop" = some ⟨1, BitVec.ofBool stop⟩) :
    ∃ st', stepClock toggleRTL st false = some st' ∧
      st' "s" = some ⟨1, BitVec.ofBool (fsmStep toggleFsm cur st = 1)⟩ := by
  refine ⟨setSig (setSig st "run" ⟨1, BitVec.ofBool b⟩)
    "s" ⟨1, BitVec.ofBool (fsmStep toggleFsm cur st = 1)⟩, ?_, ?_⟩
  all_goals
    cases b <;> cases start <;> cases stop <;>
      simp [stepClock, updateRegs, toggleRTL, evalCombList, evalExpr, asBit, nextRegVal,
        setSig, fsmStep, fsmPick, condHolds, muxE, var, cst, toggleFsm, hcur, hs, hstart,
        hstop]
end LeanEDA.HLS
