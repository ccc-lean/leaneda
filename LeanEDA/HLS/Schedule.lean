/-
LeanEDA / HLS — 排程 IR：資料流圖與 ASAP 排程（roadmap v0.5）

`Dataflow` 描述資料流圖（節點須為拓撲序），`asap` 為每個節點指派最早可執行 cycle。
排程正確性（本版範圍）：
- `asapAux_all_ge1`：所有節點的排程 cycle ≥ 1（一般性引理）。
- 具體設計的依賴序性質（dep cycle < node cycle）以 rfl / decide 驗證。
排程後 lowering 的行為精化見 `Examples/Scheduled.lean`。
-/

import LeanEDA.HLS.DSL

namespace LeanEDA.HLS

/-- DFG 節點：二元運算，輸入為外部訊號或前置節點的輸出。 -/
structure DfgNode where
  target : SigId
  op     : BinOp
  lhs    : SigId
  rhs    : SigId
  deriving DecidableEq, Repr

/-- 資料流圖：節點串列須為拓撲序（節點只依賴先前節點或外部輸入）。 -/
structure Dataflow where
  name   : String
  inputs : List PortDecl
  output : PortDecl
  nodes  : List DfgNode
  deriving Repr

/--
ASAP 排程：節點 cycle = 1 + max（各依賴的 cycle）。
外部輸入無指派（lookup 為 none → 視為 cycle 0），故只讀輸入的節點排在 cycle 1。
結果以 prepend 累積（順序反轉不影響 lookup 語義）。
-/
def asapAux (assigned : List (SigId × Nat)) : List DfgNode → List (SigId × Nat)
  | [] => assigned
  | n :: rest =>
    let c := 1 + max ((assigned.lookup n.lhs).getD 0) ((assigned.lookup n.rhs).getD 0)
    asapAux ((n.target, c) :: assigned) rest

/-- 對資料流圖做 ASAP 排程，回傳 (節點, cycle) 串列。 -/
def asap (df : Dataflow) : List (SigId × Nat) :=
  asapAux [] df.nodes

/-- 所有節點的排程 cycle ≥ 1。 -/
theorem asapAux_all_ge1 (assigned : List (SigId × Nat))
    (h : assigned.all (fun p => p.2 ≥ 1)) (nodes : List DfgNode) :
    (asapAux assigned nodes).all (fun p => p.2 ≥ 1) := by
  induction nodes generalizing assigned with
  | nil => exact h
  | cons n rest ih =>
    refine ih ((n.target, 1 + max ((assigned.lookup n.lhs).getD 0)
      ((assigned.lookup n.rhs).getD 0)) :: assigned) ?_
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h⟩

theorem asap_all_ge1 (df : Dataflow) :
    (asap df).all (fun p => p.2 ≥ 1) :=
  asapAux_all_ge1 [] (by simp) df.nodes

/-! ## 資源綁定（roadmap v1.2 §2.3） -/

/-- 資源綁定：節點 → 功能單元（硬體運算子實例）。 -/
structure Binding where
  node : SigId
  unit : SigId
  deriving DecidableEq, Repr

/-- 節點的排程 cycle（未排程視為 0）。 -/
def cycleOf (sched : List (SigId × Nat)) (node : SigId) : Nat :=
  (sched.lookup node).getD 0

/--
綁定合法性：同一功能單元不得在同 cycle 綁定兩個不同節點。
（`bindingOk = true` 表示偵測器未發現衝突。）
-/
def bindingOk (sched : List (SigId × Nat)) (bind : List Binding) : Bool :=
  bind.all (fun b1 =>
    bind.all (fun b2 =>
      b1.unit != b2.unit || b1.node == b2.node ||
        cycleOf sched b1.node != cycleOf sched b2.node))

/-- 綁定正例：兩節點異 unit。 -/
example : bindingOk [("t1", 1)] [{ node := "t1", unit := "mul1" },
    { node := "t2", unit := "mul2" }] := by
  decide

/-- 綁定反例：同 unit 同 cycle 綁定兩節點 → 偵測到衝突。 -/
example : ¬bindingOk [("t1", 1), ("t2", 1)] [{ node := "t1", unit := "mul1" },
    { node := "t2", unit := "mul1" }] := by
  decide

/-! ## 一般化排程引理（roadmap v1.2 §2.4） -/

/-! ## 一般化排程引理（roadmap v1.2 §2.4） -/

/--
排程項目視圖：`asapEntries nodes acc` 為 nodes 依序產生的 (target, cycle)
串列（accumulator `acc` 為既有項目，節點依賴可查閱先前項目）。
與 `asapAux` 的關係（reverse 形式）需 accumulator-form 引理，延後至 v1.3。
-/
def asapEntries : List DfgNode → List (SigId × Nat) → List (SigId × Nat)
  | [], _ => []
  | n :: rest, acc =>
    let c := 1 + max ((acc.lookup n.lhs).getD 0) ((acc.lookup n.rhs).getD 0)
    (n.target, c) :: asapEntries rest (acc ++ [(n.target, c)])

/--
一般化 dep-cycle 引理（頭節點形式）：排程項目串列中，
頭節點 n 的 cycle == 1 + max（acc 中各依賴的 cycle）。
-/
theorem asapEntries_head (n : DfgNode) (rest : List DfgNode) (acc : List (SigId × Nat)) :
    (asapEntries (n :: rest) acc).lookup n.target =
      some (1 + max ((acc.lookup n.lhs).getD 0) ((acc.lookup n.rhs).getD 0)) := by
  simp only [asapEntries, List.lookup_cons, beq_self_eq_true]

end LeanEDA.HLS
