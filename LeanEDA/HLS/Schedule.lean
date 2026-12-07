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

end LeanEDA.HLS
