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

/-! ## 一般化排程引理（roadmap v1.2 §2.4）

`asapEntries` / `asapEntries_head`（v1.2 的排程項目視圖）已於 v1.3.4 移除：
其累加方向與 `asapAux` 相反，未能證明等價；正式的排程正確性以下方 `validSchedule` / `asap_valid` 為準。
-/

/-! ## 排程依賴驗證（roadmap v1.3.1 §2.5.4） -/

/-- 節點目標名稱串列。 -/
def targetsOf (nodes : List DfgNode) : List SigId := nodes.map (·.target)

/--
拓撲序與目標唯一性檢查：對每個節點 n（位於串列中的位置）
- 其依賴 lhs / rhs 不是 n 本身或之後節點的目標（節點只依賴先前節點或外部輸入）；
- n 的目標不是之後節點的目標（雙重驅動）。
-/
def topoUnique : List DfgNode → Bool
  | [] => true
  | n :: rest =>
    decide (n.lhs ∉ targetsOf (n :: rest)) && decide (n.rhs ∉ targetsOf (n :: rest))
    && decide (n.target ∉ targetsOf rest) && topoUnique rest

/--
排程依賴驗證（可執行）：拓撲唯一性成立，且每個節點的 cycle 嚴格大於其兩個依賴的 cycle
（外部輸入 cycle = 0，故只讀輸入的節點 cycle ≥ 1）。
-/
def validSchedule (df : Dataflow) (sched : List (SigId × Nat)) : Bool :=
  topoUnique df.nodes &&
    df.nodes.all (fun n =>
      decide (cycleOf sched n.lhs < cycleOf sched n.target)
      && decide (cycleOf sched n.rhs < cycleOf sched n.target))

/-- 查表不受「目標不含 x 的節點」之 prepend 影響。 -/
theorem lookup_asapAux_of_not_target (nodes : List DfgNode) :
    ∀ (A : List (SigId × Nat)) (x : SigId),
    (∀ m ∈ nodes, m.target ≠ x) → (asapAux A nodes).lookup x = A.lookup x := by
  induction nodes with
  | nil => intro A x _; rfl
  | cons m rest ih =>
    intro A x h
    have hmx : m.target ≠ x := h m (List.mem_cons_self ..)
    have hb : (x == m.target) = false := by simpa [beq_iff_eq] using hmx.symm
    have := ih ((m.target, 1 + max ((A.lookup m.lhs).getD 0) ((A.lookup m.rhs).getD 0)) :: A) x
      (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [asapAux]
    rw [this]
    simp [List.lookup, hb]

theorem mem_targetsOf_of_mem {k : DfgNode} {rest : List DfgNode} (hk : k ∈ rest) :
    k.target ∈ targetsOf rest := by
  unfold targetsOf; exact List.mem_map.2 ⟨k, hk, rfl⟩

/--
定義式（歸納）：在 topoUnique 前提下，排程結果中每個節點的目標 cycle
恰等於 1 + max（其依賴在**最終**結果中的 cycle）。
-/
theorem asapAux_defining (nodes : List DfgNode) :
    ∀ (A : List (SigId × Nat)), topoUnique nodes = true →
    ∀ n ∈ nodes, (asapAux A nodes).lookup n.target =
      some (1 + max (((asapAux A nodes).lookup n.lhs).getD 0)
                    (((asapAux A nodes).lookup n.rhs).getD 0)) := by
  induction nodes with
  | nil => intro A _ n hn; cases hn
  | cons m rest ih =>
    intro A htu n hn
    simp only [topoUnique, Bool.and_eq_true] at htu
    obtain ⟨⟨⟨h1b, h2b⟩, h3b⟩, h4⟩ := htu
    have h1 := of_decide_eq_true h1b
    have h2 := of_decide_eq_true h2b
    have h3 := of_decide_eq_true h3b
    have hm_rest : ∀ k ∈ rest, k.target ≠ m.target :=
      fun k hk heq => h3 (heq ▸ mem_targetsOf_of_mem hk)
    have hl_rest : ∀ k ∈ rest, k.target ≠ m.lhs :=
      fun k hk heq => h1 (List.mem_cons_of_mem _ (heq ▸ mem_targetsOf_of_mem hk))
    have hr_rest : ∀ k ∈ rest, k.target ≠ m.rhs :=
      fun k hk heq => h2 (List.mem_cons_of_mem _ (heq ▸ mem_targetsOf_of_mem hk))
    have hl_ne : m.lhs ≠ m.target := fun heq => h1 (heq ▸ List.mem_cons_self ..)
    have hr_ne : m.rhs ≠ m.target := fun heq => h2 (heq ▸ List.mem_cons_self ..)
    have hL1 : (asapAux ((m.target, 1 + max ((A.lookup m.lhs).getD 0)
                ((A.lookup m.rhs).getD 0)) :: A) rest).lookup m.target
          = some (1 + max ((A.lookup m.lhs).getD 0) ((A.lookup m.rhs).getD 0)) := by
      rw [lookup_asapAux_of_not_target rest _ m.target hm_rest]
      simp [List.lookup]
    have hLl : (asapAux ((m.target, 1 + max ((A.lookup m.lhs).getD 0)
                ((A.lookup m.rhs).getD 0)) :: A) rest).lookup m.lhs = A.lookup m.lhs := by
      rw [lookup_asapAux_of_not_target rest _ m.lhs hl_rest]
      have hb : (m.lhs == m.target) = false := by simpa [beq_iff_eq] using hl_ne
      simp [List.lookup, hb]
    have hLr : (asapAux ((m.target, 1 + max ((A.lookup m.lhs).getD 0)
                ((A.lookup m.rhs).getD 0)) :: A) rest).lookup m.rhs = A.lookup m.rhs := by
      rw [lookup_asapAux_of_not_target rest _ m.rhs hr_rest]
      have hb : (m.rhs == m.target) = false := by simpa [beq_iff_eq] using hr_ne
      simp [List.lookup, hb]
    simp only [asapAux]
    rcases List.mem_cons.1 hn with rfl | hn'
    · rw [hL1, hLl, hLr]
    · exact ih _ h4 n hn'

/--
ASAP 排程的依賴正確性（roadmap v1.3.1）：拓撲唯一的 DFG 經 `asap` 排程後，
`validSchedule` 成立。
-/
theorem asap_valid (df : Dataflow) (h : topoUnique df.nodes = true) :
    validSchedule df (asap df) = true := by
  unfold validSchedule
  rw [h, Bool.true_and, List.all_eq_true]
  intro n hn
  have hdef := asapAux_defining df.nodes [] h n hn
  have hdef' : cycleOf (asap df) n.target
      = 1 + max (cycleOf (asap df) n.lhs) (cycleOf (asap df) n.rhs) := by
    unfold cycleOf asap; rw [hdef]; simp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hdef']
  omega

/-- 範例 DFG：t1 = a + b；t2 = t1 + c（t1 為前置節點）。 -/
def exDfg : Dataflow where
  name := "ex"
  inputs := []
  output := { name := "y", width := 8, dir := .output }
  nodes := [ { target := "t1", op := .add, lhs := "a", rhs := "b" },
             { target := "t2", op := .add, lhs := "t1", rhs := "c" } ]

example : validSchedule exDfg (asap exDfg) = true := by decide

/-- 反例：依賴指向後方節點（非拓撲序）→ 拓撲檢查拒絕。 -/
example : topoUnique
    [ { target := "t1", op := .add, lhs := "t2", rhs := "b" },
      { target := "t2", op := .add, lhs := "a", rhs := "b" } ] = false := by
  decide

/-! ## 偵測器完整性（roadmap v1.3+ §2.3） -/

/-- 偵測器正確性（ok ⇒ 無衝突）：`bindingOk = true` 時，同功能單元的不同節點必處於不同 cycle。 -/
theorem bindingOk_sound (sched : List (SigId × Nat)) (bind : List Binding)
    (h : bindingOk sched bind = true) (b1 b2 : Binding) (h1 : b1 ∈ bind) (h2 : b2 ∈ bind)
    (hu : b1.unit = b2.unit) (hn : b1.node ≠ b2.node) :
    cycleOf sched b1.node ≠ cycleOf sched b2.node := by
  unfold bindingOk at h
  rw [List.all_eq_true] at h
  have hb := List.all_eq_true.1 (h b1 h1) b2 h2
  simp only [bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ((hne | heq) | hc)
  · exact absurd hu hne
  · exact absurd heq hn
  · exact hc

/-- 偵測器完備性（衝突 ⇒ 偵測到）：存在同單元、不同節點、同 cycle 的一對，則 `bindingOk = false`。 -/
theorem bindingOk_complete (sched : List (SigId × Nat)) (bind : List Binding)
    (b1 b2 : Binding) (h1 : b1 ∈ bind) (h2 : b2 ∈ bind)
    (hu : b1.unit = b2.unit) (hn : b1.node ≠ b2.node)
    (hc : cycleOf sched b1.node = cycleOf sched b2.node) :
    bindingOk sched bind = false := by
  unfold bindingOk
  rw [Bool.eq_false_iff]
  intro h
  have := bindingOk_sound sched bind h b1 b2 h1 h2 hu hn
  exact this hc

end LeanEDA.HLS
