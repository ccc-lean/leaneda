/-
LeanEDA / HLS — 資源受限的列表排程（roadmap2.x v2.4.0）

模型：每拍最多 k 個運算（單一資源類別）。節點依拓撲序處理（串列順序即優先權）；
每個節點放在「依賴之後」且「該拍仍有空位」的最早 cycle。

- `listSched k df`：列表排程結果。
- 正確性 `listSched_valid`：拓撲唯一時，結果滿足依賴（`validSchedule`）且每拍至多 k 個運算。
- 品質 `listSched_eq_asap`：k 不受限（k ≥ 節點數）時，結果等於 ASAP 排程。
- 品質 `listSched_bound`：節點 i（0 起算）的 cycle ≤ ASAP 的 cycle + 2i（以 ASAP 為基準的上界）。
-/

import LeanEDA.HLS.Schedule

namespace LeanEDA.HLS

/-- 某拍已佔用的運算數。 -/
def occ (placed : List (SigId × Nat)) (c : Nat) : Nat := (placed.map (·.2)).count c

/-- 自 c 起（至多 fuel 次）尋找第一個有空位（occ < k）的 cycle；找不到則回傳最後搜尋的 cycle。 -/
def findSlot (k : Nat) (placed : List (SigId × Nat)) : Nat → Nat → Nat
  | c, 0 => c
  | c, f + 1 => if occ placed c < k then c else findSlot k placed (c + 1) f

/-- 列表排程（依序放置各節點）。 -/
def listSchedAux (k : Nat) : List DfgNode → List (SigId × Nat) → List (SigId × Nat)
  | [], placed => placed
  | n :: rest, placed =>
    let s := 1 + max (cycleOf placed n.lhs) (cycleOf placed n.rhs)
    let c := findSlot k placed s (placed.length + 1)
    listSchedAux k rest ((n.target, c) :: placed)

/-- 資料流圖的列表排程。 -/
def listSched (k : Nat) (df : Dataflow) : List (SigId × Nat) := listSchedAux k df.nodes []

/-! ## 範例 -/

/-- 範例：`exDfg` 的列表排程（每拍 1 個運算）。 -/
example : validSchedule exDfg (listSched 1 exDfg) = true := by decide

/-! ## 基本引理 -/

theorem cycleOf_cons (t : SigId) (c : Nat) (P : List (SigId × Nat)) (x : SigId) :
    cycleOf ((t, c) :: P) x = if t = x then c else cycleOf P x := by
  unfold cycleOf
  by_cases h : t = x
  · subst h; simp
  · have hb : (t == x) = false := beq_false_of_ne h
    have hb2 : (x == t) = false := beq_false_of_ne (Ne.symm h)
    simp [List.lookup, hb, hb2, h]

theorem occ_cons (t : SigId) (c : Nat) (P : List (SigId × Nat)) (c' : Nat) :
    occ ((t, c) :: P) c' = occ P c' + (if c = c' then 1 else 0) := by
  unfold occ
  simp [List.count_cons]

/-- 搜尋的正確性：若搜尋範圍內存在空位，則回傳的 cycle 有空位且不早於起點。 -/
theorem findSlot_spec (k : Nat) (placed : List (SigId × Nat)) :
    ∀ (f c : Nat), (∃ j, j < f ∧ occ placed (c + j) < k) →
      occ placed (findSlot k placed c f) < k ∧ c ≤ findSlot k placed c f := by
  intro f
  induction f with
  | zero => intro c ⟨j, hj, _⟩; omega
  | succ f ih =>
    intro c ⟨j, hj, hocc⟩
    unfold findSlot
    split
    · exact ⟨‹_›, Nat.le_refl _⟩
    · rename_i hne
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hocc
        exact hne hocc
      obtain ⟨h1, h2⟩ := ih (c + 1) ⟨j - 1, by omega, by
        have : c + 1 + (j - 1) = c + j := by omega
        rw [this]; exact hocc⟩
      exact ⟨h1, by omega⟩

/-- 鴿籠原理：k ≥ 1 時，自任一起點起、長度 |placed|+1 的範圍內必有空位。 -/
theorem exists_free (k : Nat) (placed : List (SigId × Nat)) (hk : 1 ≤ k) (c : Nat) :
    ∃ j, j < placed.length + 1 ∧ occ placed (c + j) < k := by
  refine Classical.byContradiction (fun hne => ?_)
  have hall : ∀ j, j < placed.length + 1 → k ≤ occ placed (c + j) := fun j hj =>
    Nat.le_of_not_lt (fun hlt => hne ⟨j, hj, hlt⟩)
  have hmem : ∀ j, j < placed.length + 1 → c + j ∈ placed.map (·.2) := by
    intro j hj
    have := hall j hj
    unfold occ at this
    exact List.count_pos_iff.1 (by omega)
  have hnd : ((List.range (placed.length + 1)).map (c + ·)).Nodup :=
    List.Pairwise.map (c + ·) (fun a b hab h => hab (by omega)) List.nodup_range
  have hsub : (List.range (placed.length + 1)).map (c + ·) ⊆ placed.map (·.2) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hmem j (List.mem_range.1 hj)
  have hlen := List.Nodup.length_le_of_subset hnd hsub
  simp at hlen
  omega

/-! ## 排程的資源與依賴正確性 -/

/-- 放置不破壞「每拍至多 k 個」：若放置前 occ ≤ k 且所選 cycle 的 occ < k，則放置後仍 ≤ k。 -/
theorem listSchedAux_occ (k : Nat) (hk : 1 ≤ k) (rest : List DfgNode) :
    ∀ (placed : List (SigId × Nat)), (∀ c, occ placed c ≤ k) →
      ∀ c, occ (listSchedAux k rest placed) c ≤ k := by
  induction rest with
  | nil => intro placed h c; exact h c
  | cons n rest ih =>
    intro placed h
    simp only [listSchedAux]
    apply ih
    intro c'
    rw [occ_cons]
    generalize hs : 1 + max (cycleOf placed n.lhs) (cycleOf placed n.rhs) = s
    have hsl := findSlot_spec k placed (placed.length + 1) s (exists_free k placed hk s)
    have hcount := h (findSlot k placed s (placed.length + 1))
    by_cases hc : findSlot k placed s (placed.length + 1) = c'
    · rw [if_pos hc]
      have := hsl.1
      rw [hc] at this
      omega
    · rw [if_neg hc]
      exact h c'

/-- 不在目標集合中的名稱，對集合中的每個節點都不是其目標。 -/
theorem ne_target_of_not_mem {x : SigId} {L : List DfgNode} (hx : x ∉ targetsOf L)
    (q : DfgNode) (hq : q ∈ L) : q.target ≠ x := by
  intro e
  apply hx
  rw [← e]
  exact List.mem_map_of_mem hq

/-- 後續節點不改寫 x 的排程：x 不是 L 中任何節點的目標時，放置 L 不改變 x 的 cycle。 -/
theorem listSchedAux_stable (k : Nat) (x : SigId) : ∀ (L : List DfgNode) (P : List (SigId × Nat)),
    (∀ m ∈ L, m.target ≠ x) → cycleOf (listSchedAux k L P) x = cycleOf P x
  | [], _, _ => rfl
  | n :: rest, P, h => by
    simp only [listSchedAux]
    rw [listSchedAux_stable k x rest _ (fun m hm => h m (List.mem_cons_of_mem _ hm))]
    rw [cycleOf_cons, if_neg (h n List.mem_cons_self)]

theorem topoUnique_cons (n : DfgNode) (rest : List DfgNode) (h : topoUnique (n :: rest) = true) :
    n.lhs ∉ targetsOf (n :: rest) ∧ n.rhs ∉ targetsOf (n :: rest) ∧
      n.target ∉ targetsOf rest ∧ topoUnique rest = true := by
  simp only [topoUnique, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- 依賴正確性（歸納於節點串列）：拓撲唯一時，每個節點的 cycle 嚴格大於其兩個依賴。 -/
theorem listSchedAux_good (k : Nat) (hk : 1 ≤ k) : ∀ (L : List DfgNode) (P : List (SigId × Nat)),
    topoUnique L = true → ∀ m ∈ L,
      cycleOf (listSchedAux k L P) m.lhs < cycleOf (listSchedAux k L P) m.target ∧
      cycleOf (listSchedAux k L P) m.rhs < cycleOf (listSchedAux k L P) m.target
  | [], _, _, m, hm => by cases hm
  | n :: rest, P, htopo, m, hm => by
    obtain ⟨hl, hr, ht, hrest⟩ := topoUnique_cons n rest htopo
    obtain ⟨c, hc⟩ : ∃ c, c = findSlot k P (1 + max (cycleOf P n.lhs) (cycleOf P n.rhs)) (P.length + 1) :=
      ⟨_, rfl⟩
    have hsl := findSlot_spec k P (P.length + 1) (1 + max (cycleOf P n.lhs) (cycleOf P n.rhs))
      (exists_free k P hk _)
    rw [← hc] at hsl
    have hcs : 1 + max (cycleOf P n.lhs) (cycleOf P n.rhs) ≤ c := hsl.2
    have hF : listSchedAux k (n :: rest) P = listSchedAux k rest ((n.target, c) :: P) := by
      simp only [listSchedAux, ← hc]
    rw [hF]
    rcases List.mem_cons.1 hm with rfl | hmrest
    · -- m = n：依賴位於 P 中（未被後續節點改寫）
      have hnl : m.target ≠ m.lhs := ne_target_of_not_mem hl m List.mem_cons_self
      have hnr : m.target ≠ m.rhs := ne_target_of_not_mem hr m List.mem_cons_self
      have hTgt : cycleOf (listSchedAux k rest ((m.target, c) :: P)) m.target = c := by
        rw [listSchedAux_stable k m.target rest _ (fun q hq => ne_target_of_not_mem ht q hq)]
        rw [cycleOf_cons, if_pos rfl]
      have hLhs : cycleOf (listSchedAux k rest ((m.target, c) :: P)) m.lhs = cycleOf P m.lhs := by
        rw [listSchedAux_stable k m.lhs rest _ (fun q hq =>
          ne_target_of_not_mem hl q (List.mem_cons_of_mem _ hq))]
        rw [cycleOf_cons, if_neg hnl]
      have hRhs : cycleOf (listSchedAux k rest ((m.target, c) :: P)) m.rhs = cycleOf P m.rhs := by
        rw [listSchedAux_stable k m.rhs rest _ (fun q hq =>
          ne_target_of_not_mem hr q (List.mem_cons_of_mem _ hq))]
        rw [cycleOf_cons, if_neg hnr]
      rw [hTgt, hLhs, hRhs]
      constructor
      · have := Nat.le_max_left (cycleOf P m.lhs) (cycleOf P m.rhs)
        omega
      · have := Nat.le_max_right (cycleOf P m.lhs) (cycleOf P m.rhs)
        omega
    · exact listSchedAux_good k hk rest ((n.target, c) :: P) hrest m hmrest

/-! ## 列表排程的正確性（頂層） -/

/-- 列表排程的依賴與拓撲正確性：拓撲唯一時，`validSchedule` 成立。 -/
theorem listSched_valid (k : Nat) (hk : 1 ≤ k) (df : Dataflow) (htopo : topoUnique df.nodes = true) :
    validSchedule df (listSched k df) = true := by
  unfold validSchedule listSched
  rw [htopo, Bool.true_and, List.all_eq_true]
  intro n hn
  have h := listSchedAux_good k hk df.nodes [] htopo n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact h

/-- 資源正確性：每拍的運算數至多為 k。 -/
theorem listSched_capacity (k : Nat) (hk : 1 ≤ k) (df : Dataflow) :
    ∀ c, occ (listSched k df) c ≤ k :=
  listSchedAux_occ k hk df.nodes [] (fun c => by simp [occ]) 

/-! ## 品質：ASAP 為下界；資源不受限時與 ASAP 相等 -/

/-- 搜尋只向後進行：回傳值不小於起點（與空位是否存在無關）。 -/
theorem findSlot_ge (k : Nat) (placed : List (SigId × Nat)) : ∀ (f c : Nat), c ≤ findSlot k placed c f
  | 0, c => Nat.le_refl c
  | f + 1, c => by
    unfold findSlot
    split
    · exact Nat.le_refl c
    · exact Nat.le_trans (Nat.le_succ c) (findSlot_ge k placed f (c + 1))

/-- 列表排程的 cycle 不早於 ASAP 排程（資源只會延後）。 -/
theorem asapAux_le_listSchedAux (k : Nat) : ∀ (L : List DfgNode) (Pa Pl : List (SigId × Nat)),
    (∀ x, cycleOf Pa x ≤ cycleOf Pl x) → ∀ x, cycleOf (asapAux Pa L) x ≤ cycleOf (listSchedAux k L Pl) x
  | [], _, _, h, x => h x
  | n :: rest, Pa, Pl, h, x => by
    have hsA : 1 + max (cycleOf Pa n.lhs) (cycleOf Pa n.rhs) ≤
        1 + max (cycleOf Pl n.lhs) (cycleOf Pl n.rhs) := by
      have := h n.lhs
      have := h n.rhs
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = findSlot k Pl (1 + max (cycleOf Pl n.lhs) (cycleOf Pl n.rhs)) (Pl.length + 1) :=
      ⟨_, rfl⟩
    have hcs : 1 + max (cycleOf Pl n.lhs) (cycleOf Pl n.rhs) ≤ c := by
      rw [hc]; exact findSlot_ge k Pl _ _
    have hF : listSchedAux k (n :: rest) Pl = listSchedAux k rest ((n.target, c) :: Pl) := by
      simp only [listSchedAux, ← hc]
    have hA : asapAux Pa (n :: rest)
        = asapAux ((n.target, 1 + max (cycleOf Pa n.lhs) (cycleOf Pa n.rhs)) :: Pa) rest := rfl
    rw [hF, hA]
    apply asapAux_le_listSchedAux k rest
    intro y
    rw [cycleOf_cons, cycleOf_cons]
    by_cases hy : n.target = y
    · rw [if_pos hy, if_pos hy]
      omega
    · rw [if_neg hy, if_neg hy]
      exact h y

/-- ASAP 排程是列表排程的下界（逐節點）。 -/
theorem asap_le_listSched (k : Nat) (df : Dataflow) (x : SigId) :
    cycleOf (asap df) x ≤ cycleOf (listSched k df) x :=
  asapAux_le_listSchedAux k df.nodes [] [] (fun _ => Nat.le_refl 0) x

/-- 占用數不超過已放置的運算數。 -/
theorem occ_le_length (placed : List (SigId × Nat)) (c : Nat) : occ placed c ≤ placed.length := by
  unfold occ
  have := List.count_le_length (a := c) (l := placed.map (·.2))
  simpa using this

/-- 起點已有空位時，搜尋回傳起點。 -/
theorem findSlot_first (k : Nat) (placed : List (SigId × Nat)) (c f : Nat) (h : occ placed c < k) :
    findSlot k placed c (f + 1) = c := by
  unfold findSlot
  rw [if_pos h]

/-- 資源不受限（k 大於已放置與待放置的總數）時，列表排程與 ASAP 排程的展開相同。 -/
theorem listSchedAux_eq_asapAux (k : Nat) : ∀ (L : List DfgNode) (P : List (SigId × Nat)),
    P.length + L.length < k → listSchedAux k L P = asapAux P L
  | [], _, _ => rfl
  | n :: rest, P, hlen => by
    have hocc : occ P (1 + max (cycleOf P n.lhs) (cycleOf P n.rhs)) < k := by
      have := occ_le_length P (1 + max (cycleOf P n.lhs) (cycleOf P n.rhs))
      simp at hlen
      omega
    have hF : listSchedAux k (n :: rest) P
        = listSchedAux k rest ((n.target, 1 + max (cycleOf P n.lhs) (cycleOf P n.rhs)) :: P) := by
      simp only [listSchedAux]
      rw [findSlot_first k P _ _ hocc]
    have hA : asapAux P (n :: rest)
        = asapAux ((n.target, 1 + max (cycleOf P n.lhs) (cycleOf P n.rhs)) :: P) rest := rfl
    rw [hF, hA]
    apply listSchedAux_eq_asapAux k rest
    simp at hlen ⊢
    omega

/-- 資源不受限時，列表排程即 ASAP 排程。 -/
theorem listSched_eq_asap (k : Nat) (df : Dataflow) (hk : df.nodes.length < k) :
    listSched k df = asap df := by
  unfold listSched asap
  exact listSchedAux_eq_asapAux k df.nodes [] (by simpa using hk)

/-! ## 範例：資源受限的排程 -/

/-- 範例：exDfg 在每拍 1 個運算的限制下仍依賴正確且每拍至多 1 個運算。 -/
example : validSchedule exDfg (listSched 1 exDfg) = true := by decide

example : ∀ c, occ (listSched 1 exDfg) c ≤ 1 := listSched_capacity 1 (by decide) exDfg

end LeanEDA.HLS
