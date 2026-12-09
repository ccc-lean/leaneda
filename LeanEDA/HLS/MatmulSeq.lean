/-
LeanEDA / HLS — 時間多工的矩陣乘（roadmap3.x v3.3.0）

`matmulSeqRtl cw w m k n W`：計算 `A · W`（A 為 m×k 輸入、W 為 k×n 常數），只用**一個乘加器**，
共 T = m·n·k 拍：
- 計數器 `mm_c` 由 0 數到 T 後停止；第 t 拍處理輸出元素 idx = t / k 的第 l = t % k 項。
- 運算元以「依計數器值選擇」的多工器鏈（`tabChain`）取得：A 的元素 `a_(i·k+l)` 與權重常數 `W[l·n+j]`
  （i = idx / n、j = idx % n）；權重直接內嵌為常數，不佔輸入埠。
- `mm_z = (l = 0 ? 0 : mm_acc)`、`mm_s = mm_z + a·w`；累加器 `mm_acc` 每拍寫入 `mm_s`；
  輸出暫存器 `o_idx` 只在該元素的最後一拍（t = idx·k + k − 1）寫入 `mm_s`。

精化定理 `matmulSeq_refine`：T 拍之後（及之後的每一拍），輸出埠 `y_idx` 等於 `matmulData m k n A W`。
-/

import LeanEDA.HLS.TensorLower

namespace LeanEDA.HLS

/-- 依計數器值選擇：計數器（運算式 c）等於 t 時取 `f t`（t < T）。 -/
def tabChain (cw : Nat) (c : CombExpr) (f : Nat → CombExpr) : Nat → CombExpr
  | 0 => f 0
  | T + 1 => .mux (.bin .eq c (.const cw (BitVec.ofNat cw T))) (f T) (tabChain cw c f T)

/-- 輸入 A 的元素名稱。 -/
def aName (j : Nat) : SigId := "a_" ++ toString j

/-- 輸出暫存器名稱。 -/
def oName (idx : Nat) : SigId := "o_" ++ toString idx

/-- 輸出埠名稱。 -/
def yName (idx : Nat) : SigId := "y_" ++ toString idx

/-- 第 t 拍讀取的 A 元素索引：i·k + l。 -/
def aIdx (k n t : Nat) : Nat := (t / k / n) * k + t % k

/-- 第 t 拍讀取的權重索引：l·n + j。 -/
def wIdx (k n t : Nat) : Nat := (t % k) * n + (t / k) % n

/-- 計數器：0 數到 T 後停止。 -/
def mmCReg (cw T : Nat) : RegDecl :=
  { name := "mm_c", width := cw, resetVal := 0#cw,
    nextExpr := .bin .add (.sig "mm_c") (.const cw 1#cw),
    enable := some (.bin .ult (.sig "mm_c") (.const cw (BitVec.ofNat cw T))) }

/-- 累加器：計數未滿 T 時每拍寫入 `mm_s`。 -/
def mmAccReg (cw w T : Nat) : RegDecl :=
  { name := "mm_acc", width := w, resetVal := 0#w, nextExpr := .sig "mm_s",
    enable := some (.bin .ult (.sig "mm_c") (.const cw (BitVec.ofNat cw T))) }

/-- 輸出暫存器 idx：只在 t = idx·k + k − 1 時寫入 `mm_s`。 -/
def mmOReg (cw w k idx : Nat) : RegDecl :=
  { name := oName idx, width := w, resetVal := 0#w, nextExpr := .sig "mm_s",
    enable := some (.bin .eq (.sig "mm_c") (.const cw (BitVec.ofNat cw (idx * k + k - 1)))) }

/-- 時間多工矩陣乘的 RTL。 -/
def matmulSeqRtl (cw w m k n : Nat) (Wt : List (BitVec w)) : RtlModule where
  name := "matmul_seq"
  ports := (List.range (m * k)).map (fun j => { name := aName j, width := w, dir := .input }) ++
    (List.range (m * n)).map (fun idx => { name := yName idx, width := w, dir := .output }) ++
    [{ name := "done", width := 1, dir := .output }]
  combLogic :=
    [ { target := "mm_a", expr := tabChain cw (.sig "mm_c") (fun t => .sig (aName (aIdx k n t))) (m * n * k) },
      { target := "mm_b", expr := tabChain cw (.sig "mm_c") (fun t => .const w (Wt.getD (wIdx k n t) 0#w)) (m * n * k) },
      { target := "mm_f", expr := tabChain cw (.sig "mm_c")
          (fun t => .const 1 (if t % k = 0 then 1#1 else 0#1)) (m * n * k) },
      { target := "mm_p", expr := .bin .mul (.sig "mm_a") (.sig "mm_b") },
      { target := "mm_z", expr := .mux (.sig "mm_f") (.const w 0#w) (.sig "mm_acc") },
      { target := "mm_s", expr := .bin .add (.sig "mm_z") (.sig "mm_p") },
      { target := "done", expr := .bin .eq (.sig "mm_c") (.const cw (BitVec.ofNat cw (m * n * k))) } ] ++
    (List.range (m * n)).map (fun idx => { target := yName idx, expr := .sig (oName idx) })
  regs := [mmCReg cw (m * n * k), mmAccReg cw w (m * n * k)] ++ (List.range (m * n)).map (mmOReg cw w k)

/-! ## 正確性證明 -/

theorem ofNat_beq_ofNat (cw a b : Nat) (ha : a < 2 ^ cw) (hb : b < 2 ^ cw) :
    (BitVec.ofNat cw a == BitVec.ofNat cw b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat cw a ≠ BitVec.ofNat cw b := by
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [h, this]

theorem ofNat_ult_ofNat (cw a b : Nat) (ha : a < 2 ^ cw) (hb : b < 2 ^ cw) :
    (BitVec.ofNat cw a).ult (BitVec.ofNat cw b) = decide (a < b) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem tabChain_eval (cw : Nat) (c : CombExpr) (f : Nat → CombExpr) (st : State) (t : Nat)
    (hc : evalExpr st c = some ⟨cw, BitVec.ofNat cw t⟩) :
    ∀ T, t < T → T ≤ 2 ^ cw → evalExpr st (tabChain cw c f T) = evalExpr st (f t)
  | 0, h, _ => absurd h (by omega)
  | T + 1, h, hT => by
    have hcond : evalExpr st (.bin .eq c (.const cw (BitVec.ofNat cw T)))
        = some ⟨1, if t = T then 1#1 else 0#1⟩ := by
      have h2 : BitVec.ofNat cw t = BitVec.ofNat cw T ↔ t = T := by
        rw [← beq_iff_eq, ofNat_beq_ofNat cw t T (by omega) (by omega), decide_eq_true_iff]
      simp only [evalExpr, hc, Option.bind_some]
      simp [h2]
    simp only [tabChain]
    rw [evalExpr.eq_3, hcond]
    by_cases htT : t = T
    · subst htT; simp [asBit]
    · simp [asBit, htT]
      exact tabChain_eval cw c f st t hc T (by omega) (by omega)

theorem evalCombList_cons_some (s : State) (a : CombAssign) (rest : List CombAssign)
    (v : Σ w : Nat, BitVec w) (h : evalExpr s a.expr = some v) :
    evalCombList s (a :: rest) = evalCombList (setSig s a.target v) rest := by
  rw [evalCombList.eq_2, h]; rfl

theorem ne_of_head (s t : String) (h : s.toList.head? ≠ t.toList.head?) : s ≠ t :=
  fun he => h (he ▸ rfl)

@[simp] theorem head_aName (j : Nat) : (aName j).toList.head? = some 'a' := by
  simp [aName, String.toList_append]
@[simp] theorem head_oName (j : Nat) : (oName j).toList.head? = some 'o' := by
  simp [oName, String.toList_append]
@[simp] theorem head_yName (j : Nat) : (yName j).toList.head? = some 'y' := by
  simp [yName, String.toList_append]

theorem prefix_inj (p : String) (i j : Nat) (h : p ++ toString i = p ++ toString j) : i = j := by
  have h2 := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at h2
  exact Nat.repr_injective (String.toList_injective h2)

theorem oName_inj (i j : Nat) (h : oName i = oName j) : i = j := prefix_inj "o_" i j h
theorem yName_inj (i j : Nat) (h : yName i = yName j) : i = j := prefix_inj "y_" i j h


theorem tabChain_eval_out (cw : Nat) (c : CombExpr) (f : Nat → CombExpr) (st : State) (t : Nat)
    (hc : evalExpr st c = some ⟨cw, BitVec.ofNat cw t⟩) (ht : t < 2 ^ cw) :
    ∀ T, T ≤ t → T ≤ 2 ^ cw → evalExpr st (tabChain cw c f T) = evalExpr st (f 0)
  | 0, _, _ => rfl
  | T + 1, h, hT => by
    have hcond : evalExpr st (.bin .eq c (.const cw (BitVec.ofNat cw T)))
        = some ⟨1, 0#1⟩ := by
      have h2 : BitVec.ofNat cw t = BitVec.ofNat cw T ↔ t = T := by
        rw [← beq_iff_eq, ofNat_beq_ofNat cw t T ht (by omega), decide_eq_true_iff]
      simp only [evalExpr, hc, Option.bind_some]
      simp [h2, show t ≠ T by omega]
    simp only [tabChain]
    rw [evalExpr.eq_3, hcond]
    simp [asBit]
    exact tabChain_eval_out cw c f st t hc ht T (by omega) (by omega)

/-- 選擇的步：t < T 時為 t，否則為 0（鏈的預設分支）。 -/
def tsel (T t : Nat) : Nat := if t < T then t else 0

theorem tabChain_eval' (cw : Nat) (c : CombExpr) (f : Nat → CombExpr) (st : State) (t T : Nat)
    (hc : evalExpr st c = some ⟨cw, BitVec.ofNat cw t⟩) (ht : t < 2 ^ cw) (hT : T ≤ 2 ^ cw) :
    evalExpr st (tabChain cw c f T) = evalExpr st (f (tsel T t)) := by
  unfold tsel
  split
  · exact tabChain_eval cw c f st t hc T (by assumption) hT
  · exact tabChain_eval_out cw c f st t hc ht T (by omega) hT

/-- A 的第 (idx, l) 項：A[i·k + l]（i = idx / n）。 -/
def mAt {w : Nat} (A : Nat → BitVec w) (k n idx l : Nat) : BitVec w := A ((idx / n) * k + l)

/-- 權重的第 (idx, l) 項：W[l·n + j]（j = idx % n）。 -/
def wAt {w : Nat} (Wt : List (BitVec w)) (n idx l : Nat) : BitVec w := Wt.getD (l * n + idx % n) 0#w

/-- 輸出元素 idx 的前 r 項部分和。 -/
def partialS {w : Nat} (A : Nat → BitVec w) (Wt : List (BitVec w)) (k n idx r : Nat) : BitVec w :=
  (List.range r).foldl (fun acc l => acc + mAt A k n idx l * wAt Wt n idx l) 0#w

/-- 時間多工矩陣乘在第 t 拍開始時的不變量。 -/
structure SeqInv (cw w m k n : Nat) (Wt : List (BitVec w)) (A : Nat → BitVec w) (s : State) (t : Nat) : Prop where
  ins  : ∀ j < m * k, s (aName j) = some ⟨w, A j⟩
  cnt  : s "mm_c" = some ⟨cw, BitVec.ofNat cw t⟩
  accw : ∃ v, s "mm_acc" = some ⟨w, v⟩
  acc  : t % k ≠ 0 → s "mm_acc" = some ⟨w, partialS A Wt k n (t / k) (t % k)⟩
  outw : ∀ idx < m * n, ∃ v, s (oName idx) = some ⟨w, v⟩
  out  : ∀ idx < m * n, idx * k + k ≤ t → s (oName idx) = some ⟨w, partialS A Wt k n idx k⟩

theorem aIdx_lt (m k n t : Nat) (hk : 0 < k) (ht : t < m * n * k) : aIdx k n t < m * k := by
  unfold aIdx
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  have h1 : t / k < m * n := (Nat.div_lt_iff_lt_mul hk).2 (by rw [Nat.mul_comm (m * n)] at *; simpa [Nat.mul_comm] using ht)
  have h2 : t / k / n < m := (Nat.div_lt_iff_lt_mul hn).2 h1
  have h3 : t % k < k := Nat.mod_lt _ hk
  have h4 : (t / k / n + 1) * k ≤ m * k := Nat.mul_le_mul_right _ h2
  rw [Nat.succ_mul] at h4
  omega

theorem names_nodup (m n : Nat) :
    (["mm_c", "mm_acc"] ++ (List.range (m * n)).map oName).Nodup := by
  rw [List.nodup_append]
  refine ⟨by decide, ?_, ?_⟩
  · exact List.Pairwise.map _ (fun a b h he => h (oName_inj a b he)) List.nodup_range
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨i, _, rfl⟩ := hb
    simp at ha
    rcases ha with rfl | rfl
    · exact ne_of_head _ _ (by simp)
    · exact ne_of_head _ _ (by simp)


/-- 第 t 拍的組合階段（前 7 條指定）結束後的狀態。 -/
def seqComb7 {w : Nat} (s : State) (cw T : Nat) (t : Nat) (va vb : BitVec w) (vf : BitVec 1) (vz : BitVec w) : State :=
  setSig (setSig (setSig (setSig (setSig (setSig (setSig s "mm_a" ⟨w, va⟩) "mm_b" ⟨w, vb⟩)
    "mm_f" ⟨1, vf⟩) "mm_p" ⟨w, va * vb⟩) "mm_z" ⟨w, vz⟩) "mm_s" ⟨w, vz + va * vb⟩)
    "done" ⟨1, if t = T then 1#1 else 0#1⟩

theorem seq_comb (cw w m k n : Nat) (Wt : List (BitVec w)) (A : Nat → BitVec w)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hT : m * n * k < 2 ^ cw)
    (s : State) (t : Nat) (ht : t ≤ m * n * k) (hI : SeqInv cw w m k n Wt A s t)
    (accv : BitVec w) (haccv : s "mm_acc" = some ⟨w, accv⟩) :
    let t' := tsel (m * n * k) t
    let va := A (aIdx k n t')
    let vb := Wt.getD (wIdx k n t') 0#w
    let vf : BitVec 1 := if t' % k = 0 then 1#1 else 0#1
    let vz : BitVec w := if t' % k = 0 then 0#w else accv
    ∃ C, evalCombList s (matmulSeqRtl cw w m k n Wt).combLogic = some C ∧
      (∀ x, x ∉ (List.range (m * n)).map yName → C x = seqComb7 s cw (m * n * k) t va vb vf vz x) ∧
      (∀ idx < m * n, C (yName idx) = s (oName idx)) := by
  intro t' va vb vf vz
  have hTpos : 0 < m * n * k := Nat.mul_pos (Nat.mul_pos hm hn) hk
  have ht' : t' < m * n * k := by
    show tsel (m * n * k) t < m * n * k
    unfold tsel; split <;> omega
  have htc : t < 2 ^ cw := by omega
  have hTle : m * n * k ≤ 2 ^ cw := by omega
  have hc0 : evalExpr s (.sig "mm_c") = some ⟨cw, BitVec.ofNat cw t⟩ := by simp [evalExpr, hI.cnt]
  have e1 : evalExpr s (tabChain cw (.sig "mm_c") (fun t => .sig (aName (aIdx k n t))) (m * n * k))
      = some ⟨w, va⟩ := by
    rw [tabChain_eval' cw _ _ s t _ hc0 htc hTle]
    simp only [evalExpr]
    exact hI.ins _ (aIdx_lt m k n t' hk ht')
  let C1 := setSig s "mm_a" ⟨w, va⟩
  have hc1 : evalExpr C1 (.sig "mm_c") = some ⟨cw, BitVec.ofNat cw t⟩ := by
    simp only [evalExpr, C1]; rw [setSig_other _ _ _ _ (by decide)]; exact hI.cnt
  have e2 : evalExpr C1 (tabChain cw (.sig "mm_c") (fun t => .const w (Wt.getD (wIdx k n t) 0#w)) (m * n * k))
      = some ⟨w, vb⟩ := by
    rw [tabChain_eval' cw _ _ C1 t _ hc1 htc hTle]; rfl
  let C2 := setSig C1 "mm_b" ⟨w, vb⟩
  have hc2 : evalExpr C2 (.sig "mm_c") = some ⟨cw, BitVec.ofNat cw t⟩ := by
    simp only [evalExpr, C2]; rw [setSig_other _ _ _ _ (by decide)]; exact hc1
  have e3 : evalExpr C2 (tabChain cw (.sig "mm_c") (fun t => .const 1 (if t % k = 0 then 1#1 else 0#1)) (m * n * k))
      = some ⟨1, vf⟩ := by
    rw [tabChain_eval' cw _ _ C2 t _ hc2 htc hTle]; rfl
  let C3 := setSig C2 "mm_f" ⟨1, vf⟩
  have e4 : evalExpr C3 (.bin .mul (.sig "mm_a") (.sig "mm_b")) = some ⟨w, va * vb⟩ := by
    simp [evalExpr, C3, C2, C1, setSig]
  let C4 := setSig C3 "mm_p" ⟨w, va * vb⟩
  have e5 : evalExpr C4 (.mux (.sig "mm_f") (.const w 0#w) (.sig "mm_acc")) = some ⟨w, vz⟩ := by
    have hacc4 : C4 "mm_acc" = some ⟨w, accv⟩ := by simp [C4, C3, C2, C1, setSig, haccv]
    have hf4 : C4 "mm_f" = some ⟨1, vf⟩ := by simp [C4, C3, setSig]
    simp only [evalExpr, hf4, hacc4, Option.bind_some, asBit]
    by_cases h0 : t' % k = 0
    · simp [vf, vz, h0]
    · simp [vf, vz, h0]
  let C5 := setSig C4 "mm_z" ⟨w, vz⟩
  have e6 : evalExpr C5 (.bin .add (.sig "mm_z") (.sig "mm_p")) = some ⟨w, vz + va * vb⟩ := by
    simp [evalExpr, C5, C4, setSig]
  let C6 := setSig C5 "mm_s" ⟨w, vz + va * vb⟩
  have e7 : evalExpr C6 (.bin .eq (.sig "mm_c") (.const cw (BitVec.ofNat cw (m * n * k))))
      = some ⟨1, if t = m * n * k then 1#1 else 0#1⟩ := by
    have hc6 : C6 "mm_c" = some ⟨cw, BitVec.ofNat cw t⟩ := by
      simp [C6, C5, C4, C3, C2, C1, setSig, hI.cnt]
    have h2 : BitVec.ofNat cw t = BitVec.ofNat cw (m * n * k) ↔ t = m * n * k := by
      rw [← beq_iff_eq, ofNat_beq_ofNat cw t _ htc hT, decide_eq_true_iff]
    simp only [evalExpr, hc6, Option.bind_some]
    simp [h2]
  let C7 := setSig C6 "done" ⟨1, if t = m * n * k then 1#1 else 0#1⟩
  have hC7 : C7 = seqComb7 s cw (m * n * k) t va vb vf vz := rfl
  -- 輸出別名
  let outs := (List.range (m * n)).map (fun idx => (yName idx, oName idx))
  have hsrcdef : ∀ o ∈ outs, ∃ v, C7 o.2 = some v := by
    intro o ho
    simp only [outs, List.mem_map, List.mem_range] at ho
    obtain ⟨idx, hidx, rfl⟩ := ho
    obtain ⟨v, hv⟩ := hI.outw idx hidx
    refine ⟨⟨w, v⟩, ?_⟩
    simp only [C7, C6, C5, C4, C3, C2, C1]
    repeat rw [setSig_other _ _ _ _ (ne_of_head _ _ (by simp))]
    exact hv
  have hsrcNo : ∀ o ∈ outs, ∀ o' ∈ outs, o.2 ≠ o'.1 := by
    intro o ho o' ho'
    simp only [outs, List.mem_map, List.mem_range] at ho ho'
    obtain ⟨i, _, rfl⟩ := ho
    obtain ⟨j, _, rfl⟩ := ho'
    exact ne_of_head _ _ (by simp)
  have hnd : (outs.map Prod.fst).Nodup := by
    simp only [outs, List.map_map, Function.comp_def]
    exact List.Pairwise.map _ (fun a b h he => h (yName_inj a b he)) List.nodup_range
  obtain ⟨C, hC, hoff, hon⟩ := combM outs C7 hsrcdef hsrcNo hnd
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [matmulSeqRtl, List.cons_append]
    rw [evalCombList_cons_some _ _ _ _ e1, evalCombList_cons_some _ _ _ _ e2,
      evalCombList_cons_some _ _ _ _ e3, evalCombList_cons_some _ _ _ _ e4,
      evalCombList_cons_some _ _ _ _ e5, evalCombList_cons_some _ _ _ _ e6,
      evalCombList_cons_some _ _ _ _ e7, List.nil_append]
    have hl : (List.range (m * n)).map (fun idx => ({ target := yName idx, expr := .sig (oName idx) } : CombAssign))
        = outs.map (fun o => { target := o.1, expr := .sig o.2 }) := by
      simp [outs, List.map_map, Function.comp_def]
    rw [hl]
    exact hC
  · intro x hx
    rw [hoff x (by simpa [outs, List.map_map, Function.comp_def] using hx), hC7]
  · intro idx hidx
    have hm' : (yName idx, oName idx) ∈ outs := by
      simp only [outs, List.mem_map, List.mem_range]; exact ⟨idx, hidx, rfl⟩
    rw [hon _ hm']
    show C7 (oName idx) = s (oName idx)
    simp only [C7, C6, C5, C4, C3, C2, C1]
    repeat rw [setSig_other _ _ _ _ (ne_of_head _ _ (by simp))]


theorem ofNat_add_one' (w n : Nat) : BitVec.ofNat w n + 1#w = BitVec.ofNat w (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem divmod_of (k q r : Nat) (hr : r < k) : (q * k + r) / k = q ∧ (q * k + r) % k = r := by
  have hk : 0 < k := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem t_decomp (t k : Nat) : t = (t / k) * k + t % k := by
  rw [Nat.mul_comm]; exact (Nat.div_add_mod t k).symm

theorem partialS_succ {w : Nat} (A : Nat → BitVec w) (Wt : List (BitVec w)) (k n idx r : Nat) :
    partialS A Wt k n idx (r + 1) = partialS A Wt k n idx r + mAt A k n idx r * wAt Wt n idx r := by
  simp [partialS, List.range_succ, List.foldl_append]

theorem seq_step (cw w m k n : Nat) (Wt : List (BitVec w)) (A : Nat → BitVec w)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hT : m * n * k < 2 ^ cw)
    (s : State) (t : Nat) (ht : t ≤ m * n * k) (hI : SeqInv cw w m k n Wt A s t) :
    ∃ s', stepClock (matmulSeqRtl cw w m k n Wt) s false = some s' ∧
      SeqInv cw w m k n Wt A s' (if t < m * n * k then t + 1 else t) ∧
      ∀ idx < m * n, s' (yName idx) = s (oName idx) := by
  obtain ⟨accv, haccv⟩ := hI.accw
  obtain ⟨C, hC, hoff, hon⟩ := seq_comb cw w m k n Wt A hk hm hn hT s t ht hI accv haccv
  generalize ht'def : tsel (m * n * k) t = t' at hoff
  have htc : t < 2 ^ cw := by omega
  let va := A (aIdx k n t')
  let vb := Wt.getD (wIdx k n t') 0#w
  let vf : BitVec 1 := if t' % k = 0 then 1#1 else 0#1
  let vz : BitVec w := if t' % k = 0 then 0#w else accv
  have hnotY : ∀ x, x.toList.head? ≠ some 'y' → x ∉ (List.range (m * n)).map yName := by
    intro x hx hm'
    simp only [List.mem_map, List.mem_range] at hm'
    obtain ⟨i, _, rfl⟩ := hm'
    exact hx (head_yName i)
  -- C 在暫存器與輸入上的值
  have hCc : C "mm_c" = some ⟨cw, BitVec.ofNat cw t⟩ := by
    rw [hoff _ (hnotY _ (by decide))]; simp [seqComb7, setSig, hI.cnt]
  have hCacc : C "mm_acc" = some ⟨w, accv⟩ := by
    rw [hoff _ (hnotY _ (by decide))]; simp [seqComb7, setSig, haccv]
  have hCs : C "mm_s" = some ⟨w, vz + va * vb⟩ := by
    rw [hoff _ (hnotY _ (by decide))]; simp [seqComb7, setSig]; rfl
  have hCo : ∀ idx, C (oName idx) = s (oName idx) := by
    intro idx
    rw [hoff _ (hnotY _ (by simp))]
    simp only [seqComb7]
    repeat rw [setSig_other _ _ _ _ (ne_of_head _ _ (by simp))]
  have hCa : ∀ j, C (aName j) = s (aName j) := by
    intro j
    rw [hoff _ (hnotY _ (by simp))]
    simp only [seqComb7]
    repeat rw [setSig_other _ _ _ _ (ne_of_head _ _ (by simp))]
  -- 致能
  have hen : evalExpr C (.bin .ult (.sig "mm_c") (.const cw (BitVec.ofNat cw (m * n * k))))
      = some ⟨1, if t < m * n * k then 1#1 else 0#1⟩ := by
    simp only [evalExpr, hCc, Option.bind_some]
    simp [ofNat_ult_ofNat cw t _ htc hT]
  have heo : ∀ idx < m * n, evalExpr C (.bin .eq (.sig "mm_c") (.const cw (BitVec.ofNat cw (idx * k + k - 1))))
      = some ⟨1, if t = idx * k + k - 1 then 1#1 else 0#1⟩ := by
    intro idx hidx
    have hb : idx * k + k - 1 < 2 ^ cw := by
      have : (idx + 1) * k ≤ m * n * k := Nat.mul_le_mul_right _ hidx
      rw [Nat.succ_mul] at this
      omega
    have h2 : BitVec.ofNat cw t = BitVec.ofNat cw (idx * k + k - 1) ↔ t = idx * k + k - 1 := by
      rw [← beq_iff_eq, ofNat_beq_ofNat cw t _ htc hb, decide_eq_true_iff]
    simp only [evalExpr, hCc, Option.bind_some]
    simp [h2]
  have hCs' : C "mm_s" = some ⟨w, vz + va * vb⟩ := hCs
  have hTpos : 0 < m * n * k := Nat.mul_pos (Nat.mul_pos hm hn) hk
  -- 暫存器的下一值
  let cNext : BitVec cw := if t < m * n * k then BitVec.ofNat cw (t + 1) else BitVec.ofNat cw t
  let aNext : BitVec w := if t < m * n * k then vz + va * vb else accv
  have hnc : nextRegVal C (mmCReg cw (m * n * k)) false = some ⟨cw, cNext⟩ := by
    simp only [mmCReg, nextRegVal, hen, Option.bind_some, asBit]
    by_cases h : t < m * n * k
    · simp [h, cNext, evalExpr, hCc, ofNat_add_one']
    · simp [h, cNext, hCc]
  have hna : nextRegVal C (mmAccReg cw w (m * n * k)) false = some ⟨w, aNext⟩ := by
    simp only [mmAccReg, nextRegVal, hen, Option.bind_some, asBit]
    by_cases h : t < m * n * k
    · simp [h, aNext, evalExpr, hCs']
    · simp [h, aNext, hCacc]
  have hno : ∀ idx < m * n, ∃ v, nextRegVal C (mmOReg cw w k idx) false = some ⟨w, v⟩ ∧
      (t = idx * k + k - 1 → v = vz + va * vb) ∧
      (t ≠ idx * k + k - 1 → s (oName idx) = some ⟨w, v⟩) := by
    intro idx hidx
    obtain ⟨ov, hov⟩ := hI.outw idx hidx
    by_cases h : t = idx * k + k - 1
    · refine ⟨vz + va * vb, ?_, fun _ => rfl, fun h' => absurd h h'⟩
      simp only [mmOReg, nextRegVal, heo idx hidx, Option.bind_some, asBit]
      simp [h, evalExpr, hCs']
    · refine ⟨ov, ?_, fun h' => absurd h' h, fun _ => hov⟩
      simp only [mmOReg, nextRegVal, heo idx hidx, Option.bind_some, asBit]
      simp [h, hCo, hov]
  have hregs : (matmulSeqRtl cw w m k n Wt).regs =
      [mmCReg cw (m * n * k), mmAccReg cw w (m * n * k)] ++ (List.range (m * n)).map (mmOReg cw w k) := rfl
  have hnames : ((matmulSeqRtl cw w m k n Wt).regs.map RegDecl.name).Nodup := by
    have : (matmulSeqRtl cw w m k n Wt).regs.map RegDecl.name = ["mm_c", "mm_acc"] ++ (List.range (m * n)).map oName := by
      simp [hregs, mmCReg, mmAccReg, mmOReg, List.map_map, Function.comp_def]
    rw [this]; exact names_nodup m n
  have hall : ∀ r ∈ (matmulSeqRtl cw w m k n Wt).regs, ∃ v, nextRegVal C r false = some v := by
    intro r hr
    rw [hregs] at hr
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with (rfl | rfl | h) | ⟨idx, hidx, rfl⟩
    · exact ⟨_, hnc⟩
    · exact ⟨_, hna⟩
    · cases h
    · obtain ⟨v, hv, _⟩ := hno idx hidx; exact ⟨_, hv⟩
  obtain ⟨F, hF⟩ := updateRegs_exists C _ C hall
  have hstep : stepClock (matmulSeqRtl cw w m k n Wt) s false = some F := by
    unfold stepClock; rw [hC]; exact hF
  have hFc : F "mm_c" = some ⟨cw, cNext⟩ :=
    updateRegs_get C _ C F _ _ hF hnames (by rw [hregs]; simp) hnc
  have hFa : F "mm_acc" = some ⟨w, aNext⟩ :=
    updateRegs_get C _ C F _ _ hF hnames (by rw [hregs]; simp) hna
  have hFo : ∀ idx < m * n, ∃ v, F (oName idx) = some ⟨w, v⟩ ∧
      (t = idx * k + k - 1 → v = vz + va * vb) ∧ (t ≠ idx * k + k - 1 → s (oName idx) = some ⟨w, v⟩) := by
    intro idx hidx
    obtain ⟨v, hv, h1, h2⟩ := hno idx hidx
    refine ⟨v, ?_, h1, h2⟩
    exact updateRegs_get C _ C F (mmOReg cw w k idx) _ hF hnames
      (by rw [hregs]; simp only [List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨idx, hidx, rfl⟩) hv
  have hFother : ∀ x, x ≠ "mm_c" → x ≠ "mm_acc" → (∀ idx, x ≠ oName idx) → F x = C x := by
    intro x h1 h2 h3
    apply updateRegs_other C _ C F x hF
    intro r hr
    rw [hregs] at hr
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with (rfl | rfl | h) | ⟨idx, _, rfl⟩
    · exact fun h => h1 h.symm
    · exact fun h => h2 h.symm
    · cases h
    · exact fun h => h3 idx h.symm
  -- 算術
  refine ⟨F, hstep, ?_, ?_⟩
  · constructor
    · intro j hj
      rw [hFother _ (ne_of_head _ _ (by simp)) (ne_of_head _ _ (by simp))
        (fun idx => ne_of_head _ _ (by simp)), hCa j]
      exact hI.ins j hj
    · rw [hFc]; by_cases h : t < m * n * k <;> simp [h, cNext]
    · exact ⟨_, hFa⟩
    · intro hmod
      rw [hFa]
      by_cases h : t < m * n * k
      · have ht' : t' = t := by rw [← ht'def]; simp [tsel, h]
        simp only [h, ite_true] at hmod ⊢
        have hr : t % k < k := Nat.mod_lt _ hk
        have hr1 : t % k + 1 < k := by
          rcases Nat.lt_or_ge (t % k + 1) k with h1 | h1
          · exact h1
          · exfalso; apply hmod
            have : t + 1 = (t / k + 1) * k := by
              have := t_decomp t k; rw [Nat.succ_mul]; omega
            rw [this, Nat.mul_mod_left]
        have hdm := divmod_of k (t / k) (t % k + 1) hr1
        have he : t + 1 = t / k * k + (t % k + 1) := by have := t_decomp t k; omega
        simp only [aNext, h, ite_true]
        rw [he, hdm.1, hdm.2, partialS_succ]
        have hz : vz = partialS A Wt k n (t / k) (t % k) := by
          show (if t' % k = 0 then 0#w else accv) = _
          rw [ht']
          by_cases h0 : t % k = 0
          · simp [h0, partialS]
          · have := hI.acc h0
            rw [haccv] at this
            simp only [h0, ite_false]
            have := Option.some.inj this
            simp at this
            exact this
        have hp : va * vb = mAt A k n (t / k) (t % k) * wAt Wt n (t / k) (t % k) := by
          show A (aIdx k n t') * Wt.getD (wIdx k n t') 0#w = _
          rw [ht']; rfl
        rw [hz, hp]
      · simp only [h, ite_false] at hmod ⊢
        exact absurd (by have : t = m * n * k := by omega
                         rw [this, Nat.mul_mod_left]) hmod
    · intro idx hidx
      obtain ⟨v, hv, _⟩ := hFo idx hidx
      exact ⟨v, hv⟩
    · intro idx hidx hle
      obtain ⟨v, hv, h1, h2⟩ := hFo idx hidx
      rw [hv]
      by_cases h : t < m * n * k
      · simp only [h, ite_true] at hle
        have ht' : t' = t := by rw [← ht'def]; simp [tsel, h]
        by_cases he : t = idx * k + k - 1
        · rw [h1 he]
          have hk1 : k - 1 < k := by omega
          have hdm := divmod_of k idx (k - 1) hk1
          have he' : t = idx * k + (k - 1) := by omega
          have hpk : partialS A Wt k n idx k = partialS A Wt k n idx (k - 1 + 1) := by
            rw [Nat.sub_add_cancel hk]
          rw [hpk, partialS_succ]
          have hz : vz = partialS A Wt k n idx (k - 1) := by
            show (if t' % k = 0 then 0#w else accv) = _
            rw [ht', he', hdm.2]
            by_cases h0 : k - 1 = 0
            · simp [h0, partialS]
            · have hacc := hI.acc (by rw [he', hdm.2]; exact h0)
              rw [haccv, he', hdm.1, hdm.2] at hacc
              simp only [h0, ite_false]
              have := Option.some.inj hacc
              simp at this
              exact this
          have hp : va * vb = mAt A k n idx (k - 1) * wAt Wt n idx (k - 1) := by
            show A (aIdx k n t') * Wt.getD (wIdx k n t') 0#w = _
            rw [ht', he']
            simp only [aIdx, wIdx, hdm.1, hdm.2]
            rfl
          rw [hz, hp]
        · have hle' : idx * k + k ≤ t := by omega
          have := hI.out idx hidx hle'
          rw [h2 he] at this
          exact this
      · simp only [h, ite_false] at hle
        have hne : t ≠ idx * k + k - 1 := by omega
        have := hI.out idx hidx hle
        rw [h2 hne] at this
        exact this
  · intro idx hidx
    rw [hFother _ (ne_of_head _ _ (by simp)) (ne_of_head _ _ (by simp))
      (fun i => ne_of_head _ _ (by simp)), hon idx hidx]


/-- 時間多工矩陣乘的逐週期軌跡（無 reset）。 -/
def seqTrace (M : RtlModule) (st0 : State) : Nat → Option State
  | 0 => some st0
  | t + 1 => do
    let s ← seqTrace M st0 t
    stepClock M s false

theorem seq_trace_inv (cw w m k n : Nat) (Wt : List (BitVec w)) (A : Nat → BitVec w)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hT : m * n * k < 2 ^ cw)
    (st0 : State) (h0 : SeqInv cw w m k n Wt A st0 0) :
    ∀ t, ∃ s, seqTrace (matmulSeqRtl cw w m k n Wt) st0 t = some s ∧
      SeqInv cw w m k n Wt A s (min t (m * n * k)) := by
  intro t
  induction t with
  | zero => exact ⟨st0, rfl, by simpa using h0⟩
  | succ t ih =>
    obtain ⟨s, hs, hinv⟩ := ih
    obtain ⟨s', h1, h2, _⟩ := seq_step cw w m k n Wt A hk hm hn hT s _ (Nat.min_le_right _ _) hinv
    refine ⟨s', by simp only [seqTrace, hs, Option.bind_some]; exact h1, ?_⟩
    have : (if min t (m * n * k) < m * n * k then min t (m * n * k) + 1 else min t (m * n * k))
        = min (t + 1) (m * n * k) := by
      by_cases h : t < m * n * k
      · simp [Nat.min_eq_left (Nat.le_of_lt h), h]; omega
      · simp [Nat.min_eq_right (Nat.le_of_not_lt h)]; omega
    rw [← this]; exact h2

/-- 矩陣乘資料的第 idx 個元素就是部分和走完 k 項。 -/
theorem matmulData_getD {w : Nat} (m k n : Nat) (Al Wt : List (BitVec w)) (idx : Nat) (hidx : idx < m * n) :
    (matmulData m k n Al Wt).getD idx 0#w = partialS (fun j => Al.getD j 0#w) Wt k n idx k := by
  simp only [matmulData, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some]
  rfl

/--
時間多工矩陣乘的精化定理（roadmap3.x v3.3.0）。

前提：k、m、n > 0；計數器夠寬（T = m·n·k < 2^cw）；初始狀態為 reset 後的狀態
（計數器 0、累加器與輸出暫存器有 w 位元值）且輸入埠 `a_j` 綁定 A 的元素。

結論：第 T 拍之後的每一拍，輸出埠 `y_idx` 等於 `matmulData m k n A W` 的第 idx 個元素。
-/
theorem matmulSeq_refine (cw w m k n : Nat) (Wt Al : List (BitVec w))
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hT : m * n * k < 2 ^ cw)
    (st0 : State)
    (hin : ∀ j < m * k, st0 (aName j) = some ⟨w, Al.getD j 0#w⟩)
    (hc : st0 "mm_c" = some ⟨cw, 0#cw⟩)
    (hacc : ∃ v, st0 "mm_acc" = some ⟨w, v⟩)
    (hout : ∀ idx < m * n, ∃ v, st0 (oName idx) = some ⟨w, v⟩) :
    ∀ t, m * n * k ≤ t → ∃ s, seqTrace (matmulSeqRtl cw w m k n Wt) st0 (t + 1) = some s ∧
      ∀ idx < m * n, s (yName idx) = some ⟨w, (matmulData m k n Al Wt).getD idx 0#w⟩ := by
  intro t ht
  have h0 : SeqInv cw w m k n Wt (fun j => Al.getD j 0#w) st0 0 :=
    { ins := hin, cnt := by rw [hc], accw := hacc,
      acc := fun h => absurd (Nat.zero_mod k) h, outw := hout,
      out := fun idx _ hle => absurd hle (by omega) }
  obtain ⟨s, hs, hinv⟩ := seq_trace_inv cw w m k n Wt _ hk hm hn hT st0 h0 t
  rw [Nat.min_eq_right ht] at hinv
  obtain ⟨s', h1, _, h3⟩ := seq_step cw w m k n Wt _ hk hm hn hT s _ (Nat.le_refl _) hinv
  refine ⟨s', by simp only [seqTrace, hs, Option.bind_some]; exact h1, fun idx hidx => ?_⟩
  rw [h3 idx hidx, matmulData_getD m k n Al Wt idx hidx]
  apply hinv.out idx hidx
  have : (idx + 1) * k ≤ m * n * k := Nat.mul_le_mul_right _ hidx
  rw [Nat.succ_mul] at this
  exact this


/-! ## 與張量圖語義的連結 -/

/-- 單層線性運算的張量圖：`x · W`（x 為 m×k 輸入、W 為 k×n 常數）。 -/
def mmGraph {w : Nat} (m k n : Nat) (Wt : List (BitVec w)) : TGraph w where
  nodes := [.input [m, k], .const [k, n] Wt, .matmul 0 1]
  output := 2

/-- `mmGraph` 的參考語義就是 `matmulData`（任意 m、k、n）。 -/
theorem mmGraph_eval {w : Nat} (m k n : Nat) (Wt : List (BitVec w)) (env : Nat → List (BitVec w))
    (hk : 0 < k) (hW : Wt.length = k * n) :
    (mmGraph m k n Wt).eval env = .ok (matmulData m k n (env 0) Wt) := by
  simp [TGraph.eval, TGraph.validate, TGraph.inferShapes, inferShapesAux, TNode.shapeOf, TNode.refs,
    Shape.numel, hW, hk, mmGraph, TGraph.evalNodes, evalNodesAux, TNode.evalWith]
  rfl

/-! ## 範例 -/

/-- 2×2 · 2×2（權重 [[1,2],[3,4]]），8 位元資料、4 位元計數器（T = 8）。 -/
def mmSeq2 : RtlModule := matmulSeqRtl 4 8 2 2 2 [1#8, 2#8, 3#8, 4#8]

example : checkModule mmSeq2 = none := by rfl

/-- `mmSeq2` 的精化：第 8 拍之後輸出等於 `x · W`。 -/
theorem mmSeq2_refine (Al : List (BitVec 8)) (st0 : State)
    (hin : ∀ j < 4, st0 (aName j) = some ⟨8, Al.getD j 0#8⟩)
    (hc : st0 "mm_c" = some ⟨4, 0#4⟩) (hacc : ∃ v, st0 "mm_acc" = some ⟨8, v⟩)
    (hout : ∀ idx < 4, ∃ v, st0 (oName idx) = some ⟨8, v⟩) :
    ∀ t, 8 ≤ t → ∃ s, seqTrace mmSeq2 st0 (t + 1) = some s ∧
      ∀ idx < 4, s (yName idx) = some ⟨8, (matmulData 2 2 2 Al [1#8, 2#8, 3#8, 4#8]).getD idx 0#8⟩ :=
  matmulSeq_refine 4 8 2 2 2 _ Al (by decide) (by decide) (by decide) (by decide) st0 hin hc hacc hout

end LeanEDA.HLS
