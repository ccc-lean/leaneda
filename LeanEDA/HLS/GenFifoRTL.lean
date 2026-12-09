/-
LeanEDA / HLS — 通用深度 FIFO 的 RTL 與精化（roadmap2.x v2.2.0，C2）

`fifoNRtl n w`：深度 n 的 FIFO（槽位表示同 `fifo4Rtl`：fv_i 有效位、fd_i 資料）。
次態只依賴 i-1、i、i+1 三槽與 in_valid / out_ready（以 `fvAt` / `fdAt` 處理邊界）。

精化 `gfifo_refine`：狀態對應 `GF` 成立且 |q| ≤ n 時，單步 RTL 存在，且結果對應 `fifoNStep n`。

關鍵引理：出列後的佔用槽數 m（= |q| 或 |q|-1）滿足 bv_i ⟺ i < m（`bv_iff`）；
其餘（push、資料）皆由 m 與 `decide` 算術得出。
-/

import LeanEDA.HLS.Fifo4RTL
import LeanEDA.HLS.FifoOrder
import LeanEDA.HLS.MemRegs

namespace LeanEDA.HLS

/-- 第 i 槽有效位（i ≥ n 時為常數 0）。 -/
def fvAt (n i : Nat) : CombExpr := if i < n then var (fvName i) else cst 0#1
/-- 第 i 槽資料（i ≥ n 時為常數 0）。 -/
def fdAt (n w i : Nat) : CombExpr := if i < n then var (fdName i) else cst 0#w
/-- 出列 = 頭槽有效 ∧ out_ready。 -/
def popG (n : Nat) : CombExpr := .bin .and (fvAt n 0) (var "out_ready")
/-- 出列後第 i 槽有效。 -/
def bvG (n i : Nat) : CombExpr :=
  .bin .or (.bin .and (popG n) (fvAt n (i+1))) (.bin .and (.bin .xor (popG n) (cst 1#1)) (fvAt n i))
/-- 出列後第 i 槽資料。 -/
def bdG (n w i : Nat) : CombExpr := muxE (popG n) (fdAt n w (i+1)) (fdAt n w i)
/-- 接受 = in_valid ∧ 出列後末槽空。 -/
def accG (n : Nat) : CombExpr := .bin .and (var "in_valid") (.bin .xor (bvG n (n-1)) (cst 1#1))
/-- 第 i 槽的前一槽條件（第 0 槽恆真）。 -/
def prevG (n : Nat) : Nat → CombExpr
  | 0 => cst 1#1
  | j+1 => bvG n j
/-- 第 i 槽寫入條件。 -/
def pushG (n i : Nat) : CombExpr :=
  .bin .and (accG n) (.bin .and (.bin .xor (bvG n i) (cst 1#1)) (prevG n i))
def fvRegG (n i : Nat) : RegDecl :=
  { name := fvName i, width := 1, resetVal := 0#1, nextExpr := .bin .or (bvG n i) (pushG n i) }
def fdRegG (n w i : Nat) : RegDecl :=
  { name := fdName i, width := w, resetVal := 0#w, nextExpr := muxE (pushG n i) (var "in_d") (bdG n w i) }

/-- 深度 n 的 FIFO RTL（寬度 w）。 -/
def fifoNRtl (n w : Nat) : RtlModule where
  name := "fifo_n" ++ toString n
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := [
    { target := "in_ready", expr := .bin .or (.bin .xor (fvAt n (n-1)) (cst 1#1)) (popG n) },
    { target := "out_valid", expr := fvAt n 0 },
    { target := "out_d", expr := fdAt n w 0 } ]
  regs := (List.range n).map (fvRegG n) ++ (List.range n).map (fdRegG n w)

/-- 狀態對應（通用 n）：槽有效位、資料（有效槽）與控制輸入。 -/
def GF (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool) : Prop :=
  (∀ j < n, S (fvName j) = some ⟨1, BitVec.ofBool (decide (j < q.length))⟩) ∧
  (∀ j < n, ∃ v : (Σ w'' : Nat, BitVec w''), S (fdName j) = some v ∧ v.1 = w) ∧
  (∀ j < q.length, S (fdName j) = some ⟨w, q.getD j (0#w)⟩) ∧
  S "in_valid" = some ⟨1, BitVec.ofBool iv⟩ ∧ S "in_d" = some ⟨w, din⟩ ∧
  S "out_ready" = some ⟨1, BitVec.ofBool orr⟩

/-! ## 求值引理 -/

theorem band1 (a b : Bool) : (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl
theorem bor1 (a b : Bool) : (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl
theorem bxor1 (a b : Bool) : (BitVec.ofBool a ^^^ BitVec.ofBool b) = BitVec.ofBool (xor a b) := by
  cases a <;> cases b <;> rfl
/-- 與常數 1 的 and 為恆等。 -/
theorem band_one (a : Bool) : (BitVec.ofBool a &&& (1#1)) = BitVec.ofBool a := by
  cases a <;> rfl
/-- 1-bit 反相（xor 1）。 -/
theorem bnot1 (a : Bool) : (BitVec.ofBool a ^^^ (1#1)) = BitVec.ofBool (!a) := by
  cases a <;> rfl

/-- 出列條件（與 `fifoNStep` 一致）。 -/
def popB {w : Nat} (q : FifoN w) (orr : Bool) : Bool := decide (0 < q.length) && orr

/-- 出列後佔用槽數 m。 -/
def mOf {w : Nat} (q : FifoN w) (orr : Bool) : Nat := if popB q orr then q.length - 1 else q.length

theorem ev_fvAt (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) (j : Nat) :
    evalExpr S (fvAt n j) = some ⟨1, BitVec.ofBool (decide (j < q.length))⟩ := by
  obtain ⟨hfv, -, -, -, -, -⟩ := h
  unfold fvAt
  split
  · exact hfv j ‹_›
  · rw [decide_eq_false (by omega)]
    rfl

theorem ev_fdAt_val (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) (j : Nat) (hj : j < q.length) :
    evalExpr S (fdAt n w j) = some ⟨w, q.getD j (0#w)⟩ := by
  obtain ⟨-, -, hfdV, -, -, -⟩ := h
  unfold fdAt
  split
  · exact hfdV j hj
  · omega

theorem ev_fdAt_w (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (j : Nat) :
    ∃ v : (Σ w'' : Nat, BitVec w''), evalExpr S (fdAt n w j) = some v ∧ v.1 = w := by
  obtain ⟨-, hfdW, -, -, -, -⟩ := h
  unfold fdAt
  split
  · obtain ⟨v, hv, hvw⟩ := hfdW j ‹_›
    exact ⟨v, by simp [evalExpr, var, hv], hvw⟩
  · exact ⟨⟨w, 0#w⟩, by simp [evalExpr, cst], rfl⟩

theorem ev_pop (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) :
    evalExpr S (popG n) = some ⟨1, BitVec.ofBool (popB q orr)⟩ := by
  have e0 := ev_fvAt n w S q iv din orr h hL 0
  obtain ⟨-, -, -, -, -, hor⟩ := h
  simp [popG, evalExpr, e0, var, hor, popB, band1]

/-- 出列後佔用：bv_i ⟺ i < m。 -/
theorem bool_bv_id {w : Nat} (q : FifoN w) (orr : Bool) (i : Nat) :
    ((popB q orr && decide (i + 1 < q.length)) || (!popB q orr && decide (i < q.length)))
      = decide (i < mOf q orr) := by
  unfold mOf
  by_cases hp : popB q orr = true
  · simp only [hp, if_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    by_cases hi : i + 1 < q.length
    · simp [hi] <;> omega
    · simp [hi] <;> omega
  · simp [hp]

/-- 接受條件（出列後仍有空間）的 Bool 形式。 -/
def accS {w : Nat} (n : Nat) (q : FifoN w) (iv : Bool) (orr : Bool) : Bool :=
  iv && !decide (n - 1 < mOf q orr)

/-- 第 i 槽寫入條件的 Bool 形式（前一槽條件：第 0 槽恆真）。 -/
def prevS {w : Nat} (q : FifoN w) (orr : Bool) : Nat → Bool
  | 0 => true
  | j+1 => decide (j < mOf q orr)

def pushS {w : Nat} (n : Nat) (q : FifoN w) (iv : Bool) (orr : Bool) (i : Nat) : Bool :=
  accS n q iv orr && !decide (i < mOf q orr) && prevS q orr i

theorem ev_bv (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) (i : Nat) :
    evalExpr S (bvG n i) = some ⟨1, BitVec.ofBool (decide (i < mOf q orr))⟩ := by
  have ep := ev_pop n w S q iv din orr h hL
  have e1 := ev_fvAt n w S q iv din orr h hL (i+1)
  have e0 := ev_fvAt n w S q iv din orr h hL i
  have hid := bool_bv_id q orr i
  simp [bvG, evalExpr, ep, e1, e0, cst]
  rw [bnot1]
  simp only [band1, bor1]
  congr 1

theorem ev_acc (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) :
    evalExpr S (accG n) = some ⟨1, BitVec.ofBool (accS n q iv orr)⟩ := by
  have eb := ev_bv n w S q iv din orr h hL (n-1)
  obtain ⟨-, -, -, hiv, -, -⟩ := h
  simp [accG, evalExpr, eb, hiv, var, cst]
  try rw [bnot1]
  try simp only [band1]
  try rfl

theorem ev_push (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) (i : Nat) :
    evalExpr S (pushG n i) = some ⟨1, BitVec.ofBool (pushS n q iv orr i)⟩ := by
  have ea := ev_acc n w S q iv din orr h hL
  have eb := ev_bv n w S q iv din orr h hL i
  cases i with
  | zero =>
    simp [pushG, prevG, prevS, pushS, evalExpr, ea, eb, cst, Bool.and_assoc]
    try rw [bnot1]
    try simp only [band1, band_one]
    try rfl
  | succ j =>
    have ebj := ev_bv n w S q iv din orr h hL j
    simp [pushG, prevG, prevS, pushS, evalExpr, ea, eb, ebj, cst, Bool.and_assoc]
    try rw [bnot1]
    try simp only [band1]
    try rfl

/-- `fifoNStep` 的列表形式：出列後的尾段，接上被接受的輸入。 -/
theorem fifo_shape {w : Nat} (n : Nat) (hn : 1 ≤ n) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (hL : q.length ≤ n) :
    fifoNStep n iv din orr q
      = q.drop (if popB q orr then 1 else 0) ++ (if accS n q iv orr then [din] else []) := by
  cases q with
  | nil => cases iv <;> simp [fifoNStep, popB, accS, mOf] <;> omega
  | cons d t =>
    have hL' : t.length + 1 ≤ n := by simpa using hL
    clear hL
    by_cases hc1 : t.length + 1 ≤ n - 1 <;> by_cases hc2 : t.length < n <;>
      cases orr <;> cases iv <;> simp [fifoNStep, popB, accS, mOf, List.length_cons, hc1, hc2] <;> omega

/-- 長度：`|q'| = 佔用槽數 m + 接受位。 -/
theorem fifo_len {w : Nat} (n : Nat) (hn : 1 ≤ n) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (hL : q.length ≤ n) :
    (fifoNStep n iv din orr q).length = mOf q orr + (if accS n q iv orr then 1 else 0) := by
  rw [fifo_shape n hn q iv din orr hL]
  simp only [List.length_append, List.length_drop, List.length_nil, List.length_singleton]
  unfold mOf
  split <;> split <;> simp [*] <;> omega

/-- 第 j 槽有效位的次態（Bool 形式）等於 |q'| > j。 -/
theorem fv_next_eq {w : Nat} (n : Nat) (q : FifoN w) (iv : Bool) (orr : Bool) (j : Nat) :
    (decide (j < mOf q orr) || pushS n q iv orr j)
      = decide (j < mOf q orr + (if accS n q iv orr then 1 else 0)) := by
  unfold pushS prevS
  cases ha : accS n q iv orr <;> simp only [ha, Bool.false_and, Bool.and_false, if_true, if_false] <;>
    (cases j with
     | zero => simp
     | succ k => by_cases hk : k < mOf q orr <;> by_cases hk1 : k + 1 < mOf q orr <;>
         simp [hk, hk1] <;> omega)

theorem ofBool_beq_one (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
  cases b <;> rfl

/-- 條件為已知 1 位元布林值時，mux 求值等於選定的分支。 -/
theorem mux1_val (S : State) (c t f : CombExpr) (b : Bool)
    (hc : evalExpr S c = some ⟨1, BitVec.ofBool b⟩) :
    evalExpr S (muxE c t f) = evalExpr S (if b then t else f) := by
  rw [muxE_eval, hc]
  cases b <;> simp [asBit, ofBool_beq_one]

theorem pushS_eq_m {w : Nat} (n : Nat) (q : FifoN w) (iv : Bool) (orr : Bool) (j : Nat)
    (hp : pushS n q iv orr j = true) : accS n q iv orr = true ∧ j = mOf q orr := by
  unfold pushS prevS at hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨ha, hn⟩, hpr⟩ := hp
  refine ⟨ha, ?_⟩
  cases j with
  | zero => simp at hn hpr; omega
  | succ k => simp at hn hpr; omega

theorem pushS_at_m {w : Nat} (n : Nat) (q : FifoN w) (iv : Bool) (orr : Bool)
    (ha : accS n q iv orr = true) : pushS n q iv orr (mOf q orr) = true := by
  unfold pushS prevS
  cases hm : mOf q orr with
  | zero => simp [ha]
  | succ k => simp [ha]

theorem lt_of_not_push {w : Nat} (n : Nat) (q : FifoN w) (iv : Bool) (orr : Bool) (j : Nat)
    (hj : j < mOf q orr + (if accS n q iv orr then 1 else 0))
    (hnp : pushS n q iv orr j = false) : j < mOf q orr := by
  rcases Nat.lt_or_ge j (mOf q orr) with h | h
  · exact h
  · exfalso
    have ha : accS n q iv orr = true := by
      cases ha : accS n q iv orr
      · simp [ha] at hj; omega
      · rfl
    have hjm : j = mOf q orr := by simp [ha] at hj; omega
    have hp := pushS_at_m n q iv orr ha
    rw [← hjm] at hp
    rw [hp] at hnp
    exact absurd hnp (by simp)

theorem len_drop_eq {w : Nat} (q : FifoN w) (orr : Bool) :
    (q.drop (if popB q orr then 1 else 0)).length = mOf q orr := by
  unfold mOf
  cases popB q orr <;> simp

/-- 資料槽次態：|q'| > j 時等於 q' 的第 j 項。 -/
theorem data_val (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hn : 1 ≤ n) (hL : q.length ≤ n) (j : Nat) (hjn : j < n)
    (hjq : j < (fifoNStep n iv din orr q).length) :
    evalExpr S (fdRegG n w j).nextExpr = some ⟨w, (fifoNStep n iv din orr q).getD j (0#w)⟩ := by
  have hc := ev_push n w S q iv din orr h hL j
  have hsh := fifo_shape n hn q iv din orr hL
  have hlen := fifo_len n hn q iv din orr hL
  have hdin : S "in_d" = some ⟨w, din⟩ := h.2.2.2.2.1
  unfold fdRegG
  simp only
  rw [mux1_val S _ _ _ _ hc]
  rw [hsh]
  split
  · -- 寫入：j = m，資料為 din
    rename_i hP
    obtain ⟨ha, hjm⟩ := pushS_eq_m n q iv orr j hP
    simp only [ha, if_true]
    simp only [var, evalExpr, hdin]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len_drop_eq]; omega)]
    rw [len_drop_eq, hjm]
    simp
  · -- 不寫入：取出列後的舊資料
    rename_i hP
    have hjm' := lt_of_not_push n q iv orr j (by rw [hlen] at hjq; exact hjq) (by simpa using hP)
    have hp := ev_pop n w S q iv din orr h hL
    unfold bdG
    rw [mux1_val S _ _ _ _ hp]
    cases hb : popB q orr
    · -- 無出列：fdAt j
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
      have hjL : j < q.length := by
        unfold mOf at hjm'; simp [hb] at hjm'; omega
      rw [ev_fdAt_val n w S q iv din orr h hL j hjL]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjL]
    · -- 出列：fdAt (j+1)
      simp only [hb, ↓reduceIte]
      have hjL : j + 1 < q.length := by
        unfold mOf at hjm'; simp [hb] at hjm'; omega
      rw [ev_fdAt_val n w S q iv din orr h hL (j+1) hjL]
      congr 1
      have hlt : j < (List.drop 1 q).length := by
        simp; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        List.getElem?_drop, Nat.add_comm]

/-- 次態求值（無致能）：求值結果寬度相符時，`nextRegVal` 即為該值。 -/
theorem nv_eq (C : State) (r : RegDecl) (v : Σ w' : Nat, BitVec w') (hen : r.enable = none)
    (hv : evalExpr C r.nextExpr = some v) (hw : v.1 = r.width) : nextRegVal C r false = some v := by
  unfold nextRegVal
  simp only [hen, Bool.false_eq_true, ite_false, hv, Option.bind_some]
  have : (v.1 == r.width) = true := by simp [hw]
  simp [this, hw]

theorem ev_fv_next (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) (j : Nat) :
    evalExpr S (fvRegG n j).nextExpr = some ⟨1, BitVec.ofBool (decide (j < mOf q orr) || pushS n q iv orr j)⟩ := by
  have eb := ev_bv n w S q iv din orr h hL j
  have ep := ev_push n w S q iv din orr h hL j
  unfold fvRegG
  simp only
  simp [evalExpr, eb, ep, bor1]

theorem fv_nv (n w : Nat) (C : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w C q iv din orr) (hn : 1 ≤ n) (hL : q.length ≤ n) (j : Nat) :
    nextRegVal C (fvRegG n j) false
      = some ⟨1, BitVec.ofBool (decide (j < (fifoNStep n iv din orr q).length))⟩ := by
  apply nv_eq
  · rfl
  · rw [ev_fv_next n w C q iv din orr h hL j, fv_next_eq, fifo_len n hn q iv din orr hL]
  · rfl

theorem data_w (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) (j : Nat) :
    ∃ v : (Σ w' : Nat, BitVec w'), evalExpr S (fdRegG n w j).nextExpr = some v ∧ v.1 = w := by
  have hdin : S "in_d" = some ⟨w, din⟩ := h.2.2.2.2.1
  unfold fdRegG
  simp only
  rw [mux1_val S _ _ _ _ (ev_push n w S q iv din orr h hL j)]
  split
  · exact ⟨⟨w, din⟩, by simp [evalExpr, var, hdin], rfl⟩
  · unfold bdG
    rw [mux1_val S _ _ _ _ (ev_pop n w S q iv din orr h hL)]
    split
    · exact ev_fdAt_w n w S q iv din orr h (j+1)
    · exact ev_fdAt_w n w S q iv din orr h j

theorem data_nv (n w : Nat) (C : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w C q iv din orr) (hn : 1 ≤ n) (hL : q.length ≤ n) (j : Nat) (hjn : j < n)
    (hjq : j < (fifoNStep n iv din orr q).length) :
    nextRegVal C (fdRegG n w j) false = some ⟨w, (fifoNStep n iv din orr q).getD j (0#w)⟩ := by
  apply nv_eq
  · rfl
  · exact data_val n w C q iv din orr h hn hL j hjn hjq
  · rfl

/-- 佔用長度上界：|q'| ≤ n。 -/
theorem len_le (n w : Nat) (hn : 1 ≤ n) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (hL : q.length ≤ n) : (fifoNStep n iv din orr q).length ≤ n := by
  rw [fifo_len n hn q iv din orr hL]
  have hm0 : mOf q orr ≤ q.length := by unfold mOf; split <;> omega
  by_cases ha : accS n q iv orr = true
  · have hm : mOf q orr < n := by
      have h2 := ha
      simp [accS] at h2
      omega
    rw [if_pos ha]; omega
  · rw [if_neg ha]; omega

theorem fifoN_names_nodup (n w : Nat) : ((fifoNRtl n w).regs.map RegDecl.name).Nodup := by
  have e : (fifoNRtl n w).regs.map RegDecl.name
      = (List.range n).map fvName ++ (List.range n).map fdName := by
    simp [fifoNRtl, fvRegG, fdRegG, List.map_append, List.map_map, Function.comp_def]
  rw [e, List.nodup_append]
  refine ⟨List.Pairwise.map fvName (fun a b hab h => hab (fvName_inj h)) List.nodup_range,
    List.Pairwise.map fdName (fun a b hab h => hab (fdName_inj h)) List.nodup_range, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
  exact fvName_ne_fdName i k

theorem mem_regsG (n w : Nat) (r : RegDecl) (hr : r ∈ (fifoNRtl n w).regs) :
    (∃ j, j < n ∧ r = fvRegG n j) ∨ (∃ j, j < n ∧ r = fdRegG n w j) := by
  simp only [fifoNRtl, List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl ⟨j, hj, rfl⟩
  · exact Or.inr ⟨j, hj, rfl⟩

theorem mem_fvG (n w j : Nat) (hj : j < n) : fvRegG n j ∈ (fifoNRtl n w).regs := by
  simp only [fifoNRtl, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl ⟨j, hj, rfl⟩

theorem mem_fdG (n w j : Nat) (hj : j < n) : fdRegG n w j ∈ (fifoNRtl n w).regs := by
  simp only [fifoNRtl, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨j, hj, rfl⟩

theorem fvAt_setSig (n : Nat) (X : State) (t : SigId) (v : Σ w' : Nat, BitVec w')
    (hne : fvName 0 ≠ t) : evalExpr (setSig X t v) (fvAt n 0) = evalExpr X (fvAt n 0) := by
  unfold fvAt
  split
  · simp [evalExpr, var, setSig, hne]
  · rfl

theorem fdAt_setSig (n w : Nat) (X : State) (t : SigId) (v : Σ w' : Nat, BitVec w')
    (hne : fdName 0 ≠ t) : evalExpr (setSig X t v) (fdAt n w 0) = evalExpr X (fdAt n w 0) := by
  unfold fdAt
  split
  · simp [evalExpr, var, setSig, hne]
  · rfl

theorem ev_inready (n w : Nat) (S : State) (q : FifoN w) (iv : Bool) (din : BitVec w) (orr : Bool)
    (h : GF n w S q iv din orr) (hL : q.length ≤ n) :
    evalExpr S (.bin .or (.bin .xor (fvAt n (n-1)) (cst 1#1)) (popG n))
      = some ⟨1, BitVec.ofBool ((!decide (n - 1 < q.length)) || popB q orr)⟩ := by
  have e1 := ev_fvAt n w S q iv din orr h hL (n-1)
  have ep := ev_pop n w S q iv din orr h hL
  simp [evalExpr, e1, ep, cst, bnot1, bor1]
  try rfl

theorem comb_fifoN (n w : Nat) (hn : 1 ≤ n) (q : FifoN w) (hL : q.length ≤ n) (S : State)
    (iv : Bool) (din : BitVec w) (orr : Bool) (h : GF n w S q iv din orr) :
    ∃ C, evalCombList S (fifoNRtl n w).combLogic = some C ∧
      ∀ k, k ≠ "in_ready" → k ≠ "out_valid" → k ≠ "out_d" → C k = S k := by
  have hv1 := ev_inready n w S q iv din orr h hL
  have hv2 := ev_fvAt n w S q iv din orr h hL 0
  obtain ⟨v3, hv3, -⟩ := ev_fdAt_w n w S q iv din orr h 0
  have n0 := fvName_ne_io 0
  have m0 := fdName_ne_io 0
  refine ⟨setSig (setSig (setSig S "in_ready" ⟨1, BitVec.ofBool ((!decide (n - 1 < q.length)) || popB q orr)⟩)
    "out_valid" ⟨1, BitVec.ofBool (decide (0 < q.length))⟩) "out_d" v3, ?_, ?_⟩
  · simp only [fifoNRtl, evalCombList, hv1, Bind.bind, Option.bind]
    simp only [fvAt_setSig n _ _ _ n0.1, hv2, fdAt_setSig n w _ _ _ m0.2.1, fdAt_setSig n w _ _ _ m0.1, hv3, Option.bind]
    done
  · intro k h1 h2 h3
    simp [setSig, h1, h2, h3]

/-- 輸出端的狀態對應（與 `GF` 的前三項相同，不含輸入）。 -/
def GFS (n w : Nat) (S : State) (q' : FifoN w) : Prop :=
  (∀ j < n, S (fvName j) = some ⟨1, BitVec.ofBool (decide (j < q'.length))⟩) ∧
  (∀ j < n, ∃ v : (Σ w' : Nat, BitVec w'), S (fdName j) = some v ∧ v.1 = w) ∧
  (∀ j < q'.length, S (fdName j) = some ⟨w, q'.getD j (0#w)⟩)

/--
通用深度 FIFO 的精化（roadmap2.x C2）：狀態對應 `GF`（且 |q| ≤ n，1 ≤ n）時，
單步 RTL 存在，且結果對應 `fifoNStep n` 的佇列（有效位與資料）。
-/
theorem gfifo_refine (n w : Nat) (hn : 1 ≤ n) (q : FifoN w) (hL : q.length ≤ n) (S : State)
    (iv : Bool) (din : BitVec w) (orr : Bool) (h : GF n w S q iv din orr) :
    ∃ S', stepClock (fifoNRtl n w) S false = some S' ∧ GFS n w S' (fifoNStep n iv din orr q) := by
  obtain ⟨C, hC, hCk⟩ := comb_fifoN n w hn q hL S iv din orr h
  have hGC : GF n w C q iv din orr := by
    obtain ⟨hfv, hfdW, hfdV, hiv, hdin, hor⟩ := h
    have c_fv : ∀ j, C (fvName j) = S (fvName j) := fun j =>
      hCk _ (fvName_ne_io j).1 (fvName_ne_io j).2.1 (fvName_ne_io j).2.2
    have c_fd : ∀ j, C (fdName j) = S (fdName j) := fun j =>
      hCk _ (fdName_ne_io j).1 (fdName_ne_io j).2.1 (fdName_ne_io j).2.2
    have c_iv : C "in_valid" = S "in_valid" := hCk _ (by decide) (by decide) (by decide)
    have c_id : C "in_d" = S "in_d" := hCk _ (by decide) (by decide) (by decide)
    have c_or : C "out_ready" = S "out_ready" := hCk _ (by decide) (by decide) (by decide)
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
    · rw [c_fv]; exact hfv j hj
    · obtain ⟨v, hv, hvw⟩ := hfdW j hj
      exact ⟨v, by rw [c_fd]; exact hv, hvw⟩
    · rw [c_fd]; exact hfdV j hj
    · rw [c_iv]; exact hiv
    · rw [c_id]; exact hdin
    · rw [c_or]; exact hor
  have hex : ∀ r ∈ (fifoNRtl n w).regs, (nextRegVal C r false).isSome = true := by
    intro r hr
    rcases mem_regsG n w r hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [fv_nv n w C q iv din orr hGC hn hL j]; rfl
    · obtain ⟨v, hv, hvw⟩ := data_w n w C q iv din orr hGC hL j
      rw [nv_eq C _ v rfl hv hvw]; rfl
  obtain ⟨F, hF, hFr⟩ := step_regs_get (fifoNRtl n w) S C hC (fifoN_names_nodup n w) hex
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro j hj
    have := hFr (fvRegG n j) (mem_fvG n w j hj)
    have e : (fvRegG n j).name = fvName j := rfl
    rw [e, fv_nv n w C q iv din orr hGC hn hL j] at this
    exact this
  · intro j hj
    obtain ⟨v, hv, hvw⟩ := data_w n w C q iv din orr hGC hL j
    have := hFr (fdRegG n w j) (mem_fdG n w j hj)
    have e : (fdRegG n w j).name = fdName j := rfl
    rw [e, nv_eq C _ v rfl hv hvw] at this
    exact ⟨v, this, hvw⟩
  · intro j hj
    have hjn : j < n := by
      have := len_le n w hn q iv din orr hL
      omega
    have := hFr (fdRegG n w j) (mem_fdG n w j hjn)
    have e : (fdRegG n w j).name = fdName j := rfl
    rw [e, data_nv n w C q iv din orr hGC hn hL j hjn hj] at this
    exact this

/-- 具體實例：深度 3 與深度 6（8 位元資料）。 -/
example : checkModule (fifoNRtl 3 8) = none := by decide
example : checkModule (fifoNRtl 6 8) = none := by decide
example : emitVeryl (fifoNRtl 3 8) |>.isSome := by rfl
example : emitVeryl (fifoNRtl 6 8) |>.isSome := by rfl

end LeanEDA.HLS
