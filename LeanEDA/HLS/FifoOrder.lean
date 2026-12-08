/-
LeanEDA / HLS — 參數化 FIFO 的順序與一致性（roadmap §2.8 Q2，承接 §3.1）

- `fifoN_order`：任意輸入／輸出控制序列下，輸出序列是「被接受的輸入序列」的前綴，
  且佇列內容是其後綴（FIFO 順序保持）。
- `fifoN_empty_no_pop`：空佇列不輸出。
- `fifo2_abs_step`：`fifo2Step` 與 `fifoNStep 2` 在抽象（List）下一致。
-/

import LeanEDA.HLS.Handshake
import LeanEDA.HLS.MicroArch

namespace LeanEDA.HLS

/-- 本拍輸出的元素（至多一個：佇列頭，且非空與 outReady）。 -/
def fifoNOut {w : Nat} (outReady : Bool) (q : FifoN w) : List (BitVec w) :=
  if (!q.isEmpty) && outReady then q.take 1 else []

/-- 本拍被接受的輸入（與 `fifoNStep` 的條件一致：出列後仍有空間）。 -/
def fifoNAccepted {w : Nat} (cap : Nat) (inValid : Bool) (din : BitVec w) (outReady : Bool)
    (q : FifoN w) : List (BitVec w) :=
  if inValid && ((q.drop (fifoNOut outReady q).length).length < cap) then [din] else []

theorem fifoNOut_eq_take {w : Nat} (outReady : Bool) (q : FifoN w) :
    fifoNOut outReady q = q.take (fifoNOut outReady q).length := by
  by_cases hf : (!q.isEmpty) && outReady
  · have hr : outReady = true := by cases outReady <;> simp_all
    have hq : q ≠ [] := by
      intro h; subst h; simp at hf
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hq
    simp [fifoNOut, hr]
  · simp [fifoNOut, hf]

/-- `fifoNStep` 的分解：先出列（drop 輸出長度），再條件入列。 -/
theorem fifoNStep_decomp {w : Nat} (cap : Nat) (inValid : Bool) (din : BitVec w) (outReady : Bool)
    (q : FifoN w) :
    fifoNStep cap inValid din outReady q
      = q.drop (fifoNOut outReady q).length ++ fifoNAccepted cap inValid din outReady q := by
  by_cases hf : (!q.isEmpty) && outReady
  · have hr : outReady = true := by cases outReady <;> simp_all
    have hq : q ≠ [] := by
      intro h; subst h; simp at hf
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hq
    simp [fifoNStep, fifoNOut, fifoNAccepted, hr]
    by_cases hi : inValid = true <;> by_cases hc : r.length < cap <;> simp [hi, hc]
  · simp only [fifoNStep, fifoNOut, fifoNAccepted, hf, if_false, List.drop_zero, List.length_nil,
      Bool.false_eq_true, ite_false]
    split <;> simp

/-- 空佇列不輸出。 -/
theorem fifoN_empty_no_pop {w : Nat} (outReady : Bool) :
    fifoNOut outReady ([] : FifoN w) = [] := by
  simp [fifoNOut]

/-- 單步不變式：`a = o ++ q` 保持（a：被接受的輸入序列；o：已輸出；q：佇列）。 -/
theorem fifoN_inv_step {w : Nat} (cap : Nat) (inValid : Bool) (din : BitVec w) (outReady : Bool)
    (a o : List (BitVec w)) (q : FifoN w) (h : a = o ++ q) :
    a ++ fifoNAccepted cap inValid din outReady q
      = (o ++ fifoNOut outReady q) ++ fifoNStep cap inValid din outReady q := by
  have key : ∀ (k : Nat) (X : List (BitVec w)), o ++ q ++ X = (o ++ q.take k) ++ (q.drop k ++ X) := by
    intro k X
    simp only [List.append_assoc]
    rw [← List.append_assoc (q.take k), List.take_append_drop]
  rw [h, fifoNStep_decomp]
  rw [key (fifoNOut outReady q).length (fifoNAccepted cap inValid din outReady q)]
  rw [← fifoNOut_eq_take]

/-- 一串控制輸入（inValid, din, outReady）逐拍作用於佇列。 -/
def fifoNSteps {w : Nat} (cap : Nat) : List (Bool × BitVec w × Bool) → FifoN w → FifoN w
  | [], q => q
  | (iv, d, orr) :: rest, q => fifoNSteps cap rest (fifoNStep cap iv d orr q)

/-- 逐拍被接受的輸入（依序串接）。 -/
def fifoNAcc {w : Nat} (cap : Nat) : List (Bool × BitVec w × Bool) → FifoN w → List (BitVec w)
  | [], _ => []
  | (iv, d, orr) :: rest, q =>
    fifoNAccepted cap iv d orr q ++ fifoNAcc cap rest (fifoNStep cap iv d orr q)

/-- 逐拍輸出（依序串接）。 -/
def fifoNOutSeq {w : Nat} (cap : Nat) : List (Bool × BitVec w × Bool) → FifoN w → List (BitVec w)
  | [], _ => []
  | (iv, d, orr) :: rest, q =>
    fifoNOut orr q ++ fifoNOutSeq cap rest (fifoNStep cap iv d orr q)

/-- 組合不變式：被接受序列 == 已輸出 ++ 佇列內容（對任意控制序列成立）。 -/
theorem fifoN_inv_run {w : Nat} (cap : Nat) (steps : List (Bool × BitVec w × Bool)) :
    ∀ (q : FifoN w) (a o : List (BitVec w)), a = o ++ q →
      a ++ fifoNAcc cap steps q = (o ++ fifoNOutSeq cap steps q) ++ fifoNSteps cap steps q := by
  induction steps with
  | nil => intro q a o h; simp [fifoNAcc, fifoNOutSeq, fifoNSteps, h]
  | cons st rest ih =>
    obtain ⟨iv, d, orr⟩ := st
    intro q a o h
    have hstep := fifoN_inv_step cap iv d orr a o q h
    have := ih (fifoNStep cap iv d orr q) (a ++ fifoNAccepted cap iv d orr q)
      (o ++ fifoNOut orr q) (by rw [hstep])
    simp only [fifoNAcc, fifoNOutSeq, fifoNSteps]
    rw [← List.append_assoc, this]
    simp [List.append_assoc]

/--
FIFO 順序保持（roadmap §3.1）：任意控制序列下，輸出序列是被接受的輸入序列的前綴，
佇列內容是其後綴。
-/
theorem fifoN_order {w : Nat} (cap : Nat) (steps : List (Bool × BitVec w × Bool)) :
    ∃ k, fifoNOutSeq cap steps [] = (fifoNAcc cap steps []).take k ∧
      fifoNSteps cap steps [] = (fifoNAcc cap steps []).drop k := by
  have h := fifoN_inv_run cap steps [] [] [] rfl
  simp only [List.nil_append] at h
  refine ⟨(fifoNOutSeq cap steps []).length, ?_, ?_⟩
  · rw [h]; simp
  · rw [h]; simp

/-- 空佇列在任意控制序列前的首拍不輸出（與 fifoNOut 的定義一致）。 -/
theorem fifoN_no_pop_when_empty {w : Nat} (cap : Nat) (iv : Bool) (d : BitVec w) (orr : Bool) :
    fifoNOutSeq cap [(iv, d, orr)] ([] : FifoN w) = [] := by
  simp [fifoNOutSeq, fifoNOut]

/-! ## fifo2 與 fifoN 2 的一致性 -/

/-- Fifo2 的抽象（佇列內容）。 -/
def fifo2Abs {w : Nat} (s : Fifo2 w) : FifoN w :=
  if s.r0v then (if s.r1v then [s.r0d, s.r1d] else [s.r0d]) else []

/-- 單步一致性（前提：不變式 r1v → r0v，即第二槽非空時第一槽必非空）。 -/
theorem fifo2_abs_step {w : Nat} (s : Fifo2 w) (hinv : s.r1v = true → s.r0v = true)
    (iv : Bool) (d : BitVec w) (orr : Bool) :
    fifo2Abs (fifo2Step iv d orr s) = fifoNStep 2 iv d orr (fifo2Abs s) := by
  obtain ⟨r0v, r0d, r1v, r1d⟩ := s
  simp only at hinv
  cases r0v <;> cases r1v <;> cases iv <;> cases orr <;>
    simp_all [fifo2Abs, fifo2Step, fifoNStep]

/-- 不變式保持：r1v → r0v 在單步後仍成立。 -/
theorem fifo2_inv_step {w : Nat} (s : Fifo2 w) (hinv : s.r1v = true → s.r0v = true)
    (iv : Bool) (d : BitVec w) (orr : Bool) :
    (fifo2Step iv d orr s).r1v = true → (fifo2Step iv d orr s).r0v = true := by
  obtain ⟨r0v, r0d, r1v, r1d⟩ := s
  simp only at hinv
  cases r0v <;> cases r1v <;> cases iv <;> cases orr <;>
    simp_all [fifo2Step]

end LeanEDA.HLS
