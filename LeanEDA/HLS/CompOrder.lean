/-
LeanEDA / HLS — 組成資料路徑的順序保持（roadmap §2.8 Q8）

資料路徑：深度 4 FIFO（`fifoNStep 4`）→ skid buffer（`skidStep`），以握手相連：
- FIFO 的 out_valid = 佇列非空，out_d = 佇列頭，out_ready = skid 的 in_ready（= ¬sv）；
- skid 的 in_valid = 佇列非空，in_d = 佇列頭（閘控由 skid 自身的 in_ready 完成）。
因此 FIFO 出列 ⟺ skid 接受（傳輸拍），兩者以同一條件發生。

定理 `comp_order`：任意控制序列下，路徑的輸出序列是被接受輸入序列的前綴，
且路徑內容（skid 與 FIFO）是其後綴。
注意：此為**抽象層**（List）的組合定理；RTL 層的組合（兩個實例的層級展開）未在此證明（見 roadmap §2.8 Q8 的跳過說明）。
-/

import LeanEDA.HLS.FifoOrder
import LeanEDA.HLS.SkidOrder

namespace LeanEDA.HLS

/-- 組成路徑的單步：(佇列, skid) ↦ (佇列', skid')，依握手相連。 -/
def cStep {w : Nat} (st : FifoN w × Skid w) (iv : Bool) (din : BitVec w) (orr : Bool) :
    FifoN w × Skid w :=
  (fifoNStep 4 iv din (skidInReady st.2) st.1,
   skidStep (!st.1.isEmpty) (st.1.headD din) orr st.2)

/-- 路徑的輸出（skid 本拍輸出：主槽有效且 out_ready）。 -/
def cOut {w : Nat} (st : FifoN w × Skid w) (orr : Bool) : List (BitVec w) :=
  fifoNOut orr (skidAbs st.2)

/-- 路徑被接受的輸入（FIFO 的接受條件，out_ready = skid 的 in_ready）。 -/
def cAcc {w : Nat} (st : FifoN w × Skid w) (iv : Bool) (din : BitVec w) : List (BitVec w) :=
  fifoNAccepted 4 iv din (skidInReady st.2) st.1

/-- 連續執行。 -/
def cRunState {w : Nat} : List (Bool × BitVec w × Bool) → FifoN w × Skid w → FifoN w × Skid w
  | [], st => st
  | (iv, d, orr) :: rest, st => cRunState rest (cStep st iv d orr)

/-- 連續執行：被接受輸入的串接。 -/
def cAccSeq {w : Nat} : List (Bool × BitVec w × Bool) → FifoN w × Skid w → List (BitVec w)
  | [], _ => []
  | (iv, d, orr) :: rest, st => cAcc st iv d ++ cAccSeq rest (cStep st iv d orr)

/-- 連續執行：輸出的串接。 -/
def cOutSeq {w : Nat} : List (Bool × BitVec w × Bool) → FifoN w × Skid w → List (BitVec w)
  | [], _ => []
  | (iv, d, orr) :: rest, st => cOut st orr ++ cOutSeq rest (cStep st iv d orr)

/-- 不變式：skid 有效則主槽有效（skid 的良構性）。 -/
def skInv {w : Nat} (s : Skid w) : Prop := s.skid.v = true → s.main.v = true

/-- 純列表代數：組成不變式的單步核心。 -/
theorem comp_alg {α : Type} (a o outS P T D A S' Q' S Q : List α)
    (h : a = o ++ (S ++ Q)) (hS : S = outS ++ P) (hQ : Q = T ++ D)
    (hS' : S' = P ++ T) (hQ' : Q' = D ++ A) :
    a ++ A = (o ++ outS) ++ (S' ++ Q') := by
  subst hS hQ hS' hQ' h
  simp [List.append_assoc]

/-- skid 的抽象佇列 = 本拍輸出 ++ 出列後剩餘。 -/
theorem skid_decomp {w : Nat} (orr : Bool) (s : Skid w) :
    skidAbs s = fifoNOut orr (skidAbs s) ++ skidPop orr (skidAbs s) := by
  have h := List.take_append_drop (fifoNOut orr (skidAbs s)).length (skidAbs s)
  rw [← fifoNOut_eq_take] at h
  exact h.symm

/-- 接受條件與佇列前綴一致：skid 接受的項目即佇列的出列前綴。 -/
theorem accept_eq_take {w : Nat} (s : Skid w) (q : FifoN w) (din : BitVec w) :
    (if skidAccept s (!q.isEmpty) then [q.headD din] else [])
      = q.take (fifoNOut (skidInReady s) q).length := by
  cases q with
  | nil => simp [skidAccept, fifoNOut]
  | cons x xs =>
    by_cases hr : skidInReady s = true
    · simp [skidAccept, fifoNOut, hr]
    · have hr' : skidInReady s = false := by simpa using hr
      simp [skidAccept, fifoNOut, hr']

/-- 單步的組成不變式：a = o ++ (skid 內容 ++ 佇列內容)。 -/
theorem comp_inv_step {w : Nat} (st : FifoN w × Skid w) (hinv : skInv st.2)
    (a o : List (BitVec w)) (h : a = o ++ (skidAbs st.2 ++ st.1))
    (iv : Bool) (din : BitVec w) (orr : Bool) :
    a ++ cAcc st iv din = (o ++ cOut st orr) ++ (skidAbs (cStep st iv din orr).2 ++ (cStep st iv din orr).1) := by
  obtain ⟨q, s⟩ := st
  have hS := skid_decomp orr s
  have hQ := (List.take_append_drop (fifoNOut (skidInReady s) q).length q).symm
  have hQ' := fifoNStep_decomp 4 iv din (skidInReady s) q
  have hS' := skid_order_step s hinv (!q.isEmpty) (q.headD din) orr
  rw [accept_eq_take] at hS'
  dsimp only at h ⊢
  exact comp_alg a o _ _ _ _ _ _ _ _ _ h hS hQ hS' hQ'

/-- 空的 skid。 -/
def skEmpty (w : Nat) : Skid w := { main := ⟨false, 0#w⟩, skid := ⟨false, 0#w⟩ }

/-- 連續執行的組成不變式（對任意控制序列）。 -/
theorem comp_inv_run {w : Nat} (steps : List (Bool × BitVec w × Bool)) :
    ∀ (st : FifoN w × Skid w) (a o : List (BitVec w)), skInv st.2 →
      a = o ++ (skidAbs st.2 ++ st.1) →
      a ++ cAccSeq steps st = (o ++ cOutSeq steps st) ++ (skidAbs (cRunState steps st).2 ++ (cRunState steps st).1) := by
  induction steps with
  | nil =>
    intro st a o _ h
    simp only [cAccSeq, cOutSeq, cRunState, List.append_nil]
    exact h
  | cons x rest ih =>
    intro st a o hinv h
    obtain ⟨iv, d, orr⟩ := x
    have hstep := comp_inv_step st hinv a o h iv d orr
    have hinv' : skInv (cStep st iv d orr).2 := by
      obtain ⟨q, s⟩ := st
      exact skid_inv_step s hinv (!q.isEmpty) (q.headD d) orr
    have := ih (cStep st iv d orr) (a ++ cAcc st iv d) (o ++ cOut st orr) hinv' (by
      rw [hstep, List.append_assoc])
    simp only [cAccSeq, cOutSeq, cRunState]
    rw [← List.append_assoc a (cAcc st iv d) (cAccSeq rest (cStep st iv d orr))]
    rw [this]
    simp only [List.append_assoc]

/--
組成路徑的順序保持（roadmap §2.8 Q8）：從空狀態出發，任意控制序列下，
路徑輸出是被接受輸入序列的前綴，且路徑內容（skid 與 FIFO）是其後綴。
-/
theorem comp_order {w : Nat} (steps : List (Bool × BitVec w × Bool)) :
    ∃ k, cOutSeq steps (([] : FifoN w), skEmpty w) = (cAccSeq steps (([] : FifoN w), skEmpty w)).take k ∧
      (skidAbs (cRunState steps (([] : FifoN w), skEmpty w)).2 ++ (cRunState steps (([] : FifoN w), skEmpty w)).1)
        = (cAccSeq steps (([] : FifoN w), skEmpty w)).drop k := by
  have h := comp_inv_run steps (([] : FifoN w), skEmpty w) [] [] (by simp [skInv, skEmpty])
    (by simp [skEmpty, skidAbs])
  simp only [List.nil_append] at h
  refine ⟨(cOutSeq steps (([] : FifoN w), skEmpty w)).length, ?_, ?_⟩
  · rw [h]; simp
  · rw [h]; simp

end LeanEDA.HLS
