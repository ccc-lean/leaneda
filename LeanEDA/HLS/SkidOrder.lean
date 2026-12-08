/-
LeanEDA / HLS — skid buffer 的順序與握手一致性（roadmap §2.8 Q3，承接 §3.2）
-/

import LeanEDA.HLS.Handshake
import LeanEDA.HLS.FifoOrder

namespace LeanEDA.HLS

/-- Skid 的抽象佇列（主槽在前，側槽在後）。 -/
def skidAbs {w : Nat} (s : Skid w) : FifoN w :=
  (if s.main.v then [s.main.d] else []) ++ (if s.skid.v then [s.skid.d] else [])

/-- 握手上的接受條件：valid 且 in_ready（in_ready = !skid.v，見 skidInReady）。 -/
def skidAccept {w : Nat} (s : Skid w) (inValid : Bool) : Bool := inValid && skidInReady s

/-- 出列後的佇列：去掉本拍輸出（至多一個，即抽象的頭）。 -/
def skidPop {w : Nat} (outReady : Bool) (q : FifoN w) : FifoN w := q.drop (fifoNOut outReady q).length

/-- 單步順序定理：skid 的抽象佇列 == 出列後 ++ 被接受的輸入（接受 = valid ∧ in_ready）。 -/
theorem skid_order_step {w : Nat} (s : Skid w) (hinv : s.skid.v = true → s.main.v = true)
    (inValid : Bool) (din : BitVec w) (outReady : Bool) :
    skidAbs (skidStep inValid din outReady s)
      = skidPop outReady (skidAbs s) ++ (if skidAccept s inValid then [din] else []) := by
  obtain ⟨⟨mv, md⟩, ⟨sv, sd⟩⟩ := s
  simp only at hinv
  cases mv <;> cases sv <;> cases inValid <;> cases outReady <;>
    simp_all [skidAbs, skidStep, skidPop, fifoNOut, skidAccept, skidInReady]

/-- 不變式保持：skid 有效則主槽有效。 -/
theorem skid_inv_step {w : Nat} (s : Skid w) (hinv : s.skid.v = true → s.main.v = true)
    (inValid : Bool) (din : BitVec w) (outReady : Bool) :
    (skidStep inValid din outReady s).skid.v = true → (skidStep inValid din outReady s).main.v = true := by
  obtain ⟨⟨mv, md⟩, ⟨sv, sd⟩⟩ := s
  simp only at hinv
  cases mv <;> cases sv <;> cases inValid <;> cases outReady <;>
    simp_all [skidStep]

/-- 無組合路徑：in_ready 只依賴 skid 暫存器的 valid 位（不依賴 out_ready 或 in_valid）。 -/
theorem skid_inReady_no_comb_path {w : Nat} (s s' : Skid w) (h : s.skid.v = s'.skid.v) :
    skidInReady s = skidInReady s' := by
  simp [skidInReady, h]

end LeanEDA.HLS
