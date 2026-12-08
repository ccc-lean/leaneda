/-
LeanEDA / HLS — 握手元件庫（roadmap v1.3 §3）

- `FifoN`：深度 n 參數化 FIFO（List 佇列語義）+ 容量 / 背壓 / 穩定定理
- `Skid`：skid buffer（in_ready 不依賴 out_ready——無組合路徑穿越）
- `combStage`：任意組合函數段包裝器
- FSM 語法出口檢查（`fsmHasExit`，非活性證明）
-/

import LeanEDA.HLS.MicroArch
import LeanEDA.HLS.Fsm

namespace LeanEDA.HLS

/-! ## 深度 n 參數化 FIFO -/

/-- FIFO 佇列語義：List，頭在前。 -/
abbrev FifoN (w : Nat) := List (BitVec w)

/-- 單步：頭部 fire（非空且 outReady）時出列；尾部有空間時入列。 -/
def fifoNStep {w : Nat} (cap : Nat) (inValid : Bool) (din : BitVec w) (outReady : Bool)
    (q : FifoN w) : FifoN w :=
  if (!q.isEmpty) && outReady then
    if inValid && q.tail.length < cap then q.tail ++ [din] else q.tail
  else
    if inValid && q.length < cap then q ++ [din] else q

/-- 輸出 valid = 佇列非空。 -/
def fifoNOutValid {w : Nat} (q : FifoN w) : Bool := !q.isEmpty

/-- 輸入 ready：尾端有空間，或本週期頭部輸出騰出空間。 -/
def fifoNInReady {w : Nat} (cap : Nat) (q : FifoN w) (outReady : Bool) : Bool :=
  q.length < cap || ((!q.isEmpty) && outReady)

/-- 容量不變式：佇列長度永不超過 cap。 -/
theorem fifoN_capacity {w : Nat} (cap : Nat) (inValid : Bool) (din : BitVec w)
    (outReady : Bool) (q : FifoN w) (h : q.length ≤ cap) :
    (fifoNStep cap inValid din outReady q).length ≤ cap := by
  unfold fifoNStep
  cases q with
  | nil => split <;> split <;> simp_all <;> omega
  | cons d rest => split <;> split <;> simp_all <;> omega

/-- 穩定性：停頓（非空且 !outReady）時 out_valid 不變。 -/
theorem fifoN_stable {w : Nat} (cap : Nat) (din : BitVec w) (q : FifoN w)
    (h : q.isEmpty = false) :
    fifoNOutValid (fifoNStep cap false din false q) = true := by
  simp [fifoNStep, fifoNOutValid, h]

/-- 滿時背壓：長度達 cap 且不 fire 時 in_ready 為假。 -/
theorem fifoN_backpressure {w : Nat} (cap : Nat) (q : FifoN w) (outReady : Bool)
    (h1 : q.length = cap) (h2 : (!q.isEmpty && outReady) = false) :
    fifoNInReady cap q outReady = false := by
  simp [fifoNInReady, h1, h2]

/-! ## Skid buffer（無組合路徑穿越） -/

/-- Skid buffer 狀態：主暫存器 + 側暫存器。 -/
structure Skid (w : Nat) where
  main : RegStage w
  skid : RegStage w

/-- 輸入 ready：僅取決於 skid 暫存器——**不依賴 out_ready**（無組合路徑穿越）。 -/
def skidInReady {w : Nat} (s : Skid w) : Bool := !s.skid.v

/-- 單步。 -/
def skidStep {w : Nat} (inValid' : Bool) (din : BitVec w) (outReady : Bool)
    (s : Skid w) : Skid w :=
  -- 接受條件為 valid ∧ in_ready（in_ready = !skid.v）；in_ready 為假時不得轉移（v1.4.5 修正）。
  let inValid := inValid' && !s.skid.v
  let fire := s.main.v && outReady
  let main' :=
    if fire then
      (if s.skid.v then s.skid else RegStage.mk inValid din)
    else if !s.main.v then RegStage.mk inValid din
    else s.main
  let skid' :=
    if fire then
      (if s.skid.v then RegStage.mk inValid din else RegStage.mk false 0#w)
    else if s.main.v && inValid && !s.skid.v then RegStage.mk true din
    else s.skid
  { main := main', skid := skid' }

/-- 輸出 valid = 主暫存器 valid。 -/
def skidOutValid {w : Nat} (s : Skid w) : Bool := s.main.v

/-- 穩定性：停頓時 out_valid 不變。 -/
theorem skid_stable {w : Nat} (s : Skid w) (din : BitVec w) (h : s.main.v = true) :
    skidOutValid (skidStep false din false s) = true := by
  simp [skidStep, skidOutValid, h]

/-! ## 任意組合函數段 -/

/-- 組合函數段：valid 直通、資料經 f（零延遲，無暫存器）。 -/
def combStage {w : Nat} (f : BitVec w → BitVec w) (inValid : Bool) (din : BitVec w) :
    Bool × BitVec w :=
  (inValid, f din)

/-- 精化：組合段輸出 == f 輸入（定義即引理）。 -/
theorem combStage_refine {w : Nat} (f : BitVec w → BitVec w) (inValid : Bool) (din : BitVec w) :
    combStage f inValid din = (inValid, f din) := rfl

/-! ## FSM 出口檢查（語法層，非活性證明） -/

/--
語法出口檢查：每個狀態至少有一條指向「其他狀態」的轉移。

注意：這**不是**無死結（活性）證明。它未考慮 guard 恆假的情況，
也未檢查可達性；活性與可達性分別屬於 v1.3.0 的可達圖檢查。
-/
def fsmHasExit (f : FsmDecl) : Bool :=
  (List.range f.numStates).all (fun s =>
    (f.trans s).any (fun p => p.2 != s))

/-- toggle FSM 通過語法出口檢查。 -/
example : fsmHasExit toggleFsm = true := by decide

end LeanEDA.HLS
