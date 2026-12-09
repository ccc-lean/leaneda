/-
LeanEDA / HLS — 跨時鐘域（CDC）的靜態規則與兩級同步器（roadmap2.x v2.5.0，範圍縮減版）

時鐘域以訊號對應表 `dm : List (SigId × String)` 標示（未列出者為域 ""）。

靜態規則 `cdcOk`：
- 組合路徑不得跨域：每個組合賦值的運算式所讀取的訊號，必須與目標同域；
- 暫存器的跨域讀取只允許「單位元直接複製」（`isSyncStage`），即同步器的第一級；其餘跨域的暫存器次態一律拒絕。

定理：
- `cdcOk_comb_same_domain`：規則成立時，所有組合路徑同域。
- `cdcOk_reg_cross_is_sync`：規則成立時，任何跨域的暫存器讀取都是單位元直接複製。
- `sync2_delay`：兩級同步器的輸出，經過兩個時脈邊緣後，等於輸入在第一個邊緣前的值（延遲兩拍）。

範圍：靜態規則與同步器的延遲性質。多時鐘域的交錯（interleaving）語義、非同步 FIFO 的形式證明列為 v2.5.x。
-/

import LeanEDA.HLS.Semantic
import LeanEDA.HLS.WF
import LeanEDA.HLS.Basic
import LeanEDA.HLS.DSL

namespace LeanEDA.HLS

/-- 訊號的時鐘域（未列出者為 ""）。 -/
def domOf (dm : List (SigId × String)) (x : SigId) : String := (dm.lookup x).getD ""

/-- 同步器第一級：單位元、次態為單一訊號的直接複製。 -/
def isSyncStage (r : RegDecl) : Bool :=
  r.width == 1 && (match r.nextExpr with | .sig _ => true | _ => false)

/-- 組合路徑不跨域：每個組合賦值讀取的訊號與目標同域。 -/
def combCrossOk (m : RtlModule) (dm : List (SigId × String)) : Bool :=
  m.combLogic.all (fun a => (sigsRead a.expr).all (fun x => domOf dm x == domOf dm a.target))

/-- 暫存器跨域讀取只允許同步器第一級（單位元直接複製）。 -/
def regCrossOk (m : RtlModule) (dm : List (SigId × String)) : Bool :=
  m.regs.all (fun r => (sigsRead r.nextExpr).all (fun x =>
    domOf dm x == domOf dm r.name || isSyncStage r))

/-- CDC 靜態規則。 -/
def cdcOk (m : RtlModule) (dm : List (SigId × String)) : Bool :=
  combCrossOk m dm && regCrossOk m dm

theorem cdcOk_comb_same_domain (m : RtlModule) (dm : List (SigId × String)) (h : cdcOk m dm = true) :
    ∀ a ∈ m.combLogic, ∀ x ∈ sigsRead a.expr, domOf dm x = domOf dm a.target := by
  intro a ha x hx
  unfold cdcOk combCrossOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1 a ha x hx

theorem cdcOk_reg_cross_is_sync (m : RtlModule) (dm : List (SigId × String)) (h : cdcOk m dm = true) :
    ∀ r ∈ m.regs, ∀ x ∈ sigsRead r.nextExpr, domOf dm x ≠ domOf dm r.name → isSyncStage r = true := by
  intro r hr x hx hne
  unfold cdcOk regCrossOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 r hr x hx with h1 | h1
  · exact absurd h1 hne
  · exact h1

/-! ## 兩級同步器 -/

/-- 兩級同步器（單位元）：輸入 din → 暫存器 s1 → 暫存器 s2 → 輸出 dout。 -/
def sync2 : RtlModule where
  name := "sync2"
  syncReset := true
  ports := [
    { name := "din", width := 1, dir := .input },
    { name := "dout", width := 1, dir := .output } ]
  combLogic := [ { target := "dout", expr := var "s2" } ]
  regs := [
    { name := "s1", width := 1, resetVal := 0#1, nextExpr := var "din" },
    { name := "s2", width := 1, resetVal := 0#1, nextExpr := var "s1" } ]

/-- 同步器的 CDC 規則：din 位於域 A、同步器暫存器位於域 B，跨域只經由第一級。 -/
example : cdcOk sync2 [("din", "A"), ("dout", "B"), ("s1", "B"), ("s2", "B")] = true := by decide

/-- 反例：組合直通跨域（din 在 A，組合輸出在 B）被拒絕。 -/
def badCombCross : RtlModule where
  name := "bad_comb_cross"
  syncReset := true
  ports := [ { name := "din", width := 1, dir := .input },
             { name := "dout", width := 1, dir := .output } ]
  combLogic := [ { target := "dout", expr := var "din" } ]
  regs := []

example : cdcOk badCombCross [("din", "A"), ("dout", "B")] = false := by decide

/-- 同步器的延遲：兩個時脈邊緣後，s2 等於第一個邊緣前的 din。 -/
theorem sync2_delay (S S1 S2 : State) (v b c : BitVec 1)
    (hin : S "din" = some ⟨1, v⟩) (hs2 : S "s2" = some ⟨1, c⟩) (hs1 : S "s1" = some ⟨1, b⟩)
    (h1 : stepClock sync2 S false = some S1) (h2 : stepClock sync2 S1 false = some S2) :
    S2 "s2" = some ⟨1, v⟩ := by
  unfold stepClock at h1 h2
  simp [sync2, evalCombList, evalExpr, var, nextRegVal, updateRegs, setSig, hin, hs2, hs1] at h1
  subst h1
  simp [sync2, evalCombList, evalExpr, var, nextRegVal, updateRegs, setSig, hin] at h2
  first
    | (rw [← h2]; simp [setSig])
    | (rw [← Option.some.inj h2]; simp [setSig])

end LeanEDA.HLS
