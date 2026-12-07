/-
LeanEDA / HLS — Combinator DSL（roadmap v0.3）

在 `CombExpr` 之上的型別安全建構器。DSL 只產生 IR（TCB 原則 B，spec §3）：
macro / combinator 的 bug 只會導致編譯失敗或產出不符合預期的 IR，
不會悄悄破壞已證明的語義。
-/

import LeanEDA.HLS.WF

namespace LeanEDA.HLS

/-! ## 運算式建構器 -/

/-- 常數（位寬由 `BitVec` 值推導）。 -/
def cst {w : Nat} (v : BitVec w) : CombExpr := .const w v

/-- 具名訊號參考。 -/
def var (id : SigId) : CombExpr := .sig id

/-- 條件選擇（cond 須為 1 bit 運算式，如 `eqE` / `ultE` 的結果）。 -/
def muxE (cond tBranch fBranch : CombExpr) : CombExpr := .mux cond tBranch fBranch

def addE (l r : CombExpr) : CombExpr := .bin .add l r
def subE (l r : CombExpr) : CombExpr := .bin .sub l r
def andE (l r : CombExpr) : CombExpr := .bin .and l r
def orE  (l r : CombExpr) : CombExpr := .bin .or l r
def xorE (l r : CombExpr) : CombExpr := .bin .xor l r

/-- 相等比較（結果 1 bit，可作為 `muxE` 條件）。 -/
def eqE (l r : CombExpr) : CombExpr := .bin .eq l r

/-- 無號小於比較（結果 1 bit）。 -/
def ultE (l r : CombExpr) : CombExpr := .bin .ult l r

/-- 零擴充至 `nw` bit。 -/
def zextE (e : CombExpr) (nw : Nat) : CombExpr := .zext e nw

/-- 截斷至 `nw` bit（數學語義：mod 2^nw）。 -/
def truncE (e : CombExpr) (nw : Nat) : CombExpr := .trunc e nw

/-! ## 位寬語義（spec §3.3 / roadmap v0.3 文件化） -/

/-- `truncE` 的數學語義：截斷 == mod 2^nw。 -/
theorem trunc_sem {w : Nat} (v : BitVec w) (nw : Nat) :
    BitVec.truncate nw v = BitVec.ofNat nw (v.toNat % 2 ^ nw) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate]

/-- `zextE` 的數學語義：零擴充不改變數值。 -/
theorem zext_sem {w : Nat} (v : BitVec w) (nw : Nat) (_h : w ≤ nw) :
    BitVec.zeroExtend nw v = BitVec.ofNat nw v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend]

end LeanEDA.HLS
