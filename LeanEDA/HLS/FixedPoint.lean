/-
LeanEDA / HLS — 無號定點數（roadmap2.x v2.6.0，範圍縮減版）

表示：寬度 w 的 `BitVec w`，小數部分 f 位元；數值 = toNat / 2^f（Q 格式）。

運算（皆為 `CombExpr` 的衍生，無新建構子）：
- `fixAddE w a b`：同格式加法（模 2^w 捲繞）。語義：`(a + b) mod 2^w`（以 toNat 表示）。
- `fixMulE wa wb f wo a b`：乘法。精確乘積（寬 wa+wb，不溢位）→ 右移 f 位（截去小數 f 位，即向下取整）→ 截斷為 wo 位。
  語義：`((a · b) / 2^f) mod 2^wo`（以 toNat 表示）。

定理（無 `sorry`）：`fixAdd_eval`、`fixMul_eval`（與 Nat 語義的逐位元等價）。
範圍：無號、捲繞溢位、向下取整；有號、飽和、四捨五入與浮點列為 v2.6.x。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Semantic
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-- 同格式定點加法（捲繞）。 -/
def fixAddE (w : Nat) (a b : CombExpr) : CombExpr := .bin .add a b

/-- 定點乘法：精確乘積截去 f 個小數位後截斷為 wo 位。 -/
def fixMulE (wa wb f wo : Nat) (a b : CombExpr) : CombExpr :=
  .trunc (.bin .lshr (.bin .mul (.zext a (wa + wb)) (.zext b (wa + wb)))
    (cst (BitVec.ofNat (wa + wb) f))) wo

/-- 加法的求值：兩運算元寬度皆為 w 時，結果為 (a + b) mod 2^w。 -/
theorem fixAdd_eval (st : State) (w : Nat) (a b : CombExpr) (x y : BitVec w)
    (ha : evalExpr st a = some ⟨w, x⟩) (hb : evalExpr st b = some ⟨w, y⟩) :
    evalExpr st (fixAddE w a b) = some ⟨w, x + y⟩ := by
  simp [fixAddE, evalExpr, ha, hb]

/-- 乘法的求值（Nat 語義）：結果 = ((x.toNat · y.toNat) / 2^f) mod 2^wo。 -/
theorem fixMul_eval (st : State) (wa wb f wo : Nat) (a b : CombExpr) (x : BitVec wa) (y : BitVec wb)
    (ha : evalExpr st a = some ⟨wa, x⟩) (hb : evalExpr st b = some ⟨wb, y⟩) (hf : f < 2 ^ (wa + wb)) :
    evalExpr st (fixMulE wa wb f wo a b)
      = some ⟨wo, BitVec.ofNat wo ((x.toNat * y.toNat) / 2 ^ f)⟩ := by
  have e3 : evalExpr st (.bin .mul (.zext a (wa + wb)) (.zext b (wa + wb)))
      = some ⟨wa + wb, BitVec.setWidth (wa + wb) x * BitVec.setWidth (wa + wb) y⟩ := by
    simp [evalExpr, ha, hb, BitVec.zeroExtend]
  have hk : (BitVec.ofNat (wa + wb) f).toNat = f := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  have e4 : evalExpr st (.bin .lshr (.bin .mul (.zext a (wa + wb)) (.zext b (wa + wb)))
      (cst (BitVec.ofNat (wa + wb) f)))
      = some ⟨wa + wb, (BitVec.setWidth (wa + wb) x * BitVec.setWidth (wa + wb) y) >>> f⟩ := by
    simp [evalExpr, ha, hb, cst, hk, BitVec.zeroExtend]
  have hxW : x.toNat < 2 ^ (wa + wb) :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hyW : y.toNat < 2 ^ (wa + wb) :=
    Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : x.toNat * y.toNat < 2 ^ (wa + wb) := by
    rw [Nat.pow_add]
    rcases Nat.eq_zero_or_pos y.toNat with h0 | hpos
    · rw [h0, Nat.mul_zero]; exact Nat.mul_pos (Nat.two_pow_pos wa) (Nat.two_pow_pos wb)
    · exact Nat.mul_lt_mul'' x.isLt y.isLt
  have hmul : (BitVec.setWidth (wa + wb) x * BitVec.setWidth (wa + wb) y).toNat
      = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hxW, Nat.mod_eq_of_lt hyW, Nat.mod_eq_of_lt hprod]
  have htr : ∀ (W : Nat) (v : BitVec W), (BitVec.truncate wo v).toNat = v.toNat % 2 ^ wo := by
    intro W v
    simp [BitVec.truncate, BitVec.toNat_setWidth]
  have etr : evalExpr st (.trunc (.bin .lshr (.bin .mul (.zext a (wa + wb)) (.zext b (wa + wb)))
      (cst (BitVec.ofNat (wa + wb) f))) wo)
      = (evalExpr st (.bin .lshr (.bin .mul (.zext a (wa + wb)) (.zext b (wa + wb)))
          (cst (BitVec.ofNat (wa + wb) f)))).bind
          (fun v => some ⟨wo, BitVec.truncate wo v.2⟩) := rfl
  show evalExpr st (.trunc (.bin .lshr (.bin .mul (.zext a (wa + wb)) (.zext b (wa + wb)))
      (cst (BitVec.ofNat (wa + wb) f))) wo) = _
  rw [etr, e4]
  simp only [Option.bind_some, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
  apply BitVec.eq_of_toNat_eq
  rw [htr, BitVec.toNat_ushiftRight, hmul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-! ## 具體模組：Q4.4（8 位元，小數 4 位）的乘法與加法 -/

/-- Q4.4 定點乘法（組合）：out = (a · b) >> 4，截斷為 8 位元。 -/
def fixMulRtl : RtlModule where
  name := "fix_mul"
  syncReset := true
  ports := [
    { name := "a", width := 8, dir := .input },
    { name := "b", width := 8, dir := .input },
    { name := "out", width := 8, dir := .output } ]
  combLogic := [ { target := "out", expr := fixMulE 8 8 4 8 (var "a") (var "b") } ]
  regs := []

/-- Q4.4 定點加法（組合，捲繞）。 -/
def fixAddRtl : RtlModule where
  name := "fix_add"
  syncReset := true
  ports := [
    { name := "a", width := 8, dir := .input },
    { name := "b", width := 8, dir := .input },
    { name := "out", width := 8, dir := .output } ]
  combLogic := [ { target := "out", expr := fixAddE 8 (var "a") (var "b") } ]
  regs := []

example : checkModule fixMulRtl = none := by decide
example : checkModule fixAddRtl = none := by decide
example : emitVeryl fixMulRtl |>.isSome := by rfl
example : emitVeryl fixAddRtl |>.isSome := by rfl

end LeanEDA.HLS
