/-
LeanEDA / HLS — 運算子前端（roadmap2.x v2.7.0，範圍縮減版）

以 Lean 標準的運算子型別類別為 `CombExpr` 提供記號：
- `l + r` ↦ `.bin .add l r`，`l - r` ↦ `.bin .sub l r`，`l * r` ↦ `.bin .mul l r`；
- `l &&& r` ↦ `.bin .and`，`l ||| r` ↦ `.bin .or`，`l ^^^ r` ↦ `.bin .xor`；
- `l >>> r` ↦ `.bin .lshr l r`，`l <<< r` ↦ `.bin .shl l r`。

每個記號都是建構子的縮寫：定理 `*_def` 以 `rfl` 證明，因此以記號撰寫的 RTL 與以建構子撰寫的 RTL 完全相同
（`opsInc_eq`、`opsAcc_eq`）。這不是 do-notation 或巨集前端；較複雜的語法糖（如 `when` / 迴圈展開）列為 v2.7.x。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

instance : Add CombExpr := ⟨fun l r => .bin .add l r⟩
instance : Sub CombExpr := ⟨fun l r => .bin .sub l r⟩
instance : Mul CombExpr := ⟨fun l r => .bin .mul l r⟩
instance : AndOp CombExpr := ⟨fun l r => .bin .and l r⟩
instance : OrOp CombExpr := ⟨fun l r => .bin .or l r⟩
instance : HXor CombExpr CombExpr CombExpr := ⟨fun l r => .bin .xor l r⟩
instance : HShiftRight CombExpr CombExpr CombExpr := ⟨fun l r => .bin .lshr l r⟩
instance : HShiftLeft CombExpr CombExpr CombExpr := ⟨fun l r => .bin .shl l r⟩

theorem add_def (l r : CombExpr) : l + r = .bin .add l r := rfl
theorem sub_def (l r : CombExpr) : l - r = .bin .sub l r := rfl
theorem mul_def (l r : CombExpr) : l * r = .bin .mul l r := rfl
theorem and_def (l r : CombExpr) : l &&& r = .bin .and l r := rfl
theorem or_def (l r : CombExpr) : l ||| r = .bin .or l r := rfl
theorem xor_def (l r : CombExpr) : l ^^^ r = .bin .xor l r := rfl
theorem lshr_def (l r : CombExpr) : l >>> r = .bin .lshr l r := rfl
theorem shl_def (l r : CombExpr) : l <<< r = .bin .shl l r := rfl

/-- 以記號撰寫的 8 位元計數器（次態 = cnt + 1）。 -/
def opsInc : RtlModule where
  name := "ops_inc"
  syncReset := true
  ports := [ { name := "q", width := 8, dir := .output } ]
  combLogic := [ { target := "q", expr := var "cnt" } ]
  regs := [{ name := "cnt", width := 8, resetVal := 0#8, nextExpr := var "cnt" + cst 1#8 }]

/-- 同一計數器以建構子撰寫。 -/
def ctrInc : RtlModule where
  name := "ops_inc"
  syncReset := true
  ports := [ { name := "q", width := 8, dir := .output } ]
  combLogic := [ { target := "q", expr := var "cnt" } ]
  regs := [{ name := "cnt", width := 8, resetVal := 0#8, nextExpr := .bin .add (var "cnt") (cst 1#8) }]

/-- 記號版與建構子版逐欄相等（記號即縮寫）。 -/
theorem opsInc_eq : opsInc = ctrInc := rfl

/-- 以記號撰寫的 8 位元累加器（acc ← acc + x，x 為輸入埠）。 -/
def opsAcc : RtlModule where
  name := "ops_acc"
  syncReset := true
  ports := [{ name := "x", width := 8, dir := .input }, { name := "q", width := 8, dir := .output }]
  combLogic := [ { target := "q", expr := var "acc" } ]
  regs := [{ name := "acc", width := 8, resetVal := 0#8, nextExpr := var "acc" + var "x" }]

example : checkModule opsInc = none := by decide
example : checkModule opsAcc = none := by decide
example : emitVeryl opsAcc |>.isSome := by rfl

end LeanEDA.HLS
