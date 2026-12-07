/-
LeanEDA / HLS — 範例：8-bit ALU（roadmap v0.3）

用 DSL combinator 建構，附完整精化定理：
`evalExpr st alu8Y = some ⟨8, aluSpec op a b⟩` 對任意輸入成立（全輸入域）。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-! ## 黃金模型（純函數規格） -/

/-- ALU 數學規格：op 00=add, 01=sub, 10=and, 11=or。 -/
def aluSpec (op : BitVec 2) (a b : BitVec 8) : BitVec 8 :=
  if op = 0#2 then a + b
  else if op = 1#2 then a - b
  else if op = 2#2 then a &&& b
  else a ||| b

/-! ## DSL 建構 -/

/-- y = mux(op==0, a+b, mux(op==1, a-b, mux(op==2, a&b, a|b)))，以 combinator 組出。 -/
def alu8Y : CombExpr :=
  muxE (eqE (var "op") (cst 0#2))
    (addE (var "a") (var "b"))
    (muxE (eqE (var "op") (cst 1#2))
      (subE (var "a") (var "b"))
      (muxE (eqE (var "op") (cst 2#2))
        (andE (var "a") (var "b"))
        (orE (var "a") (var "b"))))

/-- ALU 模組（純組合，無暫存器）。 -/
def alu8 : RtlModule where
  name := "alu8"
  syncReset := true
  ports := [
    { name := "op", width := 2, dir := .input },
    { name := "a",  width := 8, dir := .input },
    { name := "b",  width := 8, dir := .input },
    { name := "y",  width := 8, dir := .output }
  ]
  combLogic := [
    { target := "y", expr := alu8Y }
  ]

/-! ## 良構與輸出 -/

example : checkModule alu8 = none := by rfl

example : emitVeryl alu8 |>.isSome := by rfl

/-! ## 精化定理（全輸入域） -/

theorem alu8_refine (st : State) (op : BitVec 2) (a b : BitVec 8)
    (hop : st "op" = some ⟨2, op⟩) (ha : st "a" = some ⟨8, a⟩) (hb : st "b" = some ⟨8, b⟩) :
    evalExpr st alu8Y = some ⟨8, aluSpec op a b⟩ := by
  by_cases h0 : op = 0#2
  · simp only [alu8Y, muxE, eqE, addE, subE, andE, orE, cst, var]
    simp [evalExpr, asBit, aluSpec, hop, ha, hb, h0]
  · by_cases h1 : op = 1#2
    · simp only [alu8Y, muxE, eqE, addE, subE, andE, orE, cst, var]
      simp [evalExpr, asBit, aluSpec, hop, ha, hb, h0, h1]
    · by_cases h2 : op = 2#2
      · simp only [alu8Y, muxE, eqE, addE, subE, andE, orE, cst, var]
        simp [evalExpr, asBit, aluSpec, hop, ha, hb, h0, h1, h2]
      · simp only [alu8Y, muxE, eqE, addE, subE, andE, orE, cst, var]
        simp [evalExpr, asBit, aluSpec, hop, ha, hb, h0, h1, h2]

end LeanEDA.HLS
