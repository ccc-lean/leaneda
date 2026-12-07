/-
LeanEDA / HLS — 範例：排程後加法樹（roadmap v0.5）

資料流圖 y = (a + b) + c，ASAP 排程結果：
- t1 = a + b 排在 cycle 1
- y  = t1 + c 排在 cycle 2

排程後 lowering：t1 落暫存器（管線切割），y 為組合輸出。
精化定理：常數輸入一拍後，輸出 == 資料流語義 (a + b) + c。
-/

import LeanEDA.HLS.Schedule
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-! ## 資料流圖與排程 -/

def adderTree2 : Dataflow where
  name := "adder_tree2"
  inputs := [
    { name := "a", width := 8, dir := .input },
    { name := "b", width := 8, dir := .input },
    { name := "c", width := 8, dir := .input }
  ]
  output := { name := "y", width := 8, dir := .output }
  nodes := [
    { target := "t1", op := .add, lhs := "a", rhs := "b" },
    { target := "y",  op := .add, lhs := "t1", rhs := "c" }
  ]

/-- ASAP 排程結果：t1 在 cycle 1、y 在 cycle 2。 -/
example : asap adderTree2 = [("y", 2), ("t1", 1)] := by rfl

/-- 所有節點 cycle ≥ 1（一般引理套用）。 -/
example : (asap adderTree2).all (fun p => p.2 ≥ 1) := asap_all_ge1 _

/-- 依賴序性質：y（cycle 2）晚於其依賴節點 t1（cycle 1）。 -/
example : ((asap adderTree2).lookup "y").getD 0 > ((asap adderTree2).lookup "t1").getD 0 := by
  decide

/-! ## 排程後 lowering（依排程插入管線暫存器） -/

/-- 依排程 lowering：cycle 1 節點落暫存器，cycle 2 節點為組合輸出。 -/
def adderTreeSched : RtlModule where
  name := "adder_tree_sched"
  syncReset := true
  ports := adderTree2.inputs ++ [adderTree2.output]
  combLogic := [
    { target := "y", expr := addE (var "t1_r") (var "c") }
  ]
  regs := [
    { name := "t1_r", width := 8, resetVal := 0#8,
      nextExpr := addE (var "a") (var "b") }
  ]

example : checkModule adderTreeSched = none := by rfl

example : emitVeryl adderTreeSched |>.isSome := by rfl

/-! ## 排程精化定理 -/

/--
排程精化（roadmap v0.5 §5.2）：常數輸入 a、b、c 下，
- 第 1 拍後：管線暫存器 t1_r = a + b（cycle 1 節點的值）；
- 第 2 拍後：輸出 y = (a + b) + c == 資料流語義，t1_r 維持。
-/
theorem adderTree_refine (st : State) (a b c t1 : BitVec 8)
    (ha : st "a" = some ⟨8, a⟩) (hb : st "b" = some ⟨8, b⟩) (hc : st "c" = some ⟨8, c⟩)
    (ht1 : st "t1_r" = some ⟨8, t1⟩) :
    ∃ st', stepClock adderTreeSched st false = some st' ∧
      st' "t1_r" = some ⟨8, a + b⟩ ∧
      ∃ st'', stepClock adderTreeSched st' false = some st'' ∧
        st'' "t1_r" = some ⟨8, a + b⟩ ∧
        st'' "y" = some ⟨8, (a + b) + c⟩ := by
  have h1 : stepClock adderTreeSched st false =
      some (setSig (setSig st "y" ⟨8, t1 + c⟩) "t1_r" ⟨8, a + b⟩) := by
    simp [stepClock, updateRegs, adderTreeSched, evalCombList, evalExpr, nextRegVal,
      asBit, setSig, addE, var, ha, hb, hc, ht1]
  refine ⟨setSig (setSig st "y" ⟨8, t1 + c⟩) "t1_r" ⟨8, a + b⟩, h1, rfl,
    setSig (setSig (setSig (setSig st "y" ⟨8, t1 + c⟩) "t1_r" ⟨8, a + b⟩)
      "y" ⟨8, (a + b) + c⟩) "t1_r" ⟨8, a + b⟩, ?_, rfl, ?_⟩
  · simp [stepClock, updateRegs, adderTreeSched, evalCombList, evalExpr, nextRegVal,
      asBit, setSig, addE, var, ha, hb, hc]
  · simp [stepClock, updateRegs, adderTreeSched, evalCombList, evalExpr, nextRegVal,
      asBit, setSig, addE, var, ha, hb, hc]

end LeanEDA.HLS
