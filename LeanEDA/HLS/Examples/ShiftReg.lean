/-
LeanEDA / HLS — 範例：2 級移位暫存器（roadmap v0.2 測試模組集）

無致能、無組合邏輯的最小循序模組：d → r0 → r1 → out。
-/

import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

def shiftreg2 : RtlModule where
  name := "shiftreg2"
  syncReset := true
  ports := [
    { name := "d",   width := 8, dir := .input },
    { name := "out", width := 8, dir := .output }
  ]
  combLogic := [
    { target := "out", expr := .sig "r1" }
  ]
  regs := [
    { name := "r0", width := 8, resetVal := 0#8, nextExpr := .sig "d" },
    { name := "r1", width := 8, resetVal := 0#8, nextExpr := .sig "r0" }
  ]

example : checkModule shiftreg2 = none := by
  simp [checkModule, firstDup, checkTopo, isDefinedBy, combTargets, sigsRead,
    buildWidthEnv, inferWidth, regWidthOk, shiftreg2]

theorem shiftreg2_reset_eq (st : State) (d : BitVec 8) (hd : st "d" = some ⟨8, d⟩)
    (r0 r1 : BitVec 8) (hr0 : st "r0" = some ⟨8, r0⟩) (hr1 : st "r1" = some ⟨8, r1⟩) :
    stepClock shiftreg2 st true =
      some (setSig (setSig (setSig st "out" ⟨8, r1⟩) "r0" ⟨8, 0#8⟩) "r1" ⟨8, 0#8⟩) := by
  simp [stepClock, updateRegs, shiftreg2, evalCombList, evalExpr, nextRegVal,
    asBit, setSig, hd, hr0, hr1]

theorem shiftreg2_step_eq (st : State) (d : BitVec 8) (hd : st "d" = some ⟨8, d⟩)
    (r0 r1 : BitVec 8) (hr0 : st "r0" = some ⟨8, r0⟩) (hr1 : st "r1" = some ⟨8, r1⟩) :
    stepClock shiftreg2 st false =
      some (setSig (setSig (setSig st "out" ⟨8, r1⟩) "r0" ⟨8, d⟩) "r1" ⟨8, r0⟩) := by
  simp [stepClock, updateRegs, shiftreg2, evalCombList, evalExpr, nextRegVal,
    asBit, setSig, hd, hr0, hr1]

end LeanEDA.HLS
