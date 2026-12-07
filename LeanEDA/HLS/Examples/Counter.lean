/-
LeanEDA / HLS — 範例：8-bit 計數器（doc/hls/spec.md §13 M1、M5）

- `counter8`：rst 歸零、en 致能時遞增的 8-bit 計數器
- 單步定理：reset 行為、致能遞增行為
- 多步歸納：reset 後連續致能 n 週期，cnt = cur + ofNat 8 n
-/

import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-- 8-bit 帶致能遞增計數器。 -/
def counter8 : RtlModule where
  name := "counter8"
  syncReset := true
  ports := [
    { name := "en",      width := 1, dir := .input },
    { name := "cnt_out", width := 8, dir := .output }
  ]
  combLogic := [
    { target := "next_cnt", expr := .bin .add (.sig "cnt") (.const 8 1#8) },
    { target := "cnt_out",  expr := .sig "cnt" }
  ]
  regs := [
    { name     := "cnt"
      width    := 8
      resetVal := 0#8
      nextExpr := .sig "next_cnt"
      enable   := some (.sig "en") }
  ]

/-- 位寬推導成功（doc/hls/spec.md §13 M2）。 -/
example : (buildWidthEnv counter8).isSome := by
  simp [buildWidthEnv, inferWidth, counter8]

/-- 位寬環境內容抽查。 -/
example : buildWidthEnv counter8 = some (fun k =>
    if k == "next_cnt" then some 8
    else if k == "cnt_out" then some 8
    else if k == "en" then some 1
    else if k == "cnt" then some 8
    else none) := by
  simp [buildWidthEnv, inferWidth, counter8]
  funext k
  by_cases h : k = "next_cnt" <;> by_cases h2 : k = "cnt_out" <;>
    by_cases h3 : k = "en" <;> by_cases h4 : k = "cnt" <;>
    simp [h, h2, h3, h4]

/-- `stepClock counter8 st true` 的具體結果：cnt 歸零（reset 優先）。 -/
theorem counter8_reset_eq (st : State) (cur : BitVec 8) (hcnt : st "cnt" = some ⟨8, cur⟩) :
    stepClock counter8 st true =
      some (setSig (setSig (setSig st "next_cnt" ⟨8, cur + 1#8⟩) "cnt_out" ⟨8, cur⟩)
        "cnt" ⟨8, 0#8⟩) := by
  simp [stepClock, updateRegs, counter8, evalCombList, evalExpr, nextRegVal, setSig, hcnt]

/-- Reset 行為（doc/hls/spec.md §13 M1）：rst 一個週期後 cnt 必為 0#8。 -/
theorem counter8_reset (st : State) (cur : BitVec 8) (hcnt : st "cnt" = some ⟨8, cur⟩) :
    ∃ st', stepClock counter8 st true = some st' ∧ st' "cnt" = some ⟨8, 0#8⟩ :=
  ⟨_, counter8_reset_eq st cur hcnt, by simp [setSig]⟩

/-- `stepClock counter8 st false`（en 致能）的具體結果：cnt 遞增。 -/
theorem counter8_step_inc_eq (st : State) (cur : BitVec 8)
    (hcnt : st "cnt" = some ⟨8, cur⟩) (hen : st "en" = some ⟨1, 1#1⟩) :
    stepClock counter8 st false =
      some (setSig (setSig (setSig st "next_cnt" ⟨8, cur + 1#8⟩) "cnt_out" ⟨8, cur⟩)
        "cnt" ⟨8, cur + 1#8⟩) := by
  simp [stepClock, updateRegs, counter8, evalCombList, evalExpr, nextRegVal, asBit, setSig,
    hcnt, hen]

/-- 單步遞增行為（doc/hls/spec.md §13 M1）。 -/
theorem counter8_step_inc (st : State) (cur : BitVec 8)
    (hcnt : st "cnt" = some ⟨8, cur⟩) (hen : st "en" = some ⟨1, 1#1⟩) :
    ∃ st', stepClock counter8 st false = some st' ∧ st' "cnt" = some ⟨8, cur + 1#8⟩ :=
  ⟨_, counter8_step_inc_eq st cur hcnt hen, by simp [setSig]⟩

/-- 連續致能 n 個週期的執行（不含 reset）。 -/
def runEnabled (st : State) : Nat → Option State
  | 0 => some st
  | n + 1 => do
    let st' ← stepClock counter8 st false
    runEnabled st' n

/-- 多步歸納（doc/hls/spec.md §13 M5）：致能 n 週期後 cnt = cur + ofNat 8 n。 -/
theorem counter8_run_enabled (st : State) (cur : BitVec 8)
    (hcnt : st "cnt" = some ⟨8, cur⟩) (hen : st "en" = some ⟨1, 1#1⟩) (n : Nat) :
    ∃ st', runEnabled st n = some st' ∧
           st' "cnt" = some ⟨8, cur + BitVec.ofNat 8 n⟩ ∧
           st' "en" = some ⟨1, 1#1⟩ := by
  induction n generalizing st cur with
  | zero => exact ⟨st, rfl, by simp [hcnt], by simp [hen]⟩
  | succ n ih =>
    have hstep := counter8_step_inc_eq st cur hcnt hen
    obtain ⟨stm, hrunm, hcntm, henm⟩ := ih
      (setSig (setSig (setSig st "next_cnt" ⟨8, cur + 1#8⟩) "cnt_out" ⟨8, cur⟩)
        "cnt" ⟨8, cur + 1#8⟩)
      (cur + 1#8) (by simp [setSig]) (by simp [setSig, hen])
    have hw : (cur + 1#8) + BitVec.ofNat 8 n = cur + BitVec.ofNat 8 (n + 1) := by
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 8 n) (1#8), BitVec.add_assoc]
    rw [hw] at hcntm
    refine ⟨stm, ?_, hcntm, henm⟩
    simp only [runEnabled]
    rw [hstep]
    exact hrunm

-- Veryl 輸出（doc/hls/spec.md §13 M3）
#eval emitVeryl counter8

end LeanEDA.HLS
