/-
LeanEDA / HLS — 效能證明與資源報告（roadmap v0.8）

- `pipeN_steady`：穩態吞吐定理——全滿 N 級管線持續供料下每拍皆滿
  （throughput = 1 data/cycle；對任意級數成立）。
- `pipe3_full`：3 級管線的填充定理（3 拍後全滿，latency = 3），
  搭配 v0.4 的 `pipe3_latency`（精確輸出時點）。
- `resourceReport`：IR 層資源報告（暫存器位元數 / 組合賦值數 / 埠數），
  作為 EDA 回饋的唯讀介面（不入 TCB）。
- 回饋迴路：參數化生成器（counterOf / pipeN）改參數重新 elaborate 後，
  所有定理為全稱命題、自動重新通過（CI 演示）。
-/

import LeanEDA.HLS.Param
import LeanEDA.HLS.Examples.Counter

namespace LeanEDA.HLS

/-! ## 穩態吞吐定理（參數化級數） -/

/-- 單步：全滿管線 + valid 輸入 → 仍全滿。 -/
theorem pipeNStep_full {w : Nat} (ss : List (RegStage w))
    (h : ss.all (fun s => s.v = true)) (d : BitVec w) :
    (pipeNStep true d ss).all (fun s => s.v = true) := by
  induction ss generalizing d with
  | nil => simp [pipeNStep]
  | cons s rest ih =>
    have h' : s.v = true ∧ rest.all (fun s => s.v = true) := by
      simpa [List.all_cons] using h
    obtain ⟨h1, hrest⟩ := h'
    simp only [pipeNStep, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, h1]
    exact ⟨by trivial, ih hrest s.d⟩

/--
穩態吞吐定理：全滿 N 級管線持續供應 valid 資料，任意多拍後仍全滿——
即每拍產出一筆資料（throughput = 1 data/cycle）。對任意級數與資料成立。
-/
theorem pipeN_steady {w : Nat} (ss : List (RegStage w))
    (h : ss.all (fun s => s.v = true)) (d : BitVec w) (n : Nat) :
    (pipeNFold (List.replicate n (true, d)) ss).all (fun s => s.v = true) := by
  induction n generalizing ss with
  | zero => simpa [pipeNFold] using h
  | succ n ih =>
    rw [List.replicate_succ, pipeNFold, List.foldl_cons]
    exact ih (pipeNStep true d ss) (pipeNStep_full ss h d)

/-- 3 級管線填充：全空管線連續 3 拍 valid 輸入後全滿（latency = 3）。 -/
theorem pipe3_full {w : Nat} (d : BitVec w) :
    (pipeNFold (List.replicate 3 (true, d))
      [RegStage.mk false 0#w, RegStage.mk false 0#w, RegStage.mk false 0#w]).all
      (fun s => s.v = true) := by
  simp [pipeNFold, pipeNStep, List.replicate_succ, List.foldl_cons]

/-- 組合：3 級管線於 3 拍填滿後，任意多拍維持穩態（吞吐 1/cycle）。 -/
example {w : Nat} (d : BitVec w) (m : Nat) :
    (pipeNFold (List.replicate m (true, d))
      (pipeNFold (List.replicate 3 (true, d))
        [RegStage.mk false 0#w, RegStage.mk false 0#w, RegStage.mk false 0#w])).all
      (fun s => s.v = true) := by
  have h3 : (pipeNFold (List.replicate 3 (true, d))
      [RegStage.mk false 0#w, RegStage.mk false 0#w, RegStage.mk false 0#w]).all
      (fun s => s.v = true) := by
    simp [pipeNFold, pipeNStep, List.replicate_succ, List.foldl_cons]
  exact pipeN_steady _ h3 d m

/-! ## 資源報告（EDA 回饋的唯讀介面） -/

/-- IR 層資源報告：暫存器位元數、組合賦值數、埠數。 -/
structure ResourceReport where
  regBits : Nat
  combAssigns : Nat
  ports : Nat
  deriving Repr, DecidableEq

/-- 統計模組資源（不含子模組；層級設計先 flatten）。 -/
def resourceReport (m : RtlModule) : ResourceReport :=
  { regBits := m.regs.foldl (fun acc r => acc + r.width) 0
    combAssigns := m.combLogic.length
    ports := m.ports.length }

/-- 資源報告示例：counter8 = 8 暫存器位元、2 組合賦值、2 埠。 -/
example : resourceReport counter8 = ⟨8, 2, 2⟩ := by
  simp only [resourceReport, counter8, List.foldl_cons, List.foldl_nil]
  simp

/-- 參數化設計的資源隨參數線性成長：counterOf w 的暫存器位元數 == w。 -/
example (w : Nat) : (resourceReport (counterOf w)).regBits = w := by
  simp [resourceReport, counterOf]

end LeanEDA.HLS
