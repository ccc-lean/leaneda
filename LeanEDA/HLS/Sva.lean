/-
LeanEDA / HLS — 握手斷言產生（roadmap v1.4.3，最小集）

對含 valid/ready 介面的 `RtlModule`，依命名慣例產生 SystemVerilog 斷言檢查模組：
- 輸出側通道 `X_valid`（輸出）+ `X_ready`（輸入）：DUT 的義務——
  `X_valid && !X_ready |=> X_valid`；若有資料埠 `X_d` / `X_data`（輸出），另加
  `X_valid && !X_ready |=> $stable(X_d)`。
- 輸入側通道 `X_valid`（輸入）+ `X_ready`（輸出）：環境的義務（假設），僅列為註解，不作為斷言（模擬激勵不保證遵守）。
- 重置斷言（v1.4+ §4.2）：`rst |=> !X_valid`（重置後輸出 valid 為 0）。

斷言檢查模組與 testbench 之外的 DUT 同埠連接，由 Verilator（`--assert`）執行。
Lean 端：`regStage_hold`（regStageRTL 單步保持 valid 與資料，對應上述斷言）。
執行：`scripts/sva.sh`（Verilator）。
-/

import LeanEDA.HLS.Basic
import LeanEDA.HLS.MicroArch

namespace LeanEDA.HLS

/-- 去掉結尾 "_valid"（6 字元）得到通道名。 -/
def chanBase (s : String) : String := String.mk (s.toList.take (s.length - 6))

/-- 輸出側通道（valid, ready, 選用資料埠）。 -/
def outChannels (m : RtlModule) : List (SigId × SigId × Option SigId) :=
  let outs := m.ports.filter (fun p => p.dir == .output)
  let ins := m.ports.filter (fun p => p.dir == .input)
  let outNames := outs.map (·.name)
  let inNames := ins.map (·.name)
  outs.filterMap (fun p =>
    if p.name.endsWith "_valid" then
      let base := chanBase p.name
      let ready := base ++ "_ready"
      if inNames.contains ready then
        let dataCands := [base ++ "_d", base ++ "_data"]
        let data := dataCands.find? (fun d => outNames.contains d)
        some (p.name, ready, data)
      else none
    else none)

/-- 輸入側通道（環境義務，僅註解）。 -/
def inChannels (m : RtlModule) : List (SigId × SigId) :=
  let outs := m.ports.filter (fun p => p.dir == .output)
  let ins := m.ports.filter (fun p => p.dir == .input)
  let outNames := outs.map (·.name)
  ins.filterMap (fun p =>
    if p.name.endsWith "_valid" then
      let base := chanBase p.name
      let ready := base ++ "_ready"
      if outNames.contains ready then some (p.name, ready) else none
    else none)

/-- SystemVerilog 埠宣告（全部為輸入，供斷言模組使用）。 -/
def svPortDecls (m : RtlModule) : List String :=
  m.ports.map (fun p =>
    if p.width == 1 then s!"  input logic {p.name}"
    else s!"  input logic [{p.width}-1:0] {p.name}")

/-- 斷言檢查模組（SystemVerilog）。 -/
def svaChecker (m : RtlModule) : String :=
  let asserts := (outChannels m).flatMap (fun (v, r, d) =>
    [s!"  assert property (@(posedge clk) rst |=> !{v});",
     s!"  assert property (@(posedge clk) disable iff (rst) ({v} && !{r}) |=> {v});"]
    ++ (match d with
        | some dn => [s!"  assert property (@(posedge clk) disable iff (rst) ({v} && !{r}) |=> $stable({dn}));"]
        | none => []))
  let assumes := (inChannels m).map (fun (v, r) =>
    s!"  // assumption (environment obligation, not checked by stimulus): {v} && !{r} |=> {v}")
  let ports := ["  input logic clk", "  input logic rst"] ++ svPortDecls m
  let lines : List String :=
    [s!"module {m.name}_sva ("] ++ [",\n".intercalate ports] ++ [") ;"]
    ++ assumes ++ asserts ++ ["endmodule"]
  String.intercalate "\n" lines ++ "\n"

/-! ## Lean 端證明：輸出側保持性（regStageRTL） -/

/--
保持性（對應 SVA `out_valid && !out_ready |=> out_valid` 與 `$stable(out_d)`）：
若 r_v = 1、out_ready = 0，則 RTL 單步存在，且下一拍 r_v = 1、r_d = 原資料；
輸出 out_valid = 1、out_d = 原資料。
-/
theorem regStage_hold (w : Nat) (st : State) (d : BitVec w)
    (hrv : st "r_v" = some ⟨1, 1#1⟩) (hrd : st "r_d" = some ⟨w, d⟩)
    (hor : st "out_ready" = some ⟨1, 0#1⟩) (hiv : ∃ b : BitVec 1, st "in_valid" = some ⟨1, b⟩)
    (hdin : ∃ x : BitVec w, st "in_d" = some ⟨w, x⟩) :
    (∃ st', stepClock (regStageRTL w) st false = some st') ∧
    ∀ st', stepClock (regStageRTL w) st false = some st' →
      st' "r_v" = some ⟨1, 1#1⟩ ∧ st' "r_d" = some ⟨w, d⟩ ∧
      st' "out_valid" = some ⟨1, 1#1⟩ ∧ st' "out_d" = some ⟨w, d⟩ := by
  obtain ⟨b, hb⟩ := hiv
  obtain ⟨x, hx⟩ := hdin
  have hC : evalCombList st (regStageRTL w).combLogic
      = some (setSig (setSig (setSig st "in_ready" ⟨1, 0#1⟩) "out_valid" ⟨1, 1#1⟩)
          "out_d" ⟨w, d⟩) := by
    simp [regStageRTL, evalCombList, evalExpr, muxE, var, cst, asBit, hrv, hor, hrd, setSig]
  have hS : stepClock (regStageRTL w) st false = some
      (setSig (setSig (setSig (setSig (setSig st "in_ready" ⟨1, 0#1⟩) "out_valid" ⟨1, 1#1⟩)
          "out_d" ⟨w, d⟩) "r_v" ⟨1, 1#1⟩) "r_d" ⟨w, d⟩) := by
    unfold stepClock
    rw [hC]
    simp [regStageRTL, updateRegs, nextRegVal, evalExpr, muxE, var, cst, asBit, hrv, hor, hrd, setSig]
  refine ⟨⟨_, hS⟩, fun st' h => ?_⟩
  rw [hS] at h
  cases h
  simp [setSig]

end LeanEDA.HLS
