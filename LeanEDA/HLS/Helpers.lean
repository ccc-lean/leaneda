/-
LeanEDA / HLS — IR 構建語法糖（roadmap §4.3，承接 v0.2「IR 構建 helper」）

- `regChain`：n 級暫存器鏈（延遲線），第 k 級名稱 `base_k`，reset 0。
- `vrPorts`：valid/ready 介面的埠宣告（生產端 / 消費端方向）。
- `delayLineRTL`：以 `regChain` 產生的範例模組，並以定理驗證其良構與暫存器數。
-/

import LeanEDA.HLS.WF
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-- 訊號參考。 -/
abbrev var' (id : SigId) : CombExpr := .sig id

/-- n 級暫存器鏈：第 0 級取 `src`，第 k 級取第 k-1 級；名稱 `base_k`。 -/
def regChain (base : String) (w : Nat) : Nat → CombExpr → List RegDecl
  | 0, _ => []
  | n + 1, src =>
    let prev : CombExpr := if n = 0 then src else var' (base ++ "_" ++ toString (n - 1))
    regChain base w n src ++
      [ { name := base ++ "_" ++ toString n, width := w, resetVal := 0#w, nextExpr := prev } ]

/-- 「valid / ready / data」一組埠。`producer = true`：valid、data 為輸出，ready 為輸入；否則相反。 -/
def vrPorts (base : String) (w : Nat) (producer : Bool) : List PortDecl :=
  let (vd, rd, dd) := if producer then (PortDir.output, PortDir.input, PortDir.output)
    else (PortDir.input, PortDir.output, PortDir.input)
  [ { name := base ++ "_valid", width := 1, dir := vd },
    { name := base ++ "_ready", width := 1, dir := rd },
    { name := base ++ "_data", width := w, dir := dd } ]

/-- 範例：3 級延遲線（輸入 x，輸出 y = x 延遲 3 拍）。 -/
def delayLineRTL (w : Nat) : RtlModule where
  name := "delay3"
  syncReset := true
  ports := [ { name := "x", width := w, dir := .input },
             { name := "y", width := w, dir := .output } ]
  combLogic := [ { target := "y", expr := var' "d_2" } ]
  regs := regChain "d" w 3 (var' "x")

/-- `regChain` 產生恰 n 個暫存器。 -/
theorem regChain_length (base : String) (w n : Nat) (src : CombExpr) :
    (regChain base w n src).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [regChain, ih]

example : checkModule (delayLineRTL 8) = none := by decide

example : (regChain "d" 8 3 (var' "x")).length = 3 := regChain_length _ _ _ _

example : emitVeryl (delayLineRTL 8) |>.isSome := by rfl

end LeanEDA.HLS
