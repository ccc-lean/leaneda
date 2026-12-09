/-
LeanEDA / HLS — 量化 MLP 推論示範（roadmap3.x v3.4.0）

`mlpGraph`：`relu(x·W1 + b1)·W2 + b2`（4 → 6 → 3，16 位元二補數）。權重由 `scripts/train_mlp.py`
在本專案自行產生的合成資料上訓練並量化（`MlpData.lean`）。

- `mlp_refine`：`tensorRTL_refine` 的實例，`tensorRtl "mlp" mlpGraph` 的輸出埠在排程後等於參考語義。
- `mlpReport`：在測試集上比對三方結果：參考語義 `eval`、RTL 的逐週期模擬（`stepClock`）、
  Python 端的整數推論；並計算準確率（`leaneda mlp`）。
-/

import LeanEDA.HLS.TensorLower
import LeanEDA.HLS.Examples.MlpData

namespace LeanEDA.HLS.Mlp

open LeanEDA.HLS

/-- 4 → 6（ReLU）→ 3 的 MLP 張量圖。 -/
def mlpGraph : TGraph 16 where
  nodes := [ .input [1, 4],
             .const [4, 6] w1, .matmul 0 1, .const [1, 6] b1, .bin .add 2 3, .relu 4,
             .const [6, 3] w2, .matmul 5 6, .const [1, 3] b2, .bin .add 7 8 ]
  output := 9

def mlpShapes : List Shape :=
  [[1, 4], [4, 6], [1, 6], [1, 6], [1, 6], [1, 6], [6, 3], [1, 3], [1, 3], [1, 3]]

theorem mlp_validate : mlpGraph.validate = .ok mlpShapes := by rfl

theorem mlp_checks : lowerChecks (lowerDf "mlp" mlpGraph mlpShapes) (outAliases mlpGraph mlpShapes) = true := by
  decide

/-- MLP 的 RTL 精化（`tensorRTL_refine` 的實例）。 -/
theorem mlp_refine (env : Nat → List (BitVec 16)) (henv : EnvOk mlpGraph env) (I : State)
    (hI : ∀ a < mlpGraph.nodes.length, (mlpGraph.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (mlpShapes.getD a []).numel,
        I (tName [a, i]) = some ⟨16, (leafVal env a (mlpGraph.nodes.getD a .dflt)).getD i 0#16⟩)
    (hK : I kSh = some ⟨16, 15#16⟩ ∧ I kOne = some ⟨16, 1#16⟩) :
    ∃ out, mlpGraph.eval env = .ok out ∧
      ∀ t, ∃ s, dfgTraceC (lowerDf "mlp" mlpGraph mlpShapes) (constTies mlpGraph mlpShapes)
          (outAliases mlpGraph mlpShapes) (initState (lowerDf "mlp" mlpGraph mlpShapes) 16 I) (t + 1) = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf "mlp" mlpGraph mlpShapes))
            (elName mlpGraph mlpShapes mlpGraph.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨16, out.getD i 0#16⟩ :=
  tensorRTL_refine "mlp" mlpGraph mlpShapes env rfl henv mlp_checks I hI (fun _ => hK)

/-- 延遲：三個輸出都在第 15 拍排定。 -/
theorem mlp_latency : (List.range 3).map (fun i => cycleOf (asap (lowerDf "mlp" mlpGraph mlpShapes))
    (elName mlpGraph mlpShapes mlpGraph.output i)) = [15, 15, 15] := by decide

/-! ## 推論與三方比對（可執行） -/

/-- 有號 argmax（同分時取較小索引）。 -/
def argmaxInt (xs : List (BitVec 16)) : Nat :=
  (xs.zipIdx.foldl (fun (best : Option (Int × Nat)) (p : BitVec 16 × Nat) =>
    match best with
    | none => some (p.1.toInt, p.2)
    | some (bv, bi) => if p.1.toInt > bv then some (p.1.toInt, p.2) else some (bv, bi)) none).elim 0 (·.2)

def toInput (x : List Nat) : List (BitVec 16) := x.map (BitVec.ofNat 16)

/-- 參考語義的輸出 logits。 -/
def evalLogits (x : List Nat) : Option (List (BitVec 16)) :=
  match mlpGraph.eval (fun _ => toInput x) with
  | .ok v => some v
  | .error _ => none

/-- RTL 模組。 -/
def mlpRtl : RtlModule := tensorRtl "mlp" mlpGraph

/-- RTL 模擬的初始狀態：輸入埠綁定 x，暫存器與常數取 0（常數在第一拍組合階段即被綁定）。 -/
def rtlInit (x : List Nat) : State := fun k =>
  match (List.range 4).find? (fun i => tName [0, i] == k) with
  | some i => some ⟨16, (toInput x).getD i 0#16⟩
  | none => some ⟨16, 0#16⟩

/-- 以 `stepClock` 跑 n 拍。 -/
def runN (m : RtlModule) (s : State) : Nat → Option State
  | 0 => some s
  | n + 1 => do
    let s' ← stepClock m s false
    runN m s' n

/-- RTL 在 16 拍後的輸出 logits（排程延遲 15 拍，輸出別名再晚一拍）。 -/
def rtlLogits (x : List Nat) : Option (List (BitVec 16)) := do
  let s ← runN mlpRtl (rtlInit x) 16
  (List.range 3).mapM fun i => match s ("y_" ++ toString i) with
    | some ⟨16, v⟩ => some v
    | _ => none

/-- 測試集上的比對報告。 -/
def mlpReport : String := Id.run do
  let mut agreeEval := 0
  let mut agreePy := 0
  let mut correct := 0
  let mut fails := 0
  let n := testX.length
  for (x, j) in testX.zipIdx do
    match evalLogits x, rtlLogits x with
    | some e, some r =>
      if e == r then agreeEval := agreeEval + 1
      let p := argmaxInt e
      if p == pyPred.getD j 99 then agreePy := agreePy + 1
      if p == testY.getD j 99 then correct := correct + 1
    | _, _ => fails := fails + 1
  return s!"samples {n}\nRTL logits == eval logits: {agreeEval}/{n}\n" ++
    s!"eval argmax == Python integer prediction: {agreePy}/{n}\n" ++
    s!"accuracy (eval argmax vs label): {correct}/{n}\nsimulation failures: {fails}"

end LeanEDA.HLS.Mlp
