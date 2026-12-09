/-
LeanEDA / HLS — 張量程式 IR（roadmap3.x v3.0.0）

張量圖 `TGraph w`：SSA 節點串列，每個節點只引用較早的節點（天然無環）。
元素型別為 `BitVec w`（模 2^w 運算；硬體與證明共用同一語義），資料為 row-major `List`。

語義的唯一來源為 `TGraph.eval`；後續版本的降階（`TensorLower.lean`）與 RTL 均對它精化。
-/

import LeanEDA.HLS.Basic

namespace LeanEDA.HLS

/-- 張量形狀（各維長度，row-major）。 -/
abbrev Shape := List Nat

/-- 形狀的元素總數。 -/
def Shape.numel (s : Shape) : Nat := s.foldr (· * ·) 1

/-- 逐元素二元運算。 -/
inductive TOp where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- 逐元素運算的語義（模 2^w）。 -/
def TOp.apply {w : Nat} : TOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- 對應的 RTL 二元運算。 -/
def TOp.toBinOp : TOp → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- 有號 ReLU：最高位為 1（負數）時為 0，否則為原值。 -/
def reluBV {w : Nat} (x : BitVec w) : BitVec w := if x.msb then 0#w else x

/-- 張量圖節點；運算元以較早節點的索引引用。 -/
inductive TNode (w : Nat) where
  | input  (shape : Shape)
  | const  (shape : Shape) (data : List (BitVec w))
  | bin    (op : TOp) (a b : Nat)
  | matmul (a b : Nat)
  | relu   (a : Nat)
  | sum    (a : Nat)
  deriving Repr

/-- 張量圖：節點串列與輸出節點索引。 -/
structure TGraph (w : Nat) where
  nodes  : List (TNode w)
  output : Nat
  deriving Repr

/-- 節點直接引用的節點索引。 -/
def TNode.refs {w : Nat} : TNode w → List Nat
  | .bin _ a b => [a, b]
  | .matmul a b => [a, b]
  | .relu a => [a]
  | .sum a => [a]
  | _ => []

/-! ## 形狀推導與驗證 -/

/-- 單一節點的輸出形狀（`shapes` 為較早節點的形狀）。 -/
def TNode.shapeOf {w : Nat} (shapes : List Shape) (i : Nat) : TNode w → Except String Shape
  | .input s => pure s
  | .const s d =>
    if d.length = s.numel then pure s
    else throw s!"節點 {i}: 常數資料長度 {d.length} 與形狀 {s} 不符"
  | .bin _ a b =>
    if shapes.getD a [] = shapes.getD b [] then pure (shapes.getD a [])
    else throw s!"節點 {i}: 逐元素運算形狀不符 {shapes.getD a []} vs {shapes.getD b []}"
  | .matmul a b =>
    match shapes.getD a [], shapes.getD b [] with
    | [m, k], [k', n] =>
      if k = k' ∧ 0 < k then pure [m, n]
      else throw s!"節點 {i}: matmul 內維不符或為 0（{k} vs {k'}）"
    | sa, sb => throw s!"節點 {i}: matmul 需要二維張量（{sa} · {sb}）"
  | .relu a => pure (shapes.getD a [])
  | .sum a =>
    if 0 < (shapes.getD a []).numel then pure [1]
    else throw s!"節點 {i}: sum 的輸入為空張量"

/-- 依序推導所有節點的形狀，並檢查引用只指向較早節點。 -/
def inferShapesAux {w : Nat} (i : Nat) (acc : List Shape) : List (TNode w) → Except String (List Shape)
  | [] => pure acc
  | n :: rest =>
    if n.refs.all (· < i) then do
      let s ← n.shapeOf acc i
      inferShapesAux (i + 1) (acc ++ [s]) rest
    else throw s!"節點 {i} 引用了較晚（或自己）的節點 {n.refs}"

/-- 整張圖的形狀推導。 -/
def TGraph.inferShapes {w : Nat} (g : TGraph w) : Except String (List Shape) :=
  inferShapesAux 0 [] g.nodes

/-- 靜態檢查：引用、形狀、常數長度、輸出索引皆合法；成功時回傳各節點形狀。 -/
def TGraph.validate {w : Nat} (g : TGraph w) : Except String (List Shape) := do
  let shapes ← g.inferShapes
  if g.output < g.nodes.length then pure shapes
  else throw s!"輸出節點索引 {g.output} 超出範圍（共 {g.nodes.length} 個節點）"

/-! ## 參考語義 -/

/-- 點積：`Σ_{l<k} a(l) · b(l)`，自 0 起左折疊。 -/
def dotBV {w : Nat} (k : Nat) (a b : Nat → BitVec w) : BitVec w :=
  (List.range k).foldl (fun acc l => acc + a l * b l) 0#w

/-- 矩陣乘的 row-major 資料：A 為 m×k、B 為 k×n。 -/
def matmulData {w : Nat} (m k n : Nat) (A B : List (BitVec w)) : List (BitVec w) :=
  (List.range (m * n)).map fun idx =>
    dotBV k (fun l => A.getD ((idx / n) * k + l) 0#w) (fun l => B.getD (l * n + idx % n) 0#w)

/-- 單一節點的值；`shapes` 為形狀表，`vals` 為較早節點的值，`env i` 為第 i 個 input 節點的資料。 -/
def TNode.evalWith {w : Nat} (shapes : List Shape) (vals : List (List (BitVec w)))
    (env : Nat → List (BitVec w)) (i : Nat) : TNode w → List (BitVec w)
  | .input _ => env i
  | .const _ d => d
  | .bin op a b => List.zipWith op.apply (vals.getD a []) (vals.getD b [])
  | .matmul a b =>
    match shapes.getD a [], shapes.getD b [] with
    | [m, k], [_, n] => matmulData m k n (vals.getD a []) (vals.getD b [])
    | _, _ => []
  | .relu a => (vals.getD a []).map reluBV
  | .sum a => [(vals.getD a []).foldl (· + ·) 0#w]

/-- 依序求出所有節點的值（`acc` 為已求出的值）。 -/
def evalNodesAux {w : Nat} (shapes : List Shape) (env : Nat → List (BitVec w)) :
    Nat → List (List (BitVec w)) → List (TNode w) → List (List (BitVec w))
  | _, acc, [] => acc
  | i, acc, n :: rest => evalNodesAux shapes env (i + 1) (acc ++ [n.evalWith shapes acc env i]) rest

/-- 所有節點的值（未驗證；形狀表由呼叫者提供）。 -/
def TGraph.evalNodes {w : Nat} (g : TGraph w) (shapes : List Shape) (env : Nat → List (BitVec w)) :
    List (List (BitVec w)) :=
  evalNodesAux shapes env 0 [] g.nodes

/-- 參考求值：先驗證，再回傳輸出節點的 row-major 資料。 -/
def TGraph.eval {w : Nat} (g : TGraph w) (env : Nat → List (BitVec w)) :
    Except String (List (BitVec w)) := do
  let shapes ← g.validate
  pure ((g.evalNodes shapes env).getD g.output [])

/-! ## 範例 -/

/-- `relu(x · W + b)`：x 為 1×2 輸入，W 為 2×2、b 為 1×2 常數（8 bit）。 -/
def tLinRelu : TGraph 8 where
  nodes := [ .input [1, 2],
             .const [2, 2] [1#8, 2#8, 3#8, 4#8],
             .matmul 0 1,
             .const [1, 2] [0#8, 0xF0#8],
             .bin .add 2 3,
             .relu 4 ]
  output := 5

/-- 2×2 矩陣乘（兩個輸入）。 -/
def tMatmul2 : TGraph 8 where
  nodes := [ .input [2, 2], .input [2, 2], .matmul 0 1 ]
  output := 2

/-- 形狀錯誤的圖（2×3 · 2×2）。 -/
def tBadShape : TGraph 8 where
  nodes := [ .input [2, 3], .input [2, 2], .matmul 0 1 ]
  output := 2

/-- 引用較晚節點的圖。 -/
def tBadRef : TGraph 8 where
  nodes := [ .bin .add 0 1, .input [1] ]
  output := 0

/-- 範例輸入：x = [5, 6]；矩陣輸入 [[1,2],[3,4]] 與 [[5,6],[7,8]]。 -/
def tEnvLin : Nat → List (BitVec 8)
  | 0 => [5#8, 6#8]
  | _ => []

def tEnvMm : Nat → List (BitVec 8)
  | 0 => [1#8, 2#8, 3#8, 4#8]
  | 1 => [5#8, 6#8, 7#8, 8#8]
  | _ => []

-- x·W = [5+18, 10+24] = [23, 34]；+b = [23, 34+0xF0 = 0x112 mod 256 = 18]；relu 皆非負。
example : tLinRelu.eval tEnvLin = .ok [23#8, 18#8] := by rfl

-- [[1,2],[3,4]]·[[5,6],[7,8]] = [[19,22],[43,50]]
example : tMatmul2.eval tEnvMm = .ok [19#8, 22#8, 43#8, 50#8] := by rfl

example : tLinRelu.validate = .ok [[1, 2], [2, 2], [1, 2], [1, 2], [1, 2], [1, 2]] := by rfl

example : (tBadShape.validate matches .error _) = true := by decide

example : (tBadRef.validate matches .error _) = true := by decide

-- ReLU 對負數（msb = 1）輸出 0。
example : reluBV (0xF0#8) = 0#8 := by decide
example : reluBV (0x10#8) = 0x10#8 := by decide

end LeanEDA.HLS
