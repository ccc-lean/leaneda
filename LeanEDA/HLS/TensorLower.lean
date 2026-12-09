/-
LeanEDA / HLS — 張量圖降階為純量資料流（roadmap3.x v3.1.0）

`lowerDf g shapes w`：把已驗證的 `TGraph w` 完全展開為 `Dataflow`：
- `input` / `const` 節點的每個元素成為一個輸入埠（`const` 的值由呼叫者綁定，見 `leafVal`）；
- `bin` 節點逐元素成為一個 DFG 節點；
- `matmul` 節點每個輸出元素成為「乘積鏈 + 加法鏈」；
- `relu` 逐元素以遮罩恆等式 `x &&& ((x >>> (w-1)) - 1)` 展開為三個節點（`relu_mask`）；
- `sum` 成為加法鏈（首項以 `x &&& x` 複製）。

元素訊號名稱為 `tName [a, i]`（節點 a 的第 i 個元素），matmul 的中間值為 `tName [a, idx, l, 0|1]`。

`dfgToRtlM`：多輸出版的 DFG → RTL（每個輸出埠為一個節點暫存器的組合別名）。
`dfgToRtlC`：再把常數（`const` 節點的元素、relu 用的移位常數）綁定為模組內部的組合常數（v3.2.0）。
-/

import LeanEDA.HLS.TensorIR
import LeanEDA.HLS.SchedRTL

namespace LeanEDA.HLS

/-- 由自然數串列產生訊號名稱：`[3, 7]` ↦ `"v_3_7"`。 -/
def tName (L : List Nat) : SigId :=
  String.ofList ('v' :: L.flatMap (fun n => '_' :: Nat.toDigits 10 n))

/-- 預設節點（`getD` 用）。 -/
def TNode.dflt {w : Nat} : TNode w := .input []

/-- matmul 第 idx 個輸出元素在加法鏈第 l 步的訊號（l = 0 時為第一個乘積）。 -/
def mmAcc (a idx l : Nat) : SigId :=
  if l = 0 then tName [a, idx, 0, 0] else tName [a, idx, l, 1]

/-- 節點 a 的第 i 個元素所在的訊號。 -/
def elName {w : Nat} (g : TGraph w) (shapes : List Shape) (a i : Nat) : SigId :=
  match g.nodes.getD a .dflt with
  | .matmul x _ =>
    match shapes.getD x [] with
    | [_, k] => mmAcc a i (k - 1)
    | _ => tName [a, i]
  | .sum x => tName [a, 0, (shapes.getD x []).numel - 1, 1]
  | _ => tName [a, i]

/-- relu 用的移位量常數訊號（值為 w - 1）。 -/
def kSh : SigId := "k_sh"

/-- relu 用的常數 1 訊號。 -/
def kOne : SigId := "k_one"

/-- 圖中是否含 relu 節點（決定是否需要 `kSh` / `kOne`）。 -/
def TGraph.hasRelu {w : Nat} (g : TGraph w) : Bool :=
  g.nodes.any fun n => match n with
    | .relu _ => true
    | _ => false

/-- 是否為葉節點（`input` / `const`，其元素由外部輸入埠提供）。 -/
def TNode.isLeaf {w : Nat} : TNode w → Bool
  | .input _ => true
  | .const _ _ => true
  | _ => false

/-- 葉節點的資料：`input` 取自 env，`const` 取自常數。 -/
def leafVal {w : Nat} (env : Nat → List (BitVec w)) (a : Nat) : TNode w → List (BitVec w)
  | .input _ => env a
  | .const _ d => d
  | _ => []

/-- matmul 輸出元素 idx 的乘加鏈節點（A 為 m×k、B 為 k×n）。 -/
def mmChain {w : Nat} (g : TGraph w) (shapes : List Shape) (a x y k n idx : Nat) : List DfgNode :=
  (List.range k).flatMap fun l =>
    { target := tName [a, idx, l, 0], op := .mul,
      lhs := elName g shapes x ((idx / n) * k + l), rhs := elName g shapes y (l * n + idx % n) } ::
    (if l = 0 then [] else
      [{ target := tName [a, idx, l, 1], op := .add,
         lhs := mmAcc a idx (l - 1), rhs := tName [a, idx, l, 0] }])

/-- 單一張量節點降階出的 DFG 節點。 -/
def lowerNode {w : Nat} (g : TGraph w) (shapes : List Shape) (a : Nat) : List DfgNode :=
  match g.nodes.getD a .dflt with
  | .bin op x y =>
    (List.range (shapes.getD a []).numel).map fun i =>
      { target := tName [a, i], op := op.toBinOp, lhs := elName g shapes x i, rhs := elName g shapes y i }
  | .matmul x y =>
    match shapes.getD x [], shapes.getD y [] with
    | [m, k], [_, n] => (List.range (m * n)).flatMap (mmChain g shapes a x y k n)
    | _, _ => []
  | .relu x =>
    (List.range (shapes.getD a []).numel).flatMap fun i =>
      [ { target := tName [a, i, 0, 1], op := .lshr, lhs := elName g shapes x i, rhs := kSh },
        { target := tName [a, i, 1, 1], op := .sub, lhs := tName [a, i, 0, 1], rhs := kOne },
        { target := tName [a, i], op := .and, lhs := elName g shapes x i, rhs := tName [a, i, 1, 1] } ]
  | .sum x =>
    (List.range (shapes.getD x []).numel).map fun l =>
      if l = 0 then { target := tName [a, 0, 0, 1], op := .and, lhs := elName g shapes x 0, rhs := elName g shapes x 0 }
      else { target := tName [a, 0, l, 1], op := .add, lhs := tName [a, 0, l - 1, 1], rhs := elName g shapes x l }
  | _ => []

/-- 葉節點 a 的輸入埠。 -/
def leafPorts {w : Nat} (g : TGraph w) (shapes : List Shape) (a : Nat) : List PortDecl :=
  if (g.nodes.getD a .dflt).isLeaf then
    (List.range (shapes.getD a []).numel).map fun i => { name := tName [a, i], width := w, dir := .input }
  else []

/-- relu 常數的埠（僅在圖含 relu 時出現）。 -/
def reluPorts {w : Nat} (g : TGraph w) : List PortDecl :=
  if g.hasRelu then [{ name := kSh, width := w, dir := .input }, { name := kOne, width := w, dir := .input }]
  else []

/-- 輸出別名：(輸出埠名稱, 來源訊號)。 -/
def outAliases {w : Nat} (g : TGraph w) (shapes : List Shape) : List (SigId × SigId) :=
  (List.range (shapes.getD g.output []).numel).map fun i => ("y_" ++ toString i, elName g shapes g.output i)

/-- 張量圖 → DFG（`output` 欄位只是佔位；多輸出見 `outAliases` 與 `dfgToRtlM`）。 -/
def lowerDf {w : Nat} (name : String) (g : TGraph w) (shapes : List Shape) : Dataflow where
  name := name
  inputs := (List.range g.nodes.length).flatMap (leafPorts g shapes) ++ reluPorts g
  output := { name := "y_0", width := w, dir := .output }
  nodes := (List.range g.nodes.length).flatMap (lowerNode g shapes)

/-! ## 多輸出 RTL -/

/-- DFG → RTL（多輸出）：節點暫存器 + 每個輸出埠一條組合別名。 -/
def dfgToRtlM (df : Dataflow) (outs : List (SigId × SigId)) (W : Nat) : RtlModule where
  name := df.name
  ports := df.inputs ++ outs.map (fun o => { name := o.1, width := W, dir := .output })
  combLogic := outs.map (fun o => { target := o.1, expr := .sig o.2 })
  regs := df.nodes.map (regOf W)

/--
DFG → RTL（多輸出、常數綁定）：`consts` 中的訊號不再是輸入埠，改由組合邏輯指定為常數；
其餘同 `dfgToRtlM`。
-/
def dfgToRtlC (df : Dataflow) (consts : List (SigId × BitVec W)) (outs : List (SigId × SigId)) : RtlModule where
  name := df.name
  ports := df.inputs.filter (fun p => !(consts.map Prod.fst).contains p.name) ++
    outs.map (fun o => { name := o.1, width := W, dir := .output })
  combLogic := consts.map (fun c => { target := c.1, expr := .const W c.2 }) ++
    outs.map (fun o => { target := o.1, expr := .sig o.2 })
  regs := df.nodes.map (regOf W)

/-- 要綁定的常數：`const` 節點的每個元素，以及（含 relu 時）`kSh = w - 1`、`kOne = 1`。 -/
def constTies {w : Nat} (g : TGraph w) (shapes : List Shape) : List (SigId × BitVec w) :=
  (List.range g.nodes.length).flatMap (fun a =>
    match g.nodes.getD a .dflt with
    | .const _ d => (List.range (shapes.getD a []).numel).map fun i => (tName [a, i], d.getD i 0#w)
    | _ => []) ++
  (if g.hasRelu then [(kSh, BitVec.ofNat w (w - 1)), (kOne, 1#w)] else [])

/-- 由已驗證的圖直接產生 RTL（驗證失敗時為空模組）。 -/
def tensorRtl {w : Nat} (name : String) (g : TGraph w) : RtlModule :=
  match g.validate with
  | .ok shapes => dfgToRtlC (lowerDf name g shapes) (constTies g shapes) (outAliases g shapes)
  | .error _ => { name := name }

/-! ## 語義規格與證明 -/

theorem inferShapesAux_spec {w : Nat} : ∀ (nodes : List (TNode w)) (i : Nat) (acc S : List Shape),
    inferShapesAux i acc nodes = .ok S →
    ∃ R, S = acc ++ R ∧ R.length = nodes.length ∧
      ∀ j (hj : j < nodes.length) (hR : j < R.length), nodes[j].refs.all (· < i + j) = true ∧
        nodes[j].shapeOf (acc ++ R.take j) (i + j) = .ok R[j]
  | [], i, acc, S, h => by
    simp only [inferShapesAux] at h
    cases h
    exact ⟨[], by simp, rfl, fun j hj _ => by simp at hj⟩
  | n :: rest, i, acc, S, h => by
    simp only [inferShapesAux] at h
    split at h
    · rename_i hall
      cases hs : n.shapeOf acc i with
      | error e => simp [hs] at h; cases h
      | ok s =>
        simp only [hs] at h
        obtain ⟨R', hS, hlen, hR'⟩ := inferShapesAux_spec rest (i + 1) (acc ++ [s]) S h
        refine ⟨s :: R', by simp [hS], by simp [hlen], ?_⟩
        intro j hj hR
        cases j with
        | zero => exact ⟨by simpa using hall, by simpa using hs⟩
        | succ j =>
          have hj' : j < rest.length := by simp at hj; omega
          obtain ⟨h1, h2⟩ := hR' j hj' (by simp at hR; omega)
          refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 j, List.take_succ_cons] using h2
    · cases h

theorem evalNodesAux_spec {w : Nat} (shapes : List Shape) (env : Nat → List (BitVec w)) :
    ∀ (nodes : List (TNode w)) (i : Nat) (acc : List (List (BitVec w))),
    ∃ R, evalNodesAux shapes env i acc nodes = acc ++ R ∧ R.length = nodes.length ∧
      ∀ j (hj : j < nodes.length) (hR : j < R.length),
        R[j] = nodes[j].evalWith shapes (acc ++ R.take j) env (i + j)
  | [], i, acc => ⟨[], by simp [evalNodesAux], rfl, fun j hj _ => by simp at hj⟩
  | n :: rest, i, acc => by
    obtain ⟨R', h1, hlen, hR'⟩ := evalNodesAux_spec shapes env rest (i + 1)
      (acc ++ [n.evalWith shapes acc env i])
    refine ⟨n.evalWith shapes acc env i :: R', by simp [evalNodesAux, h1], by simp [hlen], ?_⟩
    intro j hj hR
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < rest.length := by simp at hj; omega
      simpa [Nat.add_assoc, Nat.add_comm 1 j, List.take_succ_cons] using hR' j hj' (by simp at hR; omega)


theorem shapeOf_input {w : Nat} {shapes : List Shape} {i : Nat} {s0 s : Shape}
    (h : (TNode.input (w := w) s0).shapeOf shapes i = .ok s) : s = s0 := by
  simp [TNode.shapeOf] at h; cases h; rfl

theorem shapeOf_const {w : Nat} {shapes : List Shape} {i : Nat} {s0 s : Shape} {d : List (BitVec w)}
    (h : (TNode.const s0 d).shapeOf shapes i = .ok s) : s = s0 ∧ d.length = s0.numel := by
  simp only [TNode.shapeOf] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem shapeOf_bin {w : Nat} {shapes : List Shape} {i : Nat} {op : TOp} {a b : Nat} {s : Shape}
    (h : (TNode.bin (w := w) op a b).shapeOf shapes i = .ok s) :
    shapes.getD a [] = shapes.getD b [] ∧ s = shapes.getD a [] := by
  simp only [TNode.shapeOf] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem shapeOf_matmul {w : Nat} {shapes : List Shape} {i : Nat} {a b : Nat} {s : Shape}
    (h : (TNode.matmul (w := w) a b).shapeOf shapes i = .ok s) :
    ∃ m k n, shapes.getD a [] = [m, k] ∧ shapes.getD b [] = [k, n] ∧ 0 < k ∧ s = [m, n] := by
  simp only [TNode.shapeOf] at h
  split at h
  · rename_i m k k' n ha hb
    split at h
    · rename_i hk
      cases h
      exact ⟨m, k, n, ha, by rw [hb, hk.1], hk.2, rfl⟩
    · cases h
  · cases h

theorem shapeOf_relu {w : Nat} {shapes : List Shape} {i a : Nat} {s : Shape}
    (h : (TNode.relu (w := w) a).shapeOf shapes i = .ok s) : s = shapes.getD a [] := by
  simp [TNode.shapeOf] at h; cases h; rfl

theorem shapeOf_sum {w : Nat} {shapes : List Shape} {i a : Nat} {s : Shape}
    (h : (TNode.sum (w := w) a).shapeOf shapes i = .ok s) : s = [1] := by
  simp only [TNode.shapeOf] at h
  split at h
  · cases h; rfl
  · cases h

theorem take_getD {α : Type} (L : List α) (a x : Nat) (d : α) (h : x < a) :
    (L.take a).getD x d = L.getD x d := by
  simp [List.getD_eq_getElem?_getD, h]


theorem getD_node {w : Nat} (g : TGraph w) (a : Nat) (h : a < g.nodes.length) :
    g.nodes.getD a .dflt = g.nodes[a] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem validate_spec {w : Nat} (g : TGraph w) (S : List Shape) (h : g.validate = .ok S) :
    S.length = g.nodes.length ∧ g.output < g.nodes.length ∧
    ∀ a < g.nodes.length, (g.nodes.getD a .dflt).refs.all (· < a) = true ∧
      (g.nodes.getD a .dflt).shapeOf (S.take a) a = .ok (S.getD a []) := by
  simp only [TGraph.validate] at h
  cases hs : g.inferShapes with
  | error e => simp [hs] at h; cases h
  | ok S' =>
    simp only [hs] at h
    split at h
    · rename_i hout
      cases h
      obtain ⟨R, hR, hlen, hspec⟩ := inferShapesAux_spec g.nodes 0 [] _ hs
      simp at hR
      subst hR
      refine ⟨hlen, hout, fun a ha => ?_⟩
      obtain ⟨h1, h2⟩ := hspec a ha (by omega)
      rw [getD_node g a ha]
      simp only [Nat.zero_add, List.nil_append] at h1 h2
      refine ⟨h1, ?_⟩
      rw [h2]
      simp [List.getElem?_eq_getElem (show a < S.length by omega)]
    · cases h

theorem evalNodes_spec {w : Nat} (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w)) :
    (g.evalNodes S env).length = g.nodes.length ∧
    ∀ a < g.nodes.length, (g.evalNodes S env).getD a [] =
      (g.nodes.getD a .dflt).evalWith S ((g.evalNodes S env).take a) env a := by
  obtain ⟨R, h1, hlen, hspec⟩ := evalNodesAux_spec S env g.nodes 0 []
  have hV : g.evalNodes S env = R := by simpa [TGraph.evalNodes] using h1
  rw [hV]
  refine ⟨hlen, fun a ha => ?_⟩
  have := hspec a ha (by omega)
  simp only [Nat.zero_add, List.nil_append] at this
  rw [getD_node g a ha, ← this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < R.length by omega)]

/-- 輸入資料長度與宣告形狀一致。 -/
def EnvOk {w : Nat} (g : TGraph w) (env : Nat → List (BitVec w)) : Prop :=
  ∀ a s, g.nodes.getD a .dflt = .input s → (env a).length = s.numel

theorem evalNodes_length {w : Nat} (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (hv : g.validate = .ok S) (henv : EnvOk g env) :
    ∀ a < g.nodes.length, ((g.evalNodes S env).getD a []).length = (S.getD a []).numel := by
  obtain ⟨hSl, _, hS⟩ := validate_spec g S hv
  obtain ⟨hVl, hV⟩ := evalNodes_spec g S env
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    obtain ⟨hrefs, hsh⟩ := hS a ha
    rw [hV a ha]
    cases hn : g.nodes.getD a .dflt with
    | input s0 =>
      rw [hn] at hsh
      rw [shapeOf_input hsh]
      exact henv a s0 hn
    | const s0 d =>
      rw [hn] at hsh
      obtain ⟨h1, h2⟩ := shapeOf_const hsh
      rw [h1]; exact h2
    | bin op x y =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      obtain ⟨h1, h2⟩ := shapeOf_bin hsh
      rw [take_getD _ _ _ _ hrefs.1, take_getD _ _ _ _ hrefs.2] at h1
      rw [take_getD _ _ _ _ hrefs.1] at h2
      simp only [TNode.evalWith, List.length_zipWith]
      rw [take_getD _ _ _ _ hrefs.1, take_getD _ _ _ _ hrefs.2,
        ih x hrefs.1 (by omega), ih y hrefs.2 (by omega), h2, ← h1]
      simp
    | matmul x y =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      obtain ⟨m, k, n, hx, hy, hk, hs⟩ := shapeOf_matmul hsh
      rw [take_getD _ _ _ _ hrefs.1] at hx
      rw [take_getD _ _ _ _ hrefs.2] at hy
      simp only [TNode.evalWith, hx, hy, hs, matmulData]
      simp [Shape.numel]
    | relu x =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      have hs := shapeOf_relu hsh
      rw [take_getD _ _ _ _ hrefs] at hs
      simp only [TNode.evalWith, List.length_map]
      rw [take_getD _ _ _ _ hrefs, ih x hrefs (by omega), hs]
    | sum x =>
      rw [hn] at hsh
      rw [shapeOf_sum hsh]
      simp [TNode.evalWith, Shape.numel]


theorem zipWith_getD {α : Type} (f : α → α → α) (l1 l2 : List α) (i : Nat) (d : α)
    (h1 : i < l1.length) (h2 : i < l2.length) :
    (List.zipWith f l1 l2).getD i d = f (l1.getD i d) (l2.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

theorem eval_top (F : State) (op : TOp) (l r : SigId) (w : Nat) (u v : BitVec w)
    (hl : F l = some ⟨w, u⟩) (hr : F r = some ⟨w, v⟩) (t : SigId) :
    evalExpr F (nodeExpr { target := t, op := op.toBinOp, lhs := l, rhs := r }) =
      some ⟨w, op.apply u v⟩ := by
  cases op <;> simp [nodeExpr, evalExpr, hl, hr, TOp.toBinOp, TOp.apply]

theorem mem_lowerDf {w : Nat} (nm : String) (g : TGraph w) (S : List Shape) (a : Nat)
    (ha : a < g.nodes.length) (n : DfgNode) (hn : n ∈ lowerNode g S a) :
    n ∈ (lowerDf nm g S).nodes := by
  simp only [lowerDf, List.mem_flatMap, List.mem_range]
  exact ⟨a, ha, hn⟩

theorem mm_bounds (m k n idx l : Nat) (hidx : idx < m * n) (hl : l < k) :
    (idx / n) * k + l < m * k ∧ l * n + idx % n < k * n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hidx
    · exact h
  have hq : idx / n < m := (Nat.div_lt_iff_lt_mul hn).2 hidx
  have hr : idx % n < n := Nat.mod_lt _ hn
  constructor
  · have h1 : (idx / n) * k + l < (idx / n + 1) * k := by
      rw [Nat.succ_mul]; omega
    have h2 : (idx / n + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hq
    omega
  · have h1 : l * n + idx % n < (l + 1) * n := by
      rw [Nat.succ_mul]; omega
    have h2 : (l + 1) * n ≤ k * n := Nat.mul_le_mul_right _ hl
    omega

theorem foldl_range_succ {w : Nat} (f : Nat → BitVec w) (l : Nat) :
    (List.range (l + 1)).foldl (fun acc j => acc + f j) 0#w =
      (List.range l).foldl (fun acc j => acc + f j) 0#w + f l := by
  simp [List.range_succ, List.foldl_append]

theorem lshr_msb {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x >>> (w - 1) = if x.msb then 1#w else 0#w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have hx := x.isLt
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  by_cases h : 2 ^ (w - 1) ≤ x.toNat
  · simp only [h, decide_true, ite_true, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt h1]
    have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    apply Nat.le_antisymm
    · exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega) |> Nat.lt_succ_iff.1
    · exact (Nat.le_div_iff_mul_le hpos).2 (by omega)
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, Nat.zero_mod]
    exact Nat.div_eq_of_lt (by omega)

/-- relu 的遮罩恆等式：`x &&& ((x >>> (w-1)) - 1) = reluBV x`（對所有位寬成立）。 -/
theorem relu_mask {w : Nat} (x : BitVec w) :
    x &&& (x >>> (BitVec.ofNat w (w - 1)).toNat - 1#w) = reluBV x := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; exact Subsingleton.elim _ _
  · have ht : (BitVec.ofNat w (w - 1)).toNat = w - 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hw Nat.one_pos) (Nat.le_of_lt (Nat.lt_two_pow_self)))
    rw [ht, lshr_msb hw, reluBV]
    cases x.msb <;> simp [BitVec.neg_one_eq_allOnes]

theorem eval_bin (F : State) (op : BinOp) (l r t : SigId) (w : Nat) (u v : BitVec w)
    (hl : F l = some ⟨w, u⟩) (hr : F r = some ⟨w, v⟩) :
    evalExpr F (nodeExpr { target := t, op := op, lhs := l, rhs := r }) =
      evalExpr (fun k => if k = r then some ⟨w, v⟩ else some ⟨w, u⟩) (.bin op (.const w u) (.sig r)) := by
  simp [nodeExpr, evalExpr, hl, hr]

theorem hasRelu_of {w : Nat} (g : TGraph w) (a x : Nat) (ha : a < g.nodes.length)
    (hn : g.nodes.getD a .dflt = .relu x) : g.hasRelu = true := by
  simp only [TGraph.hasRelu, List.any_eq_true]
  refine ⟨g.nodes[a], List.getElem_mem ha, ?_⟩
  rw [← getD_node g a ha, hn]

theorem foldl_take_succ {w : Nat} (L : List (BitVec w)) (l : Nat) (hl : l < L.length) :
    (L.take (l + 1)).foldl (· + ·) 0#w = (L.take l).foldl (· + ·) 0#w + L.getD l 0#w := by
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hl]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

/-- 降階的語義正確性：最終狀態為降階 DFG 的不動點、葉節點值正確 ⇒ 每個元素訊號等於參考語義。 -/
theorem lower_sem {w : Nat} (nm : String) (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (hv : g.validate = .ok S) (henv : EnvOk g env)
    (F : State)
    (hfix : ∀ n ∈ (lowerDf nm g S).nodes, F n.target = evalExpr F (nodeExpr n))
    (hleaf : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (S.getD a []).numel, F (tName [a, i]) = some ⟨w, ((g.evalNodes S env).getD a []).getD i 0#w⟩)
    (hK : g.hasRelu = true → F kSh = some ⟨w, BitVec.ofNat w (w - 1)⟩ ∧ F kOne = some ⟨w, 1#w⟩) :
    ∀ a < g.nodes.length, ∀ i < (S.getD a []).numel,
      F (elName g S a i) = some ⟨w, ((g.evalNodes S env).getD a []).getD i 0#w⟩ := by
  obtain ⟨hSl, _, hS⟩ := validate_spec g S hv
  obtain ⟨hVl, hV⟩ := evalNodes_spec g S env
  have hlen := evalNodes_length g S env hv henv
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha i hi
    obtain ⟨hrefs, hsh⟩ := hS a ha
    cases hn : g.nodes.getD a .dflt with
    | input s0 =>
      have := hleaf a ha (by rw [hn]; rfl) i hi
      unfold elName; rw [hn]; exact this
    | const s0 d =>
      have := hleaf a ha (by rw [hn]; rfl) i hi
      unfold elName; rw [hn]; exact this
    | relu x =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      have hs := shapeOf_relu hsh
      rw [take_getD _ _ _ _ hrefs] at hs
      have hix : i < (S.getD x []).numel := by rw [← hs]; exact hi
      have ihx := ih x hrefs (by omega) i hix
      obtain ⟨hk1, hk2⟩ := hK (hasRelu_of g a x ha hn)
      have hmem : ∀ d ∈ ([⟨tName [a, i, 0, 1], .lshr, elName g S x i, kSh⟩,
          ⟨tName [a, i, 1, 1], .sub, tName [a, i, 0, 1], kOne⟩,
          ⟨tName [a, i], .and, elName g S x i, tName [a, i, 1, 1]⟩] : List DfgNode),
          d ∈ (lowerDf nm g S).nodes := by
        intro d hd
        apply mem_lowerDf nm g S a ha
        simp only [lowerNode, hn, List.mem_flatMap, List.mem_range]
        exact ⟨i, hi, hd⟩
      let u := ((g.evalNodes S env).getD x []).getD i 0#w
      have e1 : F (tName [a, i, 0, 1]) = some ⟨w, u >>> (BitVec.ofNat w (w - 1)).toNat⟩ := by
        rw [hfix ⟨tName [a, i, 0, 1], .lshr, elName g S x i, kSh⟩ (hmem _ (by simp))]
        simp [nodeExpr, evalExpr, ihx, hk1, u]
      have e2 : F (tName [a, i, 1, 1]) = some ⟨w, u >>> (BitVec.ofNat w (w - 1)).toNat - 1#w⟩ := by
        rw [hfix ⟨tName [a, i, 1, 1], .sub, tName [a, i, 0, 1], kOne⟩ (hmem _ (by simp))]
        simp [nodeExpr, evalExpr, e1, hk2]
      have e3 : F (tName [a, i]) = some ⟨w, u &&& (u >>> (BitVec.ofNat w (w - 1)).toNat - 1#w)⟩ := by
        rw [hfix ⟨tName [a, i], .and, elName g S x i, tName [a, i, 1, 1]⟩ (hmem _ (by simp))]
        simp [nodeExpr, evalExpr, ihx, e2, u]
      unfold elName; rw [hn]
      rw [e3, relu_mask, hV a ha, hn]
      simp only [TNode.evalWith]
      rw [take_getD _ _ _ _ hrefs]
      simp only [u, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases ((g.evalNodes S env)[x]?.getD [])[i]? <;> simp [reluBV]
    | sum x =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      have hs := shapeOf_sum hsh
      simp only [TNode.shapeOf] at hsh
      have hpos : 0 < (S.getD x []).numel := by
        rw [take_getD _ _ _ _ hrefs] at hsh
        split at hsh
        · assumption
        · cases hsh
      let L := (g.evalNodes S env).getD x []
      have hlx : L.length = (S.getD x []).numel := hlen x (by omega)
      have hchain : ∀ l < (S.getD x []).numel,
          F (tName [a, 0, l, 1]) = some ⟨w, (L.take (l + 1)).foldl (· + ·) 0#w⟩ := by
        intro l
        induction l with
        | zero =>
          intro hl
          have ih0 := ih x hrefs (by omega) 0 hl
          have hmem : (⟨tName [a, 0, 0, 1], .and, elName g S x 0, elName g S x 0⟩ : DfgNode) ∈ (lowerDf nm g S).nodes := by
            apply mem_lowerDf nm g S a ha
            simp only [lowerNode, hn, List.mem_map, List.mem_range]
            exact ⟨0, hl, by simp⟩
          have e := hfix _ hmem
          simp only [nodeExpr, evalExpr, ih0] at e
          simp at e
          rw [e, foldl_take_succ L 0 (by omega)]
          simp [L]
        | succ l ihl =>
          intro hl
          have ihp := ihl (by omega)
          have ihe := ih x hrefs (by omega) (l + 1) hl
          have hmem : (⟨tName [a, 0, l + 1, 1], .add, tName [a, 0, l, 1], elName g S x (l + 1)⟩ : DfgNode) ∈ (lowerDf nm g S).nodes := by
            apply mem_lowerDf nm g S a ha
            simp only [lowerNode, hn, List.mem_map, List.mem_range]
            exact ⟨l + 1, hl, by simp⟩
          have e := hfix _ hmem
          simp only [nodeExpr, evalExpr, ihp, ihe] at e
          simp at e
          rw [e, foldl_take_succ L (l + 1) (by omega)]
          simp [L, List.getD_eq_getElem?_getD]
      have hi0 : i = 0 := by rw [hs] at hi; simp [Shape.numel] at hi; omega
      subst hi0
      unfold elName; rw [hn]
      rw [hchain _ (by omega), Nat.sub_add_cancel hpos, ← hlx, List.take_length, hV a ha, hn]
      simp only [TNode.evalWith]
      rw [take_getD _ _ _ _ hrefs]
      simp [L]
    | bin op x y =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      obtain ⟨h1, h2⟩ := shapeOf_bin hsh
      rw [take_getD _ _ _ _ hrefs.1, take_getD _ _ _ _ hrefs.2] at h1
      rw [take_getD _ _ _ _ hrefs.1] at h2
      have hix : i < (S.getD x []).numel := by rw [← h2]; exact hi
      have hiy : i < (S.getD y []).numel := by rw [← h1, ← h2]; exact hi
      have ihx := ih x hrefs.1 (by omega) i hix
      have ihy := ih y hrefs.2 (by omega) i hiy
      have hmem : (⟨tName [a, i], op.toBinOp, elName g S x i, elName g S y i⟩ : DfgNode) ∈ (lowerDf nm g S).nodes := by
        apply mem_lowerDf nm g S a ha
        simp only [lowerNode, hn, List.mem_map, List.mem_range]
        exact ⟨i, hi, rfl⟩
      have hF := hfix _ hmem
      rw [eval_top F op _ _ w _ _ ihx ihy] at hF
      unfold elName; rw [hn]
      rw [hF, hV a ha, hn]
      simp only [TNode.evalWith]
      rw [take_getD _ _ _ _ hrefs.1, take_getD _ _ _ _ hrefs.2]
      have hlx := hlen x (by omega)
      have hly := hlen y (by omega)
      rw [zipWith_getD _ _ _ _ _ (by rw [hlx]; exact hix) (by rw [hly]; exact hiy)]
    | matmul x y =>
      rw [hn] at hsh hrefs
      simp [TNode.refs] at hrefs
      obtain ⟨m, k, n, hx, hy, hk, hs⟩ := shapeOf_matmul hsh
      rw [take_getD _ _ _ _ hrefs.1] at hx
      rw [take_getD _ _ _ _ hrefs.2] at hy
      have hi' : i < m * n := by rw [hs] at hi; simpa [Shape.numel] using hi
      let V := g.evalNodes S env
      let A : Nat → BitVec w := fun l => (V.getD x []).getD ((i / n) * k + l) 0#w
      let B : Nat → BitVec w := fun l => (V.getD y []).getD (l * n + i % n) 0#w
      have hprod : ∀ l < k, F (tName [a, i, l, 0]) = some ⟨w, A l * B l⟩ := by
        intro l hl
        obtain ⟨b1, b2⟩ := mm_bounds m k n i l hi' hl
        have ihx := ih x hrefs.1 (by omega) ((i / n) * k + l) (by rw [hx]; simpa [Shape.numel] using b1)
        have ihy := ih y hrefs.2 (by omega) (l * n + i % n) (by rw [hy]; simpa [Shape.numel] using b2)
        have hmem : (⟨tName [a, i, l, 0], .mul, elName g S x ((i / n) * k + l),
            elName g S y (l * n + i % n)⟩ : DfgNode)
            ∈ (lowerDf nm g S).nodes := by
          apply mem_lowerDf nm g S a ha
          simp only [lowerNode, hn, hx, hy, List.mem_flatMap, List.mem_range, mmChain]
          exact ⟨i, hi', l, hl, List.mem_cons_self ..⟩
        have hF := hfix _ hmem
        have he := eval_top F .mul _ _ w _ _ ihx ihy (tName [a, i, l, 0])
        simp only [TOp.toBinOp, TOp.apply] at he
        rw [he] at hF
        exact hF
      have hchain : ∀ l < k, F (mmAcc a i l) =
          some ⟨w, (List.range (l + 1)).foldl (fun acc j => acc + A j * B j) 0#w⟩ := by
        intro l
        induction l with
        | zero =>
          intro hl
          simp only [mmAcc, ↓reduceIte]
          rw [hprod 0 hl]
          simp
        | succ l ihl =>
          intro hl
          have hacc := ihl (by omega)
          have hp := hprod (l + 1) hl
          have hmem : (⟨tName [a, i, l + 1, 1], .add, mmAcc a i l, tName [a, i, l + 1, 0]⟩ : DfgNode)
              ∈ (lowerDf nm g S).nodes := by
            apply mem_lowerDf nm g S a ha
            simp only [lowerNode, hn, hx, hy, List.mem_flatMap, List.mem_range, mmChain]
            refine ⟨i, hi', l + 1, hl, ?_⟩
            simp
          have hF := hfix _ hmem
          have he := eval_top F .add _ _ w _ _ hacc hp (tName [a, i, l + 1, 1])
          simp only [TOp.toBinOp, TOp.apply] at he
          rw [he] at hF
          simp only [mmAcc, Nat.add_one_ne_zero, ↓reduceIte]
          rw [hF, foldl_range_succ (fun j => A j * B j) (l + 1)]
      have hfin := hchain (k - 1) (by omega)
      unfold elName; rw [hn]; simp only [hx]
      rw [hfin, hV a ha, hn]
      simp only [TNode.evalWith]
      rw [take_getD _ _ _ _ hrefs.1, take_getD _ _ _ _ hrefs.2, hx, hy]
      simp only [matmulData, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi', Option.map_some, Option.getD_some]
      rw [show k - 1 + 1 = k by omega]
      rfl

/-- 輸出別名的組合階段：每個輸出埠寫入來源訊號的值，其餘訊號不變。 -/
theorem combM (outs : List (SigId × SigId)) : ∀ (s : State),
    (∀ o ∈ outs, ∃ v, s o.2 = some v) →
    (∀ o ∈ outs, ∀ o' ∈ outs, o.2 ≠ o'.1) →
    (outs.map Prod.fst).Nodup →
    ∃ C, evalCombList s (outs.map (fun o => { target := o.1, expr := .sig o.2 })) = some C ∧
      (∀ k, k ∉ outs.map Prod.fst → C k = s k) ∧
      (∀ o ∈ outs, C o.1 = s o.2) := by
  induction outs with
  | nil => intro s _ _ _; exact ⟨s, rfl, fun _ _ => rfl, fun o ho => by cases ho⟩
  | cons o rest ih =>
    intro s hdef hsrc hnd
    obtain ⟨v, hv⟩ := hdef o (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have hdef' : ∀ q ∈ rest, ∃ u, setSig s o.1 v q.2 = some u := by
      intro q hq
      obtain ⟨u, hu⟩ := hdef q (List.mem_cons_of_mem _ hq)
      exact ⟨u, by rw [setSig_other _ _ _ _ (hsrc q (List.mem_cons_of_mem _ hq) o (List.mem_cons_self ..)), hu]⟩
    obtain ⟨C, hC, hoff, hon⟩ := ih (setSig s o.1 v) hdef'
      (fun q hq q' hq' => hsrc q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq')) hnd'.2
    refine ⟨C, ?_, ?_, ?_⟩
    · simp only [List.map_cons, evalCombList, evalExpr, hv]
      exact hC
    · intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [hoff k hk.2, setSig_other _ _ _ _ hk.1]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [hoff q.1 hnd'.1, setSig_self, hv]
      · rw [hon q hq, setSig_other _ _ _ _ (hsrc q (List.mem_cons_of_mem _ hq) o (List.mem_cons_self ..))]

/-- 多輸出版的單步保持性（對應 `step_ok`）。 -/
theorem stepM_ok (df : Dataflow) (outs : List (SigId × SigId)) (W : Nat) (I : State)
    (harith : ∀ m ∈ df.nodes, arithOp m.op = true)
    (hops : ∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∈ inputNames df ∨ x ∈ targetsOf df.nodes)
    (hIin : ∀ x ∈ inputNames df, ∃ v : BitVec W, I x = some ⟨W, v⟩)
    (hsrc : ∀ o ∈ outs, o.2 ∈ targetsOf df.nodes)
    (houtT : ∀ o ∈ outs, o.1 ∉ targetsOf df.nodes)
    (houtRead : ∀ m ∈ df.nodes, m.lhs ∉ outs.map Prod.fst ∧ m.rhs ∉ outs.map Prod.fst)
    (houtNd : (outs.map Prod.fst).Nodup)
    (hnodup : (targetsOf df.nodes).Nodup)
    (s : State) (hI : ∀ x ∈ inputNames df, s x = I x)
    (hG : ∀ m ∈ df.nodes, ∃ v : BitVec W, s m.target = some ⟨W, v⟩) :
    ∃ s', stepClock (dfgToRtlM df outs W) s false = some s' ∧
      (∀ m ∈ df.nodes, ∃ v : BitVec W, s' m.target = some ⟨W, v⟩ ∧
        evalExpr s (nodeExpr m) = some ⟨W, v⟩) ∧
      (∀ x, x ∉ targetsOf df.nodes → x ∉ outs.map Prod.fst → s' x = s x) ∧
      (∀ o ∈ outs, s' o.1 = s o.2) := by
  have hgood : ∀ x, (x ∈ inputNames df ∨ x ∈ targetsOf df.nodes) →
      ∃ v : BitVec W, s x = some ⟨W, v⟩ := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨v, hv⟩ := hIin x hx
      exact ⟨v, by rw [hI x hx, hv]⟩
    · have hx' : x ∈ df.nodes.map (fun y => y.target) := hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx'
      exact hG m hm
  have hW : ∀ m ∈ df.nodes, ∃ v : BitVec W, evalExpr s (nodeExpr m) = some ⟨W, v⟩ := by
    intro m hm
    exact arith_eval W s m (harith m hm)
      (hgood m.lhs (hops m hm m.lhs (Or.inl rfl)))
      (hgood m.rhs (hops m hm m.rhs (Or.inr rfl)))
  have hsrcNo : ∀ o ∈ outs, ∀ o' ∈ outs, o.2 ≠ o'.1 :=
    fun o ho o' ho' h => houtT o' ho' (h ▸ hsrc o ho)
  obtain ⟨C, hC, hoff, hon⟩ := combM outs s
    (fun o ho => by obtain ⟨v, hv⟩ := hgood o.2 (Or.inr (hsrc o ho)); exact ⟨_, hv⟩)
    hsrcNo houtNd
  have hstep : stepClock (dfgToRtlM df outs W) s false
      = updateRegs C false (df.nodes.map (regOf W)) C := by
    unfold stepClock
    simp only [dfgToRtlM]
    rw [hC]
    rfl
  have hreadC : ∀ m ∈ df.nodes, evalExpr C (nodeExpr m) = evalExpr s (nodeExpr m) := by
    intro m hm
    refine evalExpr_congr C s _ (fun k hk => ?_)
    rcases (sigsRead_nodeExpr m k).1 hk with h | h
    · rw [h]; exact hoff _ (houtRead m hm).1
    · rw [h]; exact hoff _ (houtRead m hm).2
  have hnext : ∀ r ∈ (df.nodes.map (regOf W)), ∃ v, nextRegVal C r false = some v := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
    obtain ⟨v, hv⟩ := hW m hm
    refine ⟨⟨W, v⟩, ?_⟩
    simp [nextRegVal, regOf, hreadC m hm, hv]
  obtain ⟨F, hF⟩ := updateRegs_exists C _ C hnext
  have hnd : ((df.nodes.map (regOf W)).map RegDecl.name).Nodup := by
    have : ((df.nodes.map (regOf W)).map RegDecl.name) = targetsOf df.nodes := by
      simp [targetsOf, regOf, List.map_map, Function.comp_def]
    rw [this]; exact hnodup
  have hregnames : ∀ x, x ∉ targetsOf df.nodes → ∀ r ∈ (df.nodes.map (regOf W)), r.name ≠ x := by
    intro x hx r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
    exact fun h => hx (h ▸ mem_targetsOf_of_mem hm)
  refine ⟨F, by rw [hstep]; exact hF, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨v, hv⟩ := hW m hm
    refine ⟨v, ?_, hv⟩
    have hget := updateRegs_get C _ C F (regOf W m) ⟨W, v⟩ hF hnd
      (List.mem_map_of_mem hm) (by simp [nextRegVal, regOf, hreadC m hm, hv])
    simpa [regOf] using hget
  · intro x hx hxo
    rw [updateRegs_other C _ C F x hF (fun r hr => hregnames x hx r hr), hoff x hxo]
  · intro o ho
    rw [updateRegs_other C _ C F o.1 hF (fun r hr => hregnames o.1 (houtT o ho) r hr), hon o ho]

/-- 多輸出 RTL 的逐週期軌跡。 -/
def dfgTraceM (df : Dataflow) (outs : List (SigId × SigId)) (W : Nat) (st0 : State) : Nat → Option State
  | 0 => some st0
  | t + 1 => do
    let s ← dfgTraceM df outs W st0 t
    stepClock (dfgToRtlM df outs W) s false

/--
多輸出流水化 RTL 精化定理（對應 `dfgRTL_refine`）：節點暫存器在 cycle(n) 之後等於順序語義 F 的值；
每個輸出埠在其來源的 cycle 之後一拍等於 F 的來源值。
-/
theorem dfgRTLM_refine (df : Dataflow) (outs : List (SigId × SigId)) (W : Nat) (I : State)
    (htu : topoUnique df.nodes = true)
    (harith : ∀ m ∈ df.nodes, arithOp m.op = true)
    (hops : ∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∈ inputNames df ∨ x ∈ targetsOf df.nodes)
    (hIin : ∀ x ∈ inputNames df, ∃ v : BitVec W, I x = some ⟨W, v⟩)
    (hin : ∀ x ∈ inputNames df, x ∉ targetsOf df.nodes ∧ x ∉ outs.map Prod.fst)
    (hsrc : ∀ o ∈ outs, o.2 ∈ targetsOf df.nodes)
    (houtT : ∀ o ∈ outs, o.1 ∉ targetsOf df.nodes)
    (houtRead : ∀ m ∈ df.nodes, m.lhs ∉ outs.map Prod.fst ∧ m.rhs ∉ outs.map Prod.fst)
    (houtNd : (outs.map Prod.fst).Nodup)
    (hnodup : (targetsOf df.nodes).Nodup) :
    ∃ F : State, dfgRun I df.nodes = some F ∧
      (∀ t, ∃ s, dfgTraceM df outs W (initState df W I) t = some s ∧ (∀ x ∈ inputNames df, s x = I x) ∧
        ∀ n ∈ df.nodes, cycleOf (asap df) n.target ≤ t → s n.target = F n.target) ∧
      (∀ t, ∃ s, dfgTraceM df outs W (initState df W I) (t + 1) = some s ∧
        ∀ o ∈ outs, cycleOf (asap df) o.2 ≤ t → s o.1 = F o.2) := by
  have hHI : ∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∉ targetsOf df.nodes →
      ∃ v : BitVec W, I x = some ⟨W, v⟩ := by
    intro m hm x hx hxn
    rcases hops m hm x hx with h | h
    · exact hIin x h
    · exact absurd h hxn
  obtain ⟨F, hFrun, _⟩ := dfgRun_good W df.nodes I htu harith hHI
  have hA : ∀ t, ∃ s, dfgTraceM df outs W (initState df W I) t = some s ∧
      (∀ x ∈ inputNames df, s x = I x) ∧
      (∀ m ∈ df.nodes, ∃ v : BitVec W, s m.target = some ⟨W, v⟩) ∧
      (∀ m ∈ df.nodes, cycleOf (asap df) m.target ≤ t → s m.target = F m.target) := by
    intro t
    induction t with
    | zero =>
      refine ⟨initState df W I, rfl, ?_, ?_, ?_⟩
      · intro x hx
        simp [initState, (hin x hx).1]
      · intro m hm
        exact ⟨0#W, by simp [initState, mem_targetsOf_of_mem hm]⟩
      · intro m hm hc
        have := asap_cycle_ge1 df htu m hm
        omega
    | succ t ih =>
      obtain ⟨s, hs, hinS, hGS, hfixS⟩ := ih
      obtain ⟨s', h1, h2, h3, _⟩ :=
        stepM_ok df outs W I harith hops hIin hsrc houtT houtRead houtNd hnodup s hinS hGS
      refine ⟨s', ?_, ?_, ?_, ?_⟩
      · simp only [dfgTraceM, hs]
        exact h1
      · intro x hx
        rw [h3 x (hin x hx).1 (hin x hx).2, hinS x hx]
      · intro m hm
        obtain ⟨v, hv, _⟩ := h2 m hm
        exact ⟨v, hv⟩
      · intro m hm hc
        obtain ⟨v, hv, hev⟩ := h2 m hm
        have hop : ∀ k, (k = m.lhs ∨ k = m.rhs) → s k = F k := by
          intro k hk
          rcases hops m hm k hk with hIn | hTg
          · rw [hinS k hIn, dfgRun_other df.nodes I F k hFrun
              (fun q hq hqt => (hin k hIn).1 (hqt ▸ mem_targetsOf_of_mem hq))]
          · have hTg' : k ∈ df.nodes.map (fun y => y.target) := hTg
            obtain ⟨q, hq, hqT⟩ := List.mem_map.1 hTg'
            have hlt := asap_order df htu m hm
            have hkc : cycleOf (asap df) k < cycleOf (asap df) m.target := by
              rcases hk with rfl | rfl
              · exact hlt.1
              · exact hlt.2
            have hqc : cycleOf (asap df) q.target ≤ t := by
              rw [hqT]; omega
            have := hfixS q hq hqc
            rw [hqT] at this
            exact this
        rw [hv, dfgRun_fixed df.nodes I F htu hFrun m hm, ← hev]
        exact evalExpr_congr s F _ (fun k hk => hop k ((sigsRead_nodeExpr m k).1 hk))
  refine ⟨F, hFrun, fun t => ?_, fun t => ?_⟩
  · obtain ⟨s, hs, hinS, _, hf⟩ := hA t
    exact ⟨s, hs, hinS, hf⟩
  · obtain ⟨s, hs, hinS, hGS, hfixS⟩ := hA t
    obtain ⟨s', h1, _, _, h4⟩ :=
      stepM_ok df outs W I harith hops hIin hsrc houtT houtRead houtNd hnodup s hinS hGS
    refine ⟨s', ?_, ?_⟩
    · simp only [dfgTraceM, hs]
      exact h1
    · intro o ho hc
      have hsrc' : o.2 ∈ df.nodes.map (fun y => y.target) := hsrc o ho
      obtain ⟨m, hm, hmo⟩ := List.mem_map.1 hsrc'
      rw [h4 o ho, ← hmo]
      exact hfixS m hm (by rw [hmo]; exact hc)


/-! ## 端到端：張量圖 → RTL -/

/-- 降階結果的結構前提（皆可判定；對具體的圖以 `decide` 檢查）。 -/
def lowerChecks (df : Dataflow) (outs : List (SigId × SigId)) : Bool :=
  topoUnique df.nodes &&
  df.nodes.all (fun m => arithOp m.op) &&
  df.nodes.all (fun m => (decide (m.lhs ∈ inputNames df) || decide (m.lhs ∈ targetsOf df.nodes)) &&
    (decide (m.rhs ∈ inputNames df) || decide (m.rhs ∈ targetsOf df.nodes))) &&
  (inputNames df).all (fun x => decide (x ∉ targetsOf df.nodes) && decide (x ∉ outs.map Prod.fst)) &&
  outs.all (fun o => decide (o.2 ∈ targetsOf df.nodes) && decide (o.1 ∉ targetsOf df.nodes)) &&
  df.nodes.all (fun m => decide (m.lhs ∉ outs.map Prod.fst) && decide (m.rhs ∉ outs.map Prod.fst)) &&
  decide (outs.map Prod.fst).Nodup && decide (targetsOf df.nodes).Nodup

theorem lowerChecks_sound (df : Dataflow) (outs : List (SigId × SigId)) (h : lowerChecks df outs = true) :
    topoUnique df.nodes = true ∧
    (∀ m ∈ df.nodes, arithOp m.op = true) ∧
    (∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∈ inputNames df ∨ x ∈ targetsOf df.nodes) ∧
    (∀ x ∈ inputNames df, x ∉ targetsOf df.nodes ∧ x ∉ outs.map Prod.fst) ∧
    (∀ o ∈ outs, o.2 ∈ targetsOf df.nodes) ∧
    (∀ o ∈ outs, o.1 ∉ targetsOf df.nodes) ∧
    (∀ m ∈ df.nodes, m.lhs ∉ outs.map Prod.fst ∧ m.rhs ∉ outs.map Prod.fst) ∧
    (outs.map Prod.fst).Nodup ∧ (targetsOf df.nodes).Nodup := by
  simp only [lowerChecks, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, ?_, h4, fun o ho => (h5 o ho).1, fun o ho => (h5 o ho).2, h6, h7, h8⟩
  intro m hm x hx
  rcases hx with rfl | rfl
  · exact (h3 m hm).1
  · exact (h3 m hm).2

theorem mem_inputNames_lowerDf {w : Nat} (nm : String) (g : TGraph w) (S : List Shape) (x : SigId) :
    x ∈ inputNames (lowerDf nm g S) ↔ (∃ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true ∧
      ∃ i < (S.getD a []).numel, x = tName [a, i]) ∨ (g.hasRelu = true ∧ (x = kSh ∨ x = kOne)) := by
  simp only [inputNames, lowerDf, List.map_append, List.mem_append]
  apply or_congr
  · simp only [List.mem_map, List.mem_flatMap, List.mem_range, leafPorts]
    constructor
    · rintro ⟨p, ⟨a, ha, hp⟩, rfl⟩
      split at hp
      · rename_i hleaf
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact ⟨a, ha, hleaf, i, hi, rfl⟩
      · cases hp
    · rintro ⟨a, ha, hleaf, i, hi, rfl⟩
      refine ⟨{ name := tName [a, i], width := w, dir := .input }, ⟨a, ha, ?_⟩, rfl⟩
      simp only [hleaf, ite_true, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
  · unfold reluPorts
    split <;> simp_all

theorem leaf_val {w : Nat} (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (a : Nat) (ha : a < g.nodes.length) (hl : (g.nodes.getD a .dflt).isLeaf = true) :
    (g.evalNodes S env).getD a [] = leafVal env a (g.nodes.getD a .dflt) := by
  rw [(evalNodes_spec g S env).2 a ha]
  cases hn : g.nodes.getD a .dflt <;> rw [hn] at hl <;> simp_all [TNode.isLeaf, TNode.evalWith, leafVal]

/-! ## 常數綁定（dfgToRtlC） -/

theorem evalCombList_append (l1 l2 : List CombAssign) : ∀ s : State,
    evalCombList s (l1 ++ l2) = (evalCombList s l1).bind (fun s' => evalCombList s' l2) := by
  induction l1 with
  | nil => intro s; rfl
  | cons c rest ih =>
    intro s
    rw [List.cons_append, evalCombList.eq_2, evalCombList.eq_2]
    cases evalExpr s c.expr with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact ih (setSig s c.target v)

theorem setSig_same (s : State) (k : SigId) (v : Σ w : Nat, BitVec w) (h : s k = some v) :
    setSig s k v = s := by
  funext k'
  by_cases hk : k' = k
  · subst hk; rw [setSig_self, h]
  · rw [setSig_other _ _ _ _ hk]

theorem evalCombList_consts {W : Nat} (consts : List (SigId × BitVec W)) : ∀ s : State,
    (∀ c ∈ consts, s c.1 = some ⟨W, c.2⟩) →
    evalCombList s (consts.map (fun c => { target := c.1, expr := .const W c.2 })) = some s := by
  induction consts with
  | nil => intro s _; rfl
  | cons c rest ih =>
    intro s h
    simp only [List.map_cons, evalCombList, evalExpr]
    show evalCombList (setSig s c.1 ⟨W, c.2⟩) _ = some s
    rw [setSig_same s c.1 _ (h c (List.mem_cons_self ..))]
    exact ih s (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- 常數已在狀態中就位時，常數綁定版與多輸出版的單步相同。 -/
theorem stepC_eq (df : Dataflow) {W : Nat} (consts : List (SigId × BitVec W)) (outs : List (SigId × SigId))
    (s : State) (h : ∀ c ∈ consts, s c.1 = some ⟨W, c.2⟩) :
    stepClock (dfgToRtlC df consts outs) s false = stepClock (dfgToRtlM df outs W) s false := by
  unfold stepClock
  simp only [dfgToRtlC, dfgToRtlM]
  rw [evalCombList_append, evalCombList_consts consts s h]
  rfl

/-- 常數綁定版的逐週期軌跡。 -/
def dfgTraceC (df : Dataflow) {W : Nat} (consts : List (SigId × BitVec W)) (outs : List (SigId × SigId))
    (st0 : State) : Nat → Option State
  | 0 => some st0
  | t + 1 => do
    let s ← dfgTraceC df consts outs st0 t
    stepClock (dfgToRtlC df consts outs) s false

/-- 若多輸出版的軌跡保持輸入不變，且常數都是輸入並在 I 中取正確值，則兩條軌跡相同。 -/
theorem traceC_eq (df : Dataflow) {W : Nat} (consts : List (SigId × BitVec W)) (outs : List (SigId × SigId))
    (st0 I : State)
    (hM : ∀ t, ∃ s, dfgTraceM df outs W st0 t = some s ∧ ∀ x ∈ inputNames df, s x = I x)
    (hc : ∀ c ∈ consts, c.1 ∈ inputNames df ∧ I c.1 = some ⟨W, c.2⟩) :
    ∀ t, dfgTraceC df consts outs st0 t = dfgTraceM df outs W st0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨s, hs, hin⟩ := hM t
    simp only [dfgTraceC, dfgTraceM, ih, hs, Option.bind_some]
    exact stepC_eq df consts outs s (fun c hcm => by rw [hin c.1 (hc c hcm).1, (hc c hcm).2])

theorem mem_constTies {w : Nat} (g : TGraph w) (S : List Shape) (c : SigId × BitVec w)
    (hc : c ∈ constTies g S) :
    (∃ a < g.nodes.length, ∃ s0 d, g.nodes.getD a .dflt = .const s0 d ∧
      ∃ i < (S.getD a []).numel, c = (tName [a, i], d.getD i 0#w)) ∨
    (g.hasRelu = true ∧ (c = (kSh, BitVec.ofNat w (w - 1)) ∨ c = (kOne, 1#w))) := by
  simp only [constTies, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨a, ha, hm⟩ | hr
  · left
    split at hm
    · rename_i s0 d hn
      simp only [List.mem_map, List.mem_range] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      exact ⟨a, ha, s0, d, hn, i, hi, rfl⟩
    · cases hm
  · right
    split at hr
    · rename_i h
      simp at hr
      exact ⟨h, hr⟩
    · cases hr

/--
張量圖 → RTL 的端到端精化定理（roadmap3.x v3.1.0 / v3.2.0）。

前提：圖通過驗證、輸入長度與形狀一致、降階結果通過結構檢查 `lowerChecks`；
初始狀態 I 為每個葉元素綁定其值（`const` 即常數資料），含 relu 時另綁定 `kSh = w-1`、`kOne = 1`。

結論：參考語義 `eval` 成功得到 out；`tensorRtl` 產生的 RTL（`dfgToRtlC`，常數在模組內部綁定）
在每個輸出元素的排程週期之後一拍，輸出埠 `y_i` 等於 out 的第 i 個元素。
-/
theorem tensorRTL_refine {w : Nat} (nm : String) (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (hv : g.validate = .ok S) (henv : EnvOk g env)
    (hchk : lowerChecks (lowerDf nm g S) (outAliases g S) = true)
    (I : State)
    (hI : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (S.getD a []).numel, I (tName [a, i]) = some ⟨w, (leafVal env a (g.nodes.getD a .dflt)).getD i 0#w⟩)
    (hK : g.hasRelu = true → I kSh = some ⟨w, BitVec.ofNat w (w - 1)⟩ ∧ I kOne = some ⟨w, 1#w⟩) :
    ∃ out, g.eval env = .ok out ∧
      ∀ t, ∃ s, dfgTraceC (lowerDf nm g S) (constTies g S) (outAliases g S)
          (initState (lowerDf nm g S) w I) (t + 1) = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf nm g S)) (elName g S g.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨w, out.getD i 0#w⟩ := by
  obtain ⟨htu, harith, hops, hin, hsrc, houtT, houtRead, houtNd, hnodup⟩ := lowerChecks_sound _ _ hchk
  have hIin : ∀ x ∈ inputNames (lowerDf nm g S), ∃ v : BitVec w, I x = some ⟨w, v⟩ := by
    intro x hx
    rcases (mem_inputNames_lowerDf nm g S x).1 hx with ⟨a, ha, hl, i, hi, rfl⟩ | ⟨hr, hx | hx⟩
    · exact ⟨_, hI a ha hl i hi⟩
    · subst hx; exact ⟨_, (hK hr).1⟩
    · subst hx; exact ⟨_, (hK hr).2⟩
  obtain ⟨F, hFrun, hregs, hout⟩ :=
    dfgRTLM_refine _ _ w I htu harith hops hIin hin hsrc houtT houtRead houtNd hnodup
  have hfix := dfgRun_fixed _ I F htu hFrun
  have hFin : ∀ x ∈ inputNames (lowerDf nm g S), F x = I x := fun x hx =>
    dfgRun_other _ I F _ hFrun (fun q hq hqt => (hin _ hx).1 (by rw [← hqt]; exact mem_targetsOf_of_mem hq))
  have hleaf : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (S.getD a []).numel, F (tName [a, i]) = some ⟨w, ((g.evalNodes S env).getD a []).getD i 0#w⟩ := by
    intro a ha hl i hi
    rw [hFin _ ((mem_inputNames_lowerDf nm g S _).2 (Or.inl ⟨a, ha, hl, i, hi, rfl⟩)),
      hI a ha hl i hi, leaf_val g S env a ha hl]
  have hKF : g.hasRelu = true → F kSh = some ⟨w, BitVec.ofNat w (w - 1)⟩ ∧ F kOne = some ⟨w, 1#w⟩ := by
    intro hr
    rw [hFin _ ((mem_inputNames_lowerDf nm g S _).2 (Or.inr ⟨hr, Or.inl rfl⟩)),
      hFin _ ((mem_inputNames_lowerDf nm g S _).2 (Or.inr ⟨hr, Or.inr rfl⟩))]
    exact hK hr
  have hsem := lower_sem nm g S env hv henv F hfix hleaf hKF
  obtain ⟨_, hout_lt, _⟩ := validate_spec g S hv
  have hlen := evalNodes_length g S env hv henv g.output hout_lt
  have hconst : ∀ c ∈ constTies g S, c.1 ∈ inputNames (lowerDf nm g S) ∧ I c.1 = some ⟨w, c.2⟩ := by
    intro c hc
    rcases mem_constTies g S c hc with ⟨a, ha, s0, d, hn, i, hi, rfl⟩ | ⟨hr, rfl | rfl⟩
    · have hl : (g.nodes.getD a .dflt).isLeaf = true := by rw [hn]; rfl
      refine ⟨(mem_inputNames_lowerDf nm g S _).2 (Or.inl ⟨a, ha, hl, i, hi, rfl⟩), ?_⟩
      rw [hI a ha hl i hi, hn]
      rfl
    · exact ⟨(mem_inputNames_lowerDf nm g S _).2 (Or.inr ⟨hr, Or.inl rfl⟩), (hK hr).1⟩
    · exact ⟨(mem_inputNames_lowerDf nm g S _).2 (Or.inr ⟨hr, Or.inr rfl⟩), (hK hr).2⟩
  have htr := traceC_eq (lowerDf nm g S) (constTies g S) (outAliases g S) (initState (lowerDf nm g S) w I) I
    (fun t => by obtain ⟨s, hs, hinS, _⟩ := hregs t; exact ⟨s, hs, hinS⟩) hconst
  refine ⟨(g.evalNodes S env).getD g.output [], by rw [TGraph.eval, hv]; rfl, fun t => ?_⟩
  obtain ⟨s, hs, hso⟩ := hout t
  refine ⟨s, by rw [htr]; exact hs, fun i hi hc => ?_⟩
  have hmem : ("y_" ++ toString i, elName g S g.output i) ∈ outAliases g S := by
    simp only [outAliases, List.mem_map, List.mem_range]
    exact ⟨i, by rw [← hlen]; exact hi, rfl⟩
  rw [hso _ hmem hc]
  exact hsem g.output hout_lt i (by rw [← hlen]; exact hi)

/-! ## 範例 -/

/-- 2×2 矩陣乘的形狀表。 -/
def tMatmul2Shapes : List Shape := [[2, 2], [2, 2], [2, 2]]

example : tMatmul2.validate = .ok tMatmul2Shapes := by rfl

/-- 1×2 · 2×2 再逐元素加 1×2（線性層，無 ReLU）。 -/
def tLin2 : TGraph 8 where
  nodes := [ .input [1, 2], .const [2, 2] [1#8, 2#8, 3#8, 4#8], .matmul 0 1,
             .const [1, 2] [0#8, 0xF0#8], .bin .add 2 3 ]
  output := 4

def tLin2Shapes : List Shape := [[1, 2], [2, 2], [1, 2], [1, 2], [1, 2]]

example : tLin2.validate = .ok tLin2Shapes := by rfl


example : lowerChecks (lowerDf "tmm2" tMatmul2 tMatmul2Shapes) (outAliases tMatmul2 tMatmul2Shapes) = true := by
  decide

example : lowerChecks (lowerDf "tlin2" tLin2 tLin2Shapes) (outAliases tLin2 tLin2Shapes) = true := by
  decide

/-- 2×2 矩陣乘的 RTL 精化（`tensorRTL_refine` 的實例）：每個輸出埠在排程後等於參考語義。 -/
theorem tmm2_refine (env : Nat → List (BitVec 8)) (henv : EnvOk tMatmul2 env) (I : State)
    (hI : ∀ a < tMatmul2.nodes.length, (tMatmul2.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (tMatmul2Shapes.getD a []).numel,
        I (tName [a, i]) = some ⟨8, (leafVal env a (tMatmul2.nodes.getD a .dflt)).getD i 0#8⟩) :
    ∃ out, tMatmul2.eval env = .ok out ∧
      ∀ t, ∃ s, dfgTraceC (lowerDf "tmm2" tMatmul2 tMatmul2Shapes) (constTies tMatmul2 tMatmul2Shapes)
          (outAliases tMatmul2 tMatmul2Shapes) (initState (lowerDf "tmm2" tMatmul2 tMatmul2Shapes) 8 I) (t + 1)
          = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf "tmm2" tMatmul2 tMatmul2Shapes))
            (elName tMatmul2 tMatmul2Shapes tMatmul2.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨8, out.getD i 0#8⟩ :=
  tensorRTL_refine "tmm2" tMatmul2 tMatmul2Shapes env rfl henv (by decide) I hI
    (fun h => absurd h (by decide))

/-- `relu(x·W + b)` 的形狀表。 -/
def tLinReluShapes : List Shape := [[1, 2], [2, 2], [1, 2], [1, 2], [1, 2], [1, 2]]

example : tLinRelu.validate = .ok tLinReluShapes := by rfl

example : lowerChecks (lowerDf "tlinrelu" tLinRelu tLinReluShapes) (outAliases tLinRelu tLinReluShapes) = true := by
  decide

/-- 加總範例：`sum(x ⊙ y)`（兩個長度 4 向量的點積）。 -/
def tDot4 : TGraph 8 where
  nodes := [ .input [4], .input [4], .bin .mul 0 1, .sum 2 ]
  output := 3

def tDot4Shapes : List Shape := [[4], [4], [4], [1]]

example : tDot4.validate = .ok tDot4Shapes := by rfl

example : lowerChecks (lowerDf "tdot4" tDot4 tDot4Shapes) (outAliases tDot4 tDot4Shapes) = true := by
  decide

/-- `relu(x·W + b)` 的 RTL 精化：W、b 與 relu 常數在模組內部綁定；I 只需綁定輸入 x 與這些常數。 -/
theorem tlinrelu_refine (env : Nat → List (BitVec 8)) (henv : EnvOk tLinRelu env) (I : State)
    (hI : ∀ a < tLinRelu.nodes.length, (tLinRelu.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (tLinReluShapes.getD a []).numel,
        I (tName [a, i]) = some ⟨8, (leafVal env a (tLinRelu.nodes.getD a .dflt)).getD i 0#8⟩)
    (hK : I kSh = some ⟨8, 7#8⟩ ∧ I kOne = some ⟨8, 1#8⟩) :
    ∃ out, tLinRelu.eval env = .ok out ∧
      ∀ t, ∃ s, dfgTraceC (lowerDf "tlinrelu" tLinRelu tLinReluShapes) (constTies tLinRelu tLinReluShapes)
          (outAliases tLinRelu tLinReluShapes) (initState (lowerDf "tlinrelu" tLinRelu tLinReluShapes) 8 I) (t + 1)
          = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf "tlinrelu" tLinRelu tLinReluShapes))
            (elName tLinRelu tLinReluShapes tLinRelu.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨8, out.getD i 0#8⟩ :=
  tensorRTL_refine "tlinrelu" tLinRelu tLinReluShapes env rfl henv (by decide) I hI (fun _ => hK)

-- 延遲：2×2 矩陣乘的輸出元素在第 2 拍排定（乘法 1 拍、加法 1 拍）。
example : (List.range 4).map (fun i => cycleOf (asap (lowerDf "tmm2" tMatmul2 tMatmul2Shapes))
    (elName tMatmul2 tMatmul2Shapes tMatmul2.output i)) = [2, 2, 2, 2] := by decide

end LeanEDA.HLS
