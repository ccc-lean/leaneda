/-
LeanEDA / HLS — 張量圖降階為純量資料流（roadmap3.x v3.1.0）

`lowerDf g shapes w`：把已驗證的 `TGraph w` 完全展開為 `Dataflow`：
- `input` / `const` 節點的每個元素成為一個輸入埠（`const` 的值由呼叫者綁定，見 `leafVal`）；
- `bin` 節點逐元素成為一個 DFG 節點；
- `matmul` 節點每個輸出元素成為「乘積鏈 + 加法鏈」。

元素訊號名稱為 `tName [a, i]`（節點 a 的第 i 個元素），matmul 的中間值為 `tName [a, idx, l, 0|1]`。

`dfgToRtlM`：多輸出版的 DFG → RTL（每個輸出埠為一個節點暫存器的組合別名）。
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
  | _ => tName [a, i]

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
  | _ => []

/-- 葉節點 a 的輸入埠。 -/
def leafPorts {w : Nat} (g : TGraph w) (shapes : List Shape) (a : Nat) : List PortDecl :=
  if (g.nodes.getD a .dflt).isLeaf then
    (List.range (shapes.getD a []).numel).map fun i => { name := tName [a, i], width := w, dir := .input }
  else []

/-- 輸出別名：(輸出埠名稱, 來源訊號)。 -/
def outAliases {w : Nat} (g : TGraph w) (shapes : List Shape) : List (SigId × SigId) :=
  (List.range (shapes.getD g.output []).numel).map fun i => ("y_" ++ toString i, elName g shapes g.output i)

/-- 張量圖 → DFG（`output` 欄位只是佔位；多輸出見 `outAliases` 與 `dfgToRtlM`）。 -/
def lowerDf {w : Nat} (name : String) (g : TGraph w) (shapes : List Shape) : Dataflow where
  name := name
  inputs := (List.range g.nodes.length).flatMap (leafPorts g shapes)
  output := { name := "y_0", width := w, dir := .output }
  nodes := (List.range g.nodes.length).flatMap (lowerNode g shapes)

/-! ## 多輸出 RTL -/

/-- DFG → RTL（多輸出）：節點暫存器 + 每個輸出埠一條組合別名。 -/
def dfgToRtlM (df : Dataflow) (outs : List (SigId × SigId)) (W : Nat) : RtlModule where
  name := df.name
  ports := df.inputs ++ outs.map (fun o => { name := o.1, width := W, dir := .output })
  combLogic := outs.map (fun o => { target := o.1, expr := .sig o.2 })
  regs := df.nodes.map (regOf W)

/-- 由已驗證的圖直接產生 RTL（驗證失敗時為空模組）。 -/
def tensorRtl {w : Nat} (name : String) (g : TGraph w) : RtlModule :=
  match g.validate with
  | .ok shapes => dfgToRtlM (lowerDf name g shapes) (outAliases g shapes) w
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


/-- v3.1 可降階的節點（`relu` / `sum` 於 v3.2 加入）。 -/
def TNode.lowerable {w : Nat} : TNode w → Bool
  | .relu _ => false
  | .sum _ => false
  | _ => true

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

/-- 降階的語義正確性：最終狀態為降階 DFG 的不動點、葉節點值正確 ⇒ 每個元素訊號等於參考語義。 -/
theorem lower_sem {w : Nat} (nm : String) (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (hv : g.validate = .ok S) (henv : EnvOk g env)
    (hsup : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).lowerable = true)
    (F : State)
    (hfix : ∀ n ∈ (lowerDf nm g S).nodes, F n.target = evalExpr F (nodeExpr n))
    (hleaf : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (S.getD a []).numel, F (tName [a, i]) = some ⟨w, ((g.evalNodes S env).getD a []).getD i 0#w⟩) :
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
    have hsupa := hsup a ha
    cases hn : g.nodes.getD a .dflt with
    | input s0 =>
      have := hleaf a ha (by rw [hn]; rfl) i hi
      unfold elName; rw [hn]; exact this
    | const s0 d =>
      have := hleaf a ha (by rw [hn]; rfl) i hi
      unfold elName; rw [hn]; exact this
    | relu x => rw [hn] at hsupa; simp [TNode.lowerable] at hsupa
    | sum x => rw [hn] at hsupa; simp [TNode.lowerable] at hsupa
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
      (∀ t, ∃ s, dfgTraceM df outs W (initState df W I) t = some s ∧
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
  · obtain ⟨s, hs, _, _, hf⟩ := hA t
    exact ⟨s, hs, hf⟩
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
    x ∈ inputNames (lowerDf nm g S) ↔ ∃ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true ∧
      ∃ i < (S.getD a []).numel, x = tName [a, i] := by
  simp only [inputNames, lowerDf, List.mem_map, List.mem_flatMap, List.mem_range, leafPorts]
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

theorem leaf_val {w : Nat} (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (a : Nat) (ha : a < g.nodes.length) (hl : (g.nodes.getD a .dflt).isLeaf = true) :
    (g.evalNodes S env).getD a [] = leafVal env a (g.nodes.getD a .dflt) := by
  rw [(evalNodes_spec g S env).2 a ha]
  cases hn : g.nodes.getD a .dflt <;> rw [hn] at hl <;> simp_all [TNode.isLeaf, TNode.evalWith, leafVal]

/--
張量圖 → RTL 的端到端精化定理（roadmap3.x v3.1.0）。

前提：圖通過驗證、輸入長度與形狀一致、節點皆可降階（v3.1：`input`/`const`/`bin`/`matmul`）、
降階結果通過結構檢查 `lowerChecks`；初始狀態 I 為每個葉元素綁定其值（`const` 即常數資料）。

結論：參考語義 `eval` 成功得到 out；RTL 在每個輸出元素的排程週期之後一拍，輸出埠 `y_i` 等於 out 的第 i 個元素。
-/
theorem tensorRTL_refine {w : Nat} (nm : String) (g : TGraph w) (S : List Shape) (env : Nat → List (BitVec w))
    (hv : g.validate = .ok S) (henv : EnvOk g env)
    (hsup : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).lowerable = true)
    (hchk : lowerChecks (lowerDf nm g S) (outAliases g S) = true)
    (I : State)
    (hI : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (S.getD a []).numel, I (tName [a, i]) = some ⟨w, (leafVal env a (g.nodes.getD a .dflt)).getD i 0#w⟩) :
    ∃ out, g.eval env = .ok out ∧
      ∀ t, ∃ s, dfgTraceM (lowerDf nm g S) (outAliases g S) w (initState (lowerDf nm g S) w I) (t + 1) = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf nm g S)) (elName g S g.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨w, out.getD i 0#w⟩ := by
  obtain ⟨htu, harith, hops, hin, hsrc, houtT, houtRead, houtNd, hnodup⟩ := lowerChecks_sound _ _ hchk
  have hIin : ∀ x ∈ inputNames (lowerDf nm g S), ∃ v : BitVec w, I x = some ⟨w, v⟩ := by
    intro x hx
    obtain ⟨a, ha, hl, i, hi, rfl⟩ := (mem_inputNames_lowerDf nm g S x).1 hx
    exact ⟨_, hI a ha hl i hi⟩
  obtain ⟨F, hFrun, _, hout⟩ :=
    dfgRTLM_refine _ _ w I htu harith hops hIin hin hsrc houtT houtRead houtNd hnodup
  have hfix := dfgRun_fixed _ I F htu hFrun
  have hleaf : ∀ a < g.nodes.length, (g.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (S.getD a []).numel, F (tName [a, i]) = some ⟨w, ((g.evalNodes S env).getD a []).getD i 0#w⟩ := by
    intro a ha hl i hi
    have hx : tName [a, i] ∈ inputNames (lowerDf nm g S) :=
      (mem_inputNames_lowerDf nm g S _).2 ⟨a, ha, hl, i, hi, rfl⟩
    rw [dfgRun_other _ I F _ hFrun (fun q hq hqt => (hin _ hx).1 (by rw [← hqt]; exact mem_targetsOf_of_mem hq)),
      hI a ha hl i hi, leaf_val g S env a ha hl]
  have hsem := lower_sem nm g S env hv henv hsup F hfix hleaf
  obtain ⟨_, hout_lt, _⟩ := validate_spec g S hv
  have hlen := evalNodes_length g S env hv henv g.output hout_lt
  refine ⟨(g.evalNodes S env).getD g.output [], by rw [TGraph.eval, hv]; rfl, fun t => ?_⟩
  obtain ⟨s, hs, hso⟩ := hout t
  refine ⟨s, hs, fun i hi hc => ?_⟩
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
      ∀ t, ∃ s, dfgTraceM (lowerDf "tmm2" tMatmul2 tMatmul2Shapes) (outAliases tMatmul2 tMatmul2Shapes) 8
          (initState (lowerDf "tmm2" tMatmul2 tMatmul2Shapes) 8 I) (t + 1) = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf "tmm2" tMatmul2 tMatmul2Shapes))
            (elName tMatmul2 tMatmul2Shapes tMatmul2.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨8, out.getD i 0#8⟩ :=
  tensorRTL_refine "tmm2" tMatmul2 tMatmul2Shapes env rfl henv (by decide) (by decide) I hI

/-- 線性層 `x·W + b` 的 RTL 精化（W、b 為常數，由 I 綁定）。 -/
theorem tlin2_refine (env : Nat → List (BitVec 8)) (henv : EnvOk tLin2 env) (I : State)
    (hI : ∀ a < tLin2.nodes.length, (tLin2.nodes.getD a .dflt).isLeaf = true →
      ∀ i < (tLin2Shapes.getD a []).numel,
        I (tName [a, i]) = some ⟨8, (leafVal env a (tLin2.nodes.getD a .dflt)).getD i 0#8⟩) :
    ∃ out, tLin2.eval env = .ok out ∧
      ∀ t, ∃ s, dfgTraceM (lowerDf "tlin2" tLin2 tLin2Shapes) (outAliases tLin2 tLin2Shapes) 8
          (initState (lowerDf "tlin2" tLin2 tLin2Shapes) 8 I) (t + 1) = some s ∧
        ∀ i < out.length, cycleOf (asap (lowerDf "tlin2" tLin2 tLin2Shapes))
            (elName tLin2 tLin2Shapes tLin2.output i) ≤ t →
          s ("y_" ++ toString i) = some ⟨8, out.getD i 0#8⟩ :=
  tensorRTL_refine "tlin2" tLin2 tLin2Shapes env rfl henv (by decide) (by decide) I hI

-- 延遲：2×2 矩陣乘的輸出元素在第 2 拍排定（乘法 1 拍、加法 1 拍）。
example : (List.range 4).map (fun i => cycleOf (asap (lowerDf "tmm2" tMatmul2 tMatmul2Shapes))
    (elName tMatmul2 tMatmul2Shapes tMatmul2.output i)) = [2, 2, 2, 2] := by decide

end LeanEDA.HLS
