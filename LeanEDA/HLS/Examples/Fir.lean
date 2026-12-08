/-
LeanEDA / HLS — 範例：4-tap FIR（roadmap v1.1 §1.4）

乘法運算（BinOp.mul，v1.1 新增）解鎖 DSP 案例。
- `fir4`：組合 FIR，`fir4_refine` 精化定理（全輸入域）。
- `fir4Sched`：DFG → ASAP 排程（mul 在 cycle 1、add 樹在 cycle 2/3）
  → 排程後 lowering（stage-1 乘積落管線暫存器）→ 排程精化定理。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer
import LeanEDA.HLS.Schedule

namespace LeanEDA.HLS

/-! ## 純組合 FIR -/

/-- 數學規格：y = c0·x0 + c1·x1 + c2·x2 + c3·x3。 -/
def fir4Spec (c0 c1 c2 c3 x0 x1 x2 x3 : BitVec 8) : BitVec 8 :=
  c0 * x0 + c1 * x1 + (c2 * x2 + c3 * x3)

def fir4Y : CombExpr :=
  addE (addE (mulE (var "c0") (var "x0")) (mulE (var "c1") (var "x1")))
       (addE (mulE (var "c2") (var "x2")) (mulE (var "c3") (var "x3")))

def fir4 : RtlModule where
  name := "fir4"
  syncReset := true
  ports :=
    (["c0", "c1", "c2", "c3", "x0", "x1", "x2", "x3"].map
      (fun n => { name := n, width := 8, dir := .input }))
    ++ [ { name := "y", width := 8, dir := .output } ]
  combLogic := [ { target := "y", expr := fir4Y } ]

example : checkModule fir4 = none := by rfl

example : emitVeryl fir4 |>.isSome := by rfl

/-- 精化定理：IR 語義 == 數學規格（全輸入域，無需 case 分析）。 -/
theorem fir4_refine (st : State) (c0 c1 c2 c3 x0 x1 x2 x3 : BitVec 8)
    (h0 : st "c0" = some ⟨8, c0⟩) (h1 : st "c1" = some ⟨8, c1⟩)
    (h2 : st "c2" = some ⟨8, c2⟩) (h3 : st "c3" = some ⟨8, c3⟩)
    (h4 : st "x0" = some ⟨8, x0⟩) (h5 : st "x1" = some ⟨8, x1⟩)
    (h6 : st "x2" = some ⟨8, x2⟩) (h7 : st "x3" = some ⟨8, x3⟩) :
    evalExpr st fir4Y = some ⟨8, fir4Spec c0 c1 c2 c3 x0 x1 x2 x3⟩ := by
  hls_simp [fir4Y, mulE, addE, fir4Spec, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## DFG 與 ASAP 排程 -/

/-- FIR 資料流圖：4 乘法（cycle 1）→ 2 加法（cycle 2）→ 1 加法（cycle 3）。 -/
def fir4DFG : Dataflow where
  name := "fir4"
  inputs :=
    (["c0", "c1", "c2", "c3", "x0", "x1", "x2", "x3"].map
      (fun n => { name := n, width := 8, dir := .input }))
  output := { name := "y", width := 8, dir := .output }
  nodes := [
    { target := "m1", op := .mul, lhs := "c0", rhs := "x0" },
    { target := "m2", op := .mul, lhs := "c1", rhs := "x1" },
    { target := "m3", op := .mul, lhs := "c2", rhs := "x2" },
    { target := "m4", op := .mul, lhs := "c3", rhs := "x3" },
    { target := "a1", op := .add, lhs := "m1", rhs := "m2" },
    { target := "a2", op := .add, lhs := "m3", rhs := "m4" },
    { target := "y",  op := .add, lhs := "a1", rhs := "a2" }
  ]

/-- ASAP 結果：mul 在 cycle 1、加法樹在 cycle 2/3。 -/
example : asap fir4DFG =
    [("y", 3), ("a2", 2), ("a1", 2),
     ("m4", 1), ("m3", 1), ("m2", 1), ("m1", 1)] := by rfl

/-- 所有節點 cycle ≥ 1。 -/
example : (asap fir4DFG).all (fun p => p.2 ≥ 1) := asap_all_ge1 _

/-- 依賴序性質抽查：y > a1 > m1。 -/
example : ((asap fir4DFG).lookup "y").getD 0 > ((asap fir4DFG).lookup "a1").getD 0 ∧
          ((asap fir4DFG).lookup "a1").getD 0 > ((asap fir4DFG).lookup "m1").getD 0 := by
  decide

/-! ## 排程後 lowering（stage-1 乘積落管線暫存器） -/

/-- 依排程 lowering：cycle-1 乘積落暫存器，加法樹為組合輸出。 -/
def fir4Sched : RtlModule where
  name := "fir4_sched"
  syncReset := true
  ports := fir4DFG.inputs ++ [fir4DFG.output]
  combLogic := [
    { target := "y", expr :=
      addE (addE (var "m1_r") (var "m2_r")) (addE (var "m3_r") (var "m4_r")) }
  ]
  regs := [
    { name := "m1_r", width := 8, resetVal := 0#8, nextExpr := mulE (var "c0") (var "x0") },
    { name := "m2_r", width := 8, resetVal := 0#8, nextExpr := mulE (var "c1") (var "x1") },
    { name := "m3_r", width := 8, resetVal := 0#8, nextExpr := mulE (var "c2") (var "x2") },
    { name := "m4_r", width := 8, resetVal := 0#8, nextExpr := mulE (var "c3") (var "x3") }
  ]

example : checkModule fir4Sched = none := by rfl

example : emitVeryl fir4Sched |>.isSome := by rfl

/--
排程精化定理（兩步，常數輸入）：
- 第 1 拍後：stage-1 乘積落暫存器（mᵢ_r = cᵢ·xᵢ），y 為舊暫存器值的組合；
- 第 2 拍後：y == 資料流語義 fir4Spec。
-/
theorem fir4Sched_refine (st : State) (c0 c1 c2 c3 x0 x1 x2 x3 : BitVec 8)
    (t1 t2 t3 t4 : BitVec 8)
    (h0 : st "c0" = some ⟨8, c0⟩) (h1 : st "c1" = some ⟨8, c1⟩)
    (h2 : st "c2" = some ⟨8, c2⟩) (h3 : st "c3" = some ⟨8, c3⟩)
    (h4 : st "x0" = some ⟨8, x0⟩) (h5 : st "x1" = some ⟨8, x1⟩)
    (h6 : st "x2" = some ⟨8, x2⟩) (h7 : st "x3" = some ⟨8, x3⟩)
    (hm1 : st "m1_r" = some ⟨8, t1⟩) (hm2 : st "m2_r" = some ⟨8, t2⟩)
    (hm3 : st "m3_r" = some ⟨8, t3⟩) (hm4 : st "m4_r" = some ⟨8, t4⟩) :
    ∃ st', stepClock fir4Sched st false = some st' ∧
      st' "m1_r" = some ⟨8, c0 * x0⟩ ∧
      st' "m2_r" = some ⟨8, c1 * x1⟩ ∧
      st' "m3_r" = some ⟨8, c2 * x2⟩ ∧
      st' "m4_r" = some ⟨8, c3 * x3⟩ ∧
      ∃ st'', stepClock fir4Sched st' false = some st'' ∧
        st'' "m1_r" = some ⟨8, c0 * x0⟩ ∧
        st'' "m2_r" = some ⟨8, c1 * x1⟩ ∧
        st'' "m3_r" = some ⟨8, c2 * x2⟩ ∧
        st'' "m4_r" = some ⟨8, c3 * x3⟩ ∧
        st'' "y" = some ⟨8, fir4Spec c0 c1 c2 c3 x0 x1 x2 x3⟩ := by
  have hstep1 : stepClock fir4Sched st false =
      some (setSig (setSig (setSig (setSig (setSig st "y"
        ⟨8, t1 + t2 + (t3 + t4)⟩)
        "m1_r" ⟨8, c0 * x0⟩) "m2_r" ⟨8, c1 * x1⟩) "m3_r" ⟨8, c2 * x2⟩)
        "m4_r" ⟨8, c3 * x3⟩) := by
    hls_simp [fir4Sched, mulE, addE, h0, h1, h2, h3, h4, h5, h6, h7, hm1, hm2, hm3, hm4]
  refine ⟨setSig (setSig (setSig (setSig (setSig st "y"
      ⟨8, t1 + t2 + (t3 + t4)⟩)
      "m1_r" ⟨8, c0 * x0⟩) "m2_r" ⟨8, c1 * x1⟩) "m3_r" ⟨8, c2 * x2⟩)
      "m4_r" ⟨8, c3 * x3⟩, hstep1, rfl, rfl, rfl, rfl,
    setSig (setSig (setSig (setSig (setSig
      (setSig (setSig (setSig (setSig (setSig st "y"
        ⟨8, t1 + t2 + (t3 + t4)⟩)
        "m1_r" ⟨8, c0 * x0⟩) "m2_r" ⟨8, c1 * x1⟩) "m3_r" ⟨8, c2 * x2⟩)
        "m4_r" ⟨8, c3 * x3⟩)
      "y" ⟨8, fir4Spec c0 c1 c2 c3 x0 x1 x2 x3⟩)
      "m1_r" ⟨8, c0 * x0⟩) "m2_r" ⟨8, c1 * x1⟩) "m3_r" ⟨8, c2 * x2⟩)
      "m4_r" ⟨8, c3 * x3⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · hls_simp [fir4Sched, mulE, addE, fir4Spec, h0, h1, h2, h3, h4, h5, h6, h7]
  · simp [setSig]

end LeanEDA.HLS
