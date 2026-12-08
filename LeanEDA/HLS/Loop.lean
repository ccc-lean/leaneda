/-
LeanEDA / HLS — 定界迴圈 IR（roadmap v1.2 §2.1）

`LoopState` / `loopStep` / `loopFold`：trip count 有界的迴圈語義
（acc 累積、cnt 計數、done 完成旗標）。
`loopFold_run`：n 步執行 == body 迭代 n 次（對任意 n ≤ total 成立，歸納證明）。
`loopAccRTL`：累加器迴圈（acc += x）的 RTL lowering + 單步精化定理。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer
import LeanEDA.HLS.Fsm

namespace LeanEDA.HLS

/-- 迴圈狀態：累積值、計數、完成旗標。 -/
structure LoopState (w : Nat) where
  acc  : BitVec w
  cnt  : Nat
  done : Bool

/-- 單步：未完成且 cnt < total 時執行 body 並計數；cnt 達標時標記完成。 -/
def loopStep {w : Nat} (body : BitVec w → BitVec w) (total : Nat) (s : LoopState w) :
    LoopState w :=
  if s.done then s
  else if s.cnt < total then
    { acc := body s.acc, cnt := s.cnt + 1, done := decide (s.cnt + 1 = total) }
  else
    { s with done := true }

/-- n 步執行。 -/
def loopFold {w : Nat} (body : BitVec w → BitVec w) (total : Nat) :
    Nat → LoopState w → LoopState w
  | 0, s => s
  | n + 1, s => loopFold body total n (loopStep body total s)

/-- body 迭代 n 次。 -/
def iterate {w : Nat} (body : BitVec w → BitVec w) : Nat → BitVec w → BitVec w
  | 0, a => a
  | n + 1, a => body (iterate body n a)

/-- 迭代交換引理：bodyⁿ(body a) == body(bodyⁿ(a))。 -/
theorem iterate_comm {w : Nat} (body : BitVec w → BitVec w) :
    ∀ (n : Nat) (a : BitVec w), iterate body n (body a) = body (iterate body n a) := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ k ih => intro a; rw [iterate, ih a, iterate]

/--
執行定理：初值 `a`、計數 `k`（done == decide (k = total)）下，
m 步（k + m ≤ total）後 acc == body 迭代 m 次、cnt == k + m、
done == decide (k + m = total)。歸納證明。
-/
theorem loopFold_gen {w : Nat} (body : BitVec w → BitVec w) (total : Nat) :
    ∀ (m : Nat) (a : BitVec w) (k : Nat), k + m ≤ total →
    loopFold body total m (LoopState.mk a k (decide (k = total))) =
      LoopState.mk (iterate body m a) (k + m) (decide (k + m = total)) := by
  intro m
  induction m with
  | zero => intro a k _; simp [loopFold, iterate]
  | succ m ih =>
    intro a k hle
    have hklt : k < total := by omega
    have hne : ¬(k = total) := by omega
    have hstep : loopStep body total (LoopState.mk a k (decide (k = total))) =
        LoopState.mk (body a) (k + 1) (decide (k + 1 = total)) := by
      simp [loopStep, decide_eq_true_eq, hklt, hne]
    rw [loopFold, hstep]
    have hrec := ih (body a) (k + 1) (by omega)
    rw [iterate_comm body m a] at hrec
    have hassoc : k + 1 + m = k + (m + 1) := by omega
    rw [hassoc] at hrec
    exact hrec

/--
執行定理（頂層形式）：初值 `init`、0 < total 下，n 步（n ≤ total）後
acc == body 迭代 n 次、cnt == n、done == decide (n = total)。
-/
theorem loopFold_run {w : Nat} (body : BitVec w → BitVec w) (total : Nat)
    (h0 : 0 < total) (init : BitVec w) (n : Nat) (hn : n ≤ total) :
    loopFold body total n (LoopState.mk init 0 (decide (0 = total))) =
      LoopState.mk (iterate body n init) n (decide (n = total)) := by
  have h := loopFold_gen body total n init 0 (by omega)
  simpa [h0] using h

/-! ## RTL lowering：累加器迴圈 -/

/-- 計數器遞增恆等式：ofNat w n + 1 == ofNat w (n + 1)。 -/
theorem ofNat_succ (w : Nat) (n : Nat) :
    BitVec.ofNat w n + BitVec.ofNat w 1 = BitVec.ofNat w (n + 1) := by
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ w' =>
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
/--
累加器迴圈（acc += x）的 RTL 實現：`total` 為編譯期常數、
`cw` 為計數器位寬（需 2^cw > total）。
-/
def loopAccRTL (w cw : Nat) (total : Nat) : RtlModule where
  name := "loop_acc"
  syncReset := true
  ports := [
    { name := "x", width := w, dir := .input },
    { name := "done", width := 1, dir := .output },
    { name := "acc_out", width := w, dir := .output }
  ]
  combLogic := [
    { target := "done", expr := var "done_r" },
    { target := "acc_out", expr := var "acc_r" }
  ]
  regs := [
    { name := "acc_r", width := w, resetVal := 0#w,
      nextExpr := addE (var "acc_r") (var "x"),
      enable := some (muxE (var "done_r") (cst 0#1)
        (ultE (var "cnt_r") (cst (BitVec.ofNat cw total)))) },
    { name := "cnt_r", width := cw, resetVal := 0#cw,
      nextExpr := addE (var "cnt_r") (cst 1#cw),
      enable := some (muxE (var "done_r") (cst 0#1)
        (ultE (var "cnt_r") (cst (BitVec.ofNat cw total)))) },
    { name := "done_r", width := 1, resetVal := 0#1,
      nextExpr := muxE (var "done_r") (cst 1#1)
        (eqE (addE (var "cnt_r") (cst 1#cw)) (cst (BitVec.ofNat cw total))) }
  ]

/-- 良構（以 8/4/10 為例）。 -/
example : checkModule (loopAccRTL 8 4 10) = none := by rfl

example : emitVeryl (loopAccRTL 8 4 10) |>.isSome := by rfl

/--
Lowering 單步精化：`loopAccRTL` 的單步行為 == `loopStep`（body = acc + x），
在「未完成且 cnt < total」的工作狀態下成立（以 BitVec ult 比較表示）。
`ofNat_succ`：計數器暫存器 cnt_r' = ofNat cw cnt + 1 == ofNat cw (cnt + 1)。
-/
theorem loopAccRTL_refine {w cw : Nat} (total : Nat) (acc : BitVec w) (x : BitVec w)
    (cnt : Nat) (st : State)
    (hacc : st "acc_r" = some ⟨w, acc⟩) (hx : st "x" = some ⟨w, x⟩)
    (hcnt : st "cnt_r" = some ⟨cw, BitVec.ofNat cw cnt⟩)
    (hdone : st "done_r" = some ⟨1, BitVec.ofBool false⟩)
    (hult : (BitVec.ofNat cw cnt).ult (BitVec.ofNat cw total) = true) :
    ∃ st', stepClock (loopAccRTL w cw total) st false = some st' ∧
      st' "acc_r" = some ⟨w, acc + x⟩ ∧
      st' "cnt_r" = some ⟨cw, BitVec.ofNat cw cnt + BitVec.ofNat cw 1⟩ ∧
      st' "done_r" = some ⟨1, BitVec.ofBool (BitVec.ofNat cw (cnt + 1) == BitVec.ofNat cw total)⟩ := by
  refine ⟨setSig (setSig (setSig (setSig (setSig st "done"
    ⟨1, BitVec.ofBool false⟩) "acc_out" ⟨w, acc⟩)
    "acc_r" ⟨w, acc + x⟩) "cnt_r" ⟨cw, BitVec.ofNat cw cnt + BitVec.ofNat cw 1⟩)
    "done_r" ⟨1, BitVec.ofBool (BitVec.ofNat cw (cnt + 1) == BitVec.ofNat cw total)⟩,
    ?_, ?_, ?_, ?_⟩
  · hls_simp [loopAccRTL, ofNat_succ, addE, ultE, eqE, hacc, hx, hcnt, hdone, hult,
      BitVec.ofBool, beq_iff_eq]
  · simp [setSig]
  · simp [setSig]
  · simp [setSig]

/-! ## 泛用 body 降階（roadmap v1.3+ §2.1）：body 為任意 CombExpr（讀 acc_r 與 x） -/

/-- 迴圈 RTL，累積器的下一值為任意組合運算式 `body`（讀 acc_r、x）。 -/
def loopBodyRTL (w cw : Nat) (total : Nat) (body : CombExpr) : RtlModule where
  name := "loop_body"
  syncReset := true
  ports := [
    { name := "x", width := w, dir := .input },
    { name := "done", width := 1, dir := .output },
    { name := "acc_out", width := w, dir := .output }
  ]
  combLogic := [
    { target := "done", expr := var "done_r" },
    { target := "acc_out", expr := var "acc_r" }
  ]
  regs := [
    { name := "acc_r", width := w, resetVal := 0#w,
      nextExpr := body,
      enable := some (muxE (var "done_r") (cst 0#1)
        (ultE (var "cnt_r") (cst (BitVec.ofNat cw total)))) },
    { name := "cnt_r", width := cw, resetVal := 0#cw,
      nextExpr := addE (var "cnt_r") (cst 1#cw),
      enable := some (muxE (var "done_r") (cst 0#1)
        (ultE (var "cnt_r") (cst (BitVec.ofNat cw total)))) },
    { name := "done_r", width := 1, resetVal := 0#1,
      nextExpr := muxE (var "done_r") (cst 1#1)
        (eqE (addE (var "cnt_r") (cst 1#cw)) (cst (BitVec.ofNat cw total))) }
  ]

/-- 累加器迴圈是泛用 body 的特例（body = acc_r + x）：暫存器定義式相同。 -/
theorem loopAccRTL_regs_eq (w cw total : Nat) :
    (loopAccRTL w cw total).regs = (loopBodyRTL w cw total (addE (var "acc_r") (var "x"))).regs := by
  rfl

/--
泛用 body 的單步精化：若 body 只讀 acc_r / x，且其值為語義函數 `f acc x`，
則單步後 acc_r == `f acc x`，cnt 與 done 的行為同 `loopAccRTL_refine`。
-/
theorem loopBodyRTL_refine {w cw : Nat} (total : Nat) (body : CombExpr)
    (f : BitVec w → BitVec w → BitVec w) (acc : BitVec w) (x : BitVec w) (cnt : Nat) (st : State)
    (hbs : ∀ k ∈ sigsRead body, k = "acc_r" ∨ k = "x")
    (hacc : st "acc_r" = some ⟨w, acc⟩) (hx : st "x" = some ⟨w, x⟩)
    (hbody : evalExpr st body = some ⟨w, f acc x⟩)
    (hcnt : st "cnt_r" = some ⟨cw, BitVec.ofNat cw cnt⟩)
    (hdone : st "done_r" = some ⟨1, BitVec.ofBool false⟩)
    (hult : (BitVec.ofNat cw cnt).ult (BitVec.ofNat cw total) = true) :
    ∃ st', stepClock (loopBodyRTL w cw total body) st false = some st' ∧
      st' "acc_r" = some ⟨w, f acc x⟩ ∧
      st' "cnt_r" = some ⟨cw, BitVec.ofNat cw cnt + BitVec.ofNat cw 1⟩ := by
  have hcong : evalExpr (setSig (setSig st "done" ⟨1, 0#1⟩) "acc_out" ⟨w, acc⟩) body
      = evalExpr st body := by
    refine evalExpr_congr _ _ body (fun k hk => ?_)
    rcases hbs k hk with rfl | rfl
    · rw [setSig_other _ _ _ _ (by decide), setSig_other _ _ _ _ (by decide)]
    · rw [setSig_other _ _ _ _ (by decide), setSig_other _ _ _ _ (by decide)]
  refine ⟨setSig (setSig (setSig (setSig (setSig st "done"
    ⟨1, BitVec.ofBool false⟩) "acc_out" ⟨w, acc⟩)
    "acc_r" ⟨w, f acc x⟩) "cnt_r" ⟨cw, BitVec.ofNat cw cnt + BitVec.ofNat cw 1⟩)
    "done_r" ⟨1, BitVec.ofBool (BitVec.ofNat cw (cnt + 1) == BitVec.ofNat cw total)⟩,
    ?_, ?_, ?_⟩
  · hls_simp [loopBodyRTL, ofNat_succ, addE, ultE, eqE, hacc, hx, hcnt, hdone, hult,
      BitVec.ofBool, beq_iff_eq, hcong, hbody]
  · simp [setSig]
  · simp [setSig]

end LeanEDA.HLS
