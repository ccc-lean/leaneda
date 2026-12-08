/-
LeanEDA / HLS — 深度 4 FIFO 的 RTL 降階與精化（roadmap §2.8 Q6，承接 §3.3；Q8 的 FIFO.ofDepth 4）

槽位表示：4 組 (fv_i, fd_i)，佇列內容靠前緊湊（fv_i → fv_{i-1}，由不變式保證）。
- 出列 pop = fv_0 ∧ out_ready：各槽改由右鄰遞補；
- 入列 accept = in_valid ∧ ¬(出列後第 3 槽仍有效)：寫入出列後的第一個空槽；
- in_ready = ¬fv_3 ∨ (fv_0 ∧ out_ready)（與 fifoNInReady 一致，因 fv_3 ⇔ 滿）。

精化：`fifo4Rtl_refine`，狀態對應 `FRel st q`（fv_i ⇔ i < |q|，fd_i == q[i]），
單步後的狀態對應 `fifoNStep 4 ... q`。
-/

import LeanEDA.HLS.FifoOrder
import LeanEDA.HLS.Fifo2RTL
import LeanEDA.HLS.SchedRTL

set_option maxHeartbeats 4000000

namespace LeanEDA.HLS

def fvName (i : Nat) : SigId := "fv" ++ toString i
def fdName (i : Nat) : SigId := "fd" ++ toString i

theorem fvName_inj {i j : Nat} (h : fvName i = fvName j) : i = j := by
  unfold fvName at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  exact Nat.repr_injective (String.toList_inj.1 (List.append_cancel_left h'))

theorem fdName_inj {i j : Nat} (h : fdName i = fdName j) : i = j := by
  unfold fdName at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  exact Nat.repr_injective (String.toList_inj.1 (List.append_cancel_left h'))

theorem fvName_ne_fdName (i j : Nat) : fvName i ≠ fdName j := by
  intro h
  have h' := congrArg (fun t => t.toList[1]?) h
  simp [fvName, fdName] at h'

/-- 出列條件。 -/
def popE : CombExpr := .bin .and (var (fvName 0)) (var "out_ready")

/-- 第 i 槽出列後的有效位（非 mux：僅 and/or/xor 運算）。 -/
def bvE (w : Nat) (i : Nat) : CombExpr :=
  let nxt := if i + 1 < 4 then var (fvName (i + 1)) else cst 0#1
  .bin .or (.bin .and popE nxt)
    (.bin .and (.bin .xor popE (cst 1#1)) (var (fvName i)))

/-- 第 i 槽出列後的資料（mux 僅出現在分支位置）。 -/
def bdE (w : Nat) (i : Nat) : CombExpr :=
  let nxt := if i + 1 < 4 then var (fdName (i + 1)) else cst 0#w
  muxE popE nxt (var (fdName i))

/-- 入列條件：in_valid 且出列後第 3 槽為空。 -/
def acceptE (w : Nat) : CombExpr :=
  .bin .and (var "in_valid") (.bin .xor (bvE w 3) (cst 1#1))

/-- 第 i 槽的寫入條件：接受，且出列後第 i 槽為空、第 i-1 槽為滿（或 i = 0）。 -/
def pushE (w : Nat) (i : Nat) : CombExpr :=
  let prevOk := if i = 0 then cst 1#1 else bvE w (i - 1)
  .bin .and (acceptE w) (.bin .and (.bin .xor (bvE w i) (cst 1#1)) prevOk)

/-- 第 i 槽的有效位暫存器。 -/
def fvReg (w i : Nat) : RegDecl :=
  { name := fvName i, width := 1, resetVal := 0#1, nextExpr := .bin .or (bvE w i) (pushE w i) }

/-- 第 i 槽的資料暫存器。 -/
def fdReg (w i : Nat) : RegDecl :=
  { name := fdName i, width := w, resetVal := 0#w, nextExpr := muxE (pushE w i) (var "in_d") (bdE w i) }

/-- 深度 4 FIFO 的 RTL（寬度 w）。 -/
def fifo4Rtl (w : Nat) : RtlModule where
  name := "fifo4"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := [
    { target := "in_ready",
      expr := .bin .or (.bin .xor (var (fvName 3)) (cst 1#1))
        (.bin .and (var (fvName 0)) (var "out_ready")) },
    { target := "out_valid", expr := var (fvName 0) },
    { target := "out_d",     expr := var (fdName 0) } ]
  regs := (List.range 4).map (fvReg w) ++ (List.range 4).map (fdReg w)

example : checkModule (fifo4Rtl 8) = none := by decide

example : emitVeryl (fifo4Rtl 8) |>.isSome := by rfl

/--
狀態對應：fv_i ⇔ i < |q|；fd_j == q[j]（j < |q|）；所有資料槽皆有定義（空槽的值任意）。
-/
def FRel (w : Nat) (st : State) (q : FifoN w) : Prop :=
  (∀ i < 4, st (fvName i) = some ⟨1, BitVec.ofBool (decide (i < q.length))⟩) ∧
  (∀ j < 4, ∃ v : (Σ w' : Nat, BitVec w'), st (fdName j) = some v ∧ v.1 = w) ∧
  (∀ j < q.length, st (fdName j) = some ⟨w, q.getD j (0#w)⟩)

/-- 單步的暫存器部分：若各暫存器的下一值皆成功，則單步成功，且各暫存器寫入其下一值。 -/
theorem step_regs_get (m : RtlModule) (st C : State) (hC : evalCombList st m.combLogic = some C)
    (hnd : (m.regs.map RegDecl.name).Nodup)
    (hex : ∀ r ∈ m.regs, (nextRegVal C r false).isSome = true) :
    ∃ F, stepClock m st false = some F ∧ ∀ r ∈ m.regs, F r.name = nextRegVal C r false := by
  have hex' : ∀ r ∈ m.regs, ∃ v, nextRegVal C r false = some v :=
    fun r hr => Option.isSome_iff_exists.1 (hex r hr)
  obtain ⟨F, hF⟩ := updateRegs_exists C m.regs C hex'
  refine ⟨F, ?_, ?_⟩
  · unfold stepClock
    rw [hC]
    exact hF
  · intro r hr
    obtain ⟨v, hv⟩ := hex' r hr
    rw [hv]
    exact updateRegs_get C m.regs C F r v hF hnd hr hv

theorem fvName_ne_io (i : Nat) : fvName i ≠ "in_ready" ∧ fvName i ≠ "out_valid" ∧ fvName i ≠ "out_d" := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := congrArg (fun t => t.toList[0]?) h <;> simp [fvName] at h'

theorem fdName_ne_io (i : Nat) : fdName i ≠ "in_ready" ∧ fdName i ≠ "out_valid" ∧ fdName i ≠ "out_d" := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := congrArg (fun t => t.toList[0]?) h <;> simp [fdName] at h'

/-- 無致能的暫存器：下一值寬度與暫存器一致（寬度檢查通過時）。 -/
theorem nextRegVal_width (C : State) (r : RegDecl) (v : Σ w' : Nat, BitVec w')
    (h : nextRegVal C r false = some v) (hen : r.enable = none) : v.1 = r.width := by
  unfold nextRegVal at h
  simp only [hen, Bool.false_eq_true, ite_false] at h
  cases hx : evalExpr C r.nextExpr with
  | none => simp [hx] at h
  | some x =>
    rw [hx] at h
    change (if (x.fst == r.width) = true then some (⟨x.fst, x.snd⟩ : Σ w' : Nat, BitVec w') else none)
      = some v at h
    by_cases hw : (x.fst == r.width) = true
    · rw [if_pos hw] at h
      cases h
      exact beq_iff_eq.1 hw
    · rw [if_neg hw] at h
      cases h

/-- 組合階段：輸出只寫 in_ready / out_valid / out_d，其餘訊號保持。 -/
theorem comb_fifo4 (w : Nat) (st : State)
    (hfv : ∀ i < 4, ∃ b : BitVec 1, st (fvName i) = some ⟨1, b⟩)
    (hfd : ∃ v : (Σ w' : Nat, BitVec w'), st (fdName 0) = some v)
    (hor : ∃ b : BitVec 1, st "out_ready" = some ⟨1, b⟩) :
    ∃ C, evalCombList st (fifo4Rtl w).combLogic = some C ∧
      ∀ k, k ≠ "in_ready" → k ≠ "out_valid" → k ≠ "out_d" → C k = st k := by
  obtain ⟨b0, hb0⟩ := hfv 0 (by omega)
  obtain ⟨b3, hb3⟩ := hfv 3 (by omega)
  obtain ⟨bo, hbo⟩ := hor
  obtain ⟨v0, hd0⟩ := hfd
  refine ⟨setSig (setSig (setSig st "in_ready" ⟨1, (b3 ^^^ 1#1) ||| (b0 &&& bo)⟩)
    "out_valid" ⟨1, b0⟩) "out_d" v0, ?_, ?_⟩
  · have n0 := fvName_ne_io 0
    have m0 := fdName_ne_io 0
    simp [fifo4Rtl, evalCombList, evalExpr, var, cst, bvE, hb0, hb3, hbo, hd0, setSig,
      n0.1, n0.2.1, n0.2.2, m0.1, m0.2.1, m0.2.2]
  · intro k h1 h2 h3
    simp [setSig, h1, h2, h3]

/-- 暫存器名稱互異。 -/
theorem fifo4_names_nodup (w : Nat) :
    ((fifo4Rtl w).regs.map RegDecl.name).Nodup := by
  have e : (fifo4Rtl w).regs.map RegDecl.name
      = (List.range 4).map fvName ++ (List.range 4).map fdName := by
    simp [fifo4Rtl, fvReg, fdReg, List.map_append, List.map_map, Function.comp_def]
  rw [e, List.nodup_append]
  refine ⟨List.Pairwise.map fvName (fun a b hab h => hab (fvName_inj h)) List.nodup_range,
    List.Pairwise.map fdName (fun a b hab h => hab (fdName_inj h)) List.nodup_range, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
  exact fvName_ne_fdName i k

/--
精化定理（roadmap §2.8 Q6）：狀態對應 `FRel st q`（|q| ≤ 4）時，單步 RTL 存在，且結果對應 `fifoNStep 4 ... q`。
-/
theorem fifo4Rtl_refine (w : Nat) (q : FifoN w) (hq : q.length ≤ 4) (st : State) (hR : FRel w st q)
    (iv : Bool) (din : BitVec w) (orr : Bool)
    (hiv : st "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : st "in_d" = some ⟨w, din⟩)
    (hor : st "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    ∃ st', stepClock (fifo4Rtl w) st false = some st' ∧ FRel w st' (fifoNStep 4 iv din orr q) := by
  obtain ⟨hfv, hfd, hfdq⟩ := hR
  have h4 : ∀ i, i < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi => by omega
  obtain ⟨d0, hd0, -⟩ := hfd 0 (by omega)
  obtain ⟨C, hC, hCk⟩ := comb_fifo4 w st (fun i hi => ⟨_, hfv i hi⟩) ⟨d0, hd0⟩ ⟨_, hor⟩
  have hnd := fifo4_names_nodup w
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, q⟩⟩⟩⟩⟩
  · -- 佇列長度 0
    have f0 := hfv 0 (by omega)
    have f1 := hfv 1 (by omega)
    have f2 := hfv 2 (by omega)
    have f3 := hfv 3 (by omega)
    obtain ⟨d0, g0⟩ := hfd 0 (by omega)
    obtain ⟨d1, g1⟩ := hfd 1 (by omega)
    obtain ⟨d2, g2⟩ := hfd 2 (by omega)
    obtain ⟨d3, g3⟩ := hfd 3 (by omega)
    have c_iv : C "in_valid" = st "in_valid" := hCk _ (by decide) (by decide) (by decide)
    have c_id : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
    have c_or : C "out_ready" = st "out_ready" := hCk _ (by decide) (by decide) (by decide)
    have c_fv0 : C (fvName 0) = st (fvName 0) := hCk _ (fvName_ne_io 0).1 (fvName_ne_io 0).2.1 (fvName_ne_io 0).2.2
    have c_fd0 : C (fdName 0) = st (fdName 0) := hCk _ (fdName_ne_io 0).1 (fdName_ne_io 0).2.1 (fdName_ne_io 0).2.2
    have c_fv1 : C (fvName 1) = st (fvName 1) := hCk _ (fvName_ne_io 1).1 (fvName_ne_io 1).2.1 (fvName_ne_io 1).2.2
    have c_fd1 : C (fdName 1) = st (fdName 1) := hCk _ (fdName_ne_io 1).1 (fdName_ne_io 1).2.1 (fdName_ne_io 1).2.2
    have c_fv2 : C (fvName 2) = st (fvName 2) := hCk _ (fvName_ne_io 2).1 (fvName_ne_io 2).2.1 (fvName_ne_io 2).2.2
    have c_fd2 : C (fdName 2) = st (fdName 2) := hCk _ (fdName_ne_io 2).1 (fdName_ne_io 2).2.1 (fdName_ne_io 2).2.2
    have c_fv3 : C (fvName 3) = st (fvName 3) := hCk _ (fvName_ne_io 3).1 (fvName_ne_io 3).2.1 (fvName_ne_io 3).2.2
    have c_fd3 : C (fdName 3) = st (fdName 3) := hCk _ (fdName_ne_io 3).1 (fdName_ne_io 3).2.1 (fdName_ne_io 3).2.2
    have hmemfv : ∀ i < 4, fvReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
    have hmemfd : ∀ i < 4, fdReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    obtain ⟨F, hS, hFr⟩ := step_regs_get (fifo4Rtl w) st C hC hnd (by
      intro r hr
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases h4 i hi with rfl | rfl | rfl | rfl <;>
        cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3])
    refine ⟨F, hS, ?_, ?_, ?_⟩
    · intro i hi
      rw [show F (fvName i) = nextRegVal C (fvReg w i) false from hFr _ (hmemfv i hi)]
      rcases h4 i hi with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
    · intro j hj
      have hs : (nextRegVal C (fdReg w j) false).isSome = true := by
        rcases h4 j hj with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨d, by rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj)]; exact hd,
        nextRegVal_width C _ _ hd (by rfl)⟩
    · intro j hj
      have hj4 : j < 4 := Nat.lt_of_lt_of_le hj (fifoN_capacity 4 iv din orr _ hq)
      rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj4)]
      rcases h4 j hj4 with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3] at hj ⊢
  · -- 佇列長度 1
    have f0 := hfv 0 (by omega)
    have f1 := hfv 1 (by omega)
    have f2 := hfv 2 (by omega)
    have f3 := hfv 3 (by omega)
    have g0 := hfdq 0 (by simp)
    obtain ⟨d1, g1⟩ := hfd 1 (by omega)
    obtain ⟨d2, g2⟩ := hfd 2 (by omega)
    obtain ⟨d3, g3⟩ := hfd 3 (by omega)
    have c_iv : C "in_valid" = st "in_valid" := hCk _ (by decide) (by decide) (by decide)
    have c_id : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
    have c_or : C "out_ready" = st "out_ready" := hCk _ (by decide) (by decide) (by decide)
    have c_fv0 : C (fvName 0) = st (fvName 0) := hCk _ (fvName_ne_io 0).1 (fvName_ne_io 0).2.1 (fvName_ne_io 0).2.2
    have c_fd0 : C (fdName 0) = st (fdName 0) := hCk _ (fdName_ne_io 0).1 (fdName_ne_io 0).2.1 (fdName_ne_io 0).2.2
    have c_fv1 : C (fvName 1) = st (fvName 1) := hCk _ (fvName_ne_io 1).1 (fvName_ne_io 1).2.1 (fvName_ne_io 1).2.2
    have c_fd1 : C (fdName 1) = st (fdName 1) := hCk _ (fdName_ne_io 1).1 (fdName_ne_io 1).2.1 (fdName_ne_io 1).2.2
    have c_fv2 : C (fvName 2) = st (fvName 2) := hCk _ (fvName_ne_io 2).1 (fvName_ne_io 2).2.1 (fvName_ne_io 2).2.2
    have c_fd2 : C (fdName 2) = st (fdName 2) := hCk _ (fdName_ne_io 2).1 (fdName_ne_io 2).2.1 (fdName_ne_io 2).2.2
    have c_fv3 : C (fvName 3) = st (fvName 3) := hCk _ (fvName_ne_io 3).1 (fvName_ne_io 3).2.1 (fvName_ne_io 3).2.2
    have c_fd3 : C (fdName 3) = st (fdName 3) := hCk _ (fdName_ne_io 3).1 (fdName_ne_io 3).2.1 (fdName_ne_io 3).2.2
    have hmemfv : ∀ i < 4, fvReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
    have hmemfd : ∀ i < 4, fdReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    obtain ⟨F, hS, hFr⟩ := step_regs_get (fifo4Rtl w) st C hC hnd (by
      intro r hr
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases h4 i hi with rfl | rfl | rfl | rfl <;>
        cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3])
    refine ⟨F, hS, ?_, ?_, ?_⟩
    · intro i hi
      rw [show F (fvName i) = nextRegVal C (fvReg w i) false from hFr _ (hmemfv i hi)]
      rcases h4 i hi with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
    · intro j hj
      have hs : (nextRegVal C (fdReg w j) false).isSome = true := by
        rcases h4 j hj with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨d, by rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj)]; exact hd,
        nextRegVal_width C _ _ hd (by rfl)⟩
    · intro j hj
      have hj4 : j < 4 := Nat.lt_of_lt_of_le hj (fifoN_capacity 4 iv din orr _ hq)
      rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj4)]
      rcases h4 j hj4 with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3] at hj ⊢
  · -- 佇列長度 2
    have f0 := hfv 0 (by omega)
    have f1 := hfv 1 (by omega)
    have f2 := hfv 2 (by omega)
    have f3 := hfv 3 (by omega)
    have g0 := hfdq 0 (by simp)
    have g1 := hfdq 1 (by simp)
    obtain ⟨d2, g2⟩ := hfd 2 (by omega)
    obtain ⟨d3, g3⟩ := hfd 3 (by omega)
    have c_iv : C "in_valid" = st "in_valid" := hCk _ (by decide) (by decide) (by decide)
    have c_id : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
    have c_or : C "out_ready" = st "out_ready" := hCk _ (by decide) (by decide) (by decide)
    have c_fv0 : C (fvName 0) = st (fvName 0) := hCk _ (fvName_ne_io 0).1 (fvName_ne_io 0).2.1 (fvName_ne_io 0).2.2
    have c_fd0 : C (fdName 0) = st (fdName 0) := hCk _ (fdName_ne_io 0).1 (fdName_ne_io 0).2.1 (fdName_ne_io 0).2.2
    have c_fv1 : C (fvName 1) = st (fvName 1) := hCk _ (fvName_ne_io 1).1 (fvName_ne_io 1).2.1 (fvName_ne_io 1).2.2
    have c_fd1 : C (fdName 1) = st (fdName 1) := hCk _ (fdName_ne_io 1).1 (fdName_ne_io 1).2.1 (fdName_ne_io 1).2.2
    have c_fv2 : C (fvName 2) = st (fvName 2) := hCk _ (fvName_ne_io 2).1 (fvName_ne_io 2).2.1 (fvName_ne_io 2).2.2
    have c_fd2 : C (fdName 2) = st (fdName 2) := hCk _ (fdName_ne_io 2).1 (fdName_ne_io 2).2.1 (fdName_ne_io 2).2.2
    have c_fv3 : C (fvName 3) = st (fvName 3) := hCk _ (fvName_ne_io 3).1 (fvName_ne_io 3).2.1 (fvName_ne_io 3).2.2
    have c_fd3 : C (fdName 3) = st (fdName 3) := hCk _ (fdName_ne_io 3).1 (fdName_ne_io 3).2.1 (fdName_ne_io 3).2.2
    have hmemfv : ∀ i < 4, fvReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
    have hmemfd : ∀ i < 4, fdReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    obtain ⟨F, hS, hFr⟩ := step_regs_get (fifo4Rtl w) st C hC hnd (by
      intro r hr
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases h4 i hi with rfl | rfl | rfl | rfl <;>
        cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3])
    refine ⟨F, hS, ?_, ?_, ?_⟩
    · intro i hi
      rw [show F (fvName i) = nextRegVal C (fvReg w i) false from hFr _ (hmemfv i hi)]
      rcases h4 i hi with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
    · intro j hj
      have hs : (nextRegVal C (fdReg w j) false).isSome = true := by
        rcases h4 j hj with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨d, by rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj)]; exact hd,
        nextRegVal_width C _ _ hd (by rfl)⟩
    · intro j hj
      have hj4 : j < 4 := Nat.lt_of_lt_of_le hj (fifoN_capacity 4 iv din orr _ hq)
      rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj4)]
      rcases h4 j hj4 with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3] at hj ⊢
  · -- 佇列長度 3
    have f0 := hfv 0 (by omega)
    have f1 := hfv 1 (by omega)
    have f2 := hfv 2 (by omega)
    have f3 := hfv 3 (by omega)
    have g0 := hfdq 0 (by simp)
    have g1 := hfdq 1 (by simp)
    have g2 := hfdq 2 (by simp)
    obtain ⟨d3, g3⟩ := hfd 3 (by omega)
    have c_iv : C "in_valid" = st "in_valid" := hCk _ (by decide) (by decide) (by decide)
    have c_id : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
    have c_or : C "out_ready" = st "out_ready" := hCk _ (by decide) (by decide) (by decide)
    have c_fv0 : C (fvName 0) = st (fvName 0) := hCk _ (fvName_ne_io 0).1 (fvName_ne_io 0).2.1 (fvName_ne_io 0).2.2
    have c_fd0 : C (fdName 0) = st (fdName 0) := hCk _ (fdName_ne_io 0).1 (fdName_ne_io 0).2.1 (fdName_ne_io 0).2.2
    have c_fv1 : C (fvName 1) = st (fvName 1) := hCk _ (fvName_ne_io 1).1 (fvName_ne_io 1).2.1 (fvName_ne_io 1).2.2
    have c_fd1 : C (fdName 1) = st (fdName 1) := hCk _ (fdName_ne_io 1).1 (fdName_ne_io 1).2.1 (fdName_ne_io 1).2.2
    have c_fv2 : C (fvName 2) = st (fvName 2) := hCk _ (fvName_ne_io 2).1 (fvName_ne_io 2).2.1 (fvName_ne_io 2).2.2
    have c_fd2 : C (fdName 2) = st (fdName 2) := hCk _ (fdName_ne_io 2).1 (fdName_ne_io 2).2.1 (fdName_ne_io 2).2.2
    have c_fv3 : C (fvName 3) = st (fvName 3) := hCk _ (fvName_ne_io 3).1 (fvName_ne_io 3).2.1 (fvName_ne_io 3).2.2
    have c_fd3 : C (fdName 3) = st (fdName 3) := hCk _ (fdName_ne_io 3).1 (fdName_ne_io 3).2.1 (fdName_ne_io 3).2.2
    have hmemfv : ∀ i < 4, fvReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
    have hmemfd : ∀ i < 4, fdReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    obtain ⟨F, hS, hFr⟩ := step_regs_get (fifo4Rtl w) st C hC hnd (by
      intro r hr
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases h4 i hi with rfl | rfl | rfl | rfl <;>
        cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3])
    refine ⟨F, hS, ?_, ?_, ?_⟩
    · intro i hi
      rw [show F (fvName i) = nextRegVal C (fvReg w i) false from hFr _ (hmemfv i hi)]
      rcases h4 i hi with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
    · intro j hj
      have hs : (nextRegVal C (fdReg w j) false).isSome = true := by
        rcases h4 j hj with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨d, by rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj)]; exact hd,
        nextRegVal_width C _ _ hd (by rfl)⟩
    · intro j hj
      have hj4 : j < 4 := Nat.lt_of_lt_of_le hj (fifoN_capacity 4 iv din orr _ hq)
      rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj4)]
      rcases h4 j hj4 with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3] at hj ⊢
  · -- 佇列長度 4
    have f0 := hfv 0 (by omega)
    have f1 := hfv 1 (by omega)
    have f2 := hfv 2 (by omega)
    have f3 := hfv 3 (by omega)
    have g0 := hfdq 0 (by simp)
    have g1 := hfdq 1 (by simp)
    have g2 := hfdq 2 (by simp)
    have g3 := hfdq 3 (by simp)
    have c_iv : C "in_valid" = st "in_valid" := hCk _ (by decide) (by decide) (by decide)
    have c_id : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
    have c_or : C "out_ready" = st "out_ready" := hCk _ (by decide) (by decide) (by decide)
    have c_fv0 : C (fvName 0) = st (fvName 0) := hCk _ (fvName_ne_io 0).1 (fvName_ne_io 0).2.1 (fvName_ne_io 0).2.2
    have c_fd0 : C (fdName 0) = st (fdName 0) := hCk _ (fdName_ne_io 0).1 (fdName_ne_io 0).2.1 (fdName_ne_io 0).2.2
    have c_fv1 : C (fvName 1) = st (fvName 1) := hCk _ (fvName_ne_io 1).1 (fvName_ne_io 1).2.1 (fvName_ne_io 1).2.2
    have c_fd1 : C (fdName 1) = st (fdName 1) := hCk _ (fdName_ne_io 1).1 (fdName_ne_io 1).2.1 (fdName_ne_io 1).2.2
    have c_fv2 : C (fvName 2) = st (fvName 2) := hCk _ (fvName_ne_io 2).1 (fvName_ne_io 2).2.1 (fvName_ne_io 2).2.2
    have c_fd2 : C (fdName 2) = st (fdName 2) := hCk _ (fdName_ne_io 2).1 (fdName_ne_io 2).2.1 (fdName_ne_io 2).2.2
    have c_fv3 : C (fvName 3) = st (fvName 3) := hCk _ (fvName_ne_io 3).1 (fvName_ne_io 3).2.1 (fvName_ne_io 3).2.2
    have c_fd3 : C (fdName 3) = st (fdName 3) := hCk _ (fdName_ne_io 3).1 (fdName_ne_io 3).2.1 (fdName_ne_io 3).2.2
    have hmemfv : ∀ i < 4, fvReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
    have hmemfd : ∀ i < 4, fdReg w i ∈ (fifo4Rtl w).regs := fun i hi => by
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    obtain ⟨F, hS, hFr⟩ := step_regs_get (fifo4Rtl w) st C hC hnd (by
      intro r hr
      simp only [fifo4Rtl, List.mem_append, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases h4 i hi with rfl | rfl | rfl | rfl <;>
        cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3])
    refine ⟨F, hS, ?_, ?_, ?_⟩
    · intro i hi
      rw [show F (fvName i) = nextRegVal C (fvReg w i) false from hFr _ (hmemfv i hi)]
      rcases h4 i hi with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
    · intro j hj
      have hs : (nextRegVal C (fdReg w j) false).isSome = true := by
        rcases h4 j hj with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨d, by rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj)]; exact hd,
        nextRegVal_width C _ _ hd (by rfl)⟩
    · intro j hj
      have hj4 : j < 4 := Nat.lt_of_lt_of_le hj (fifoN_capacity 4 iv din orr _ hq)
      rw [show F (fdName j) = nextRegVal C (fdReg w j) false from hFr _ (hmemfd j hj4)]
      rcases h4 j hj4 with rfl | rfl | rfl | rfl <;> cases iv <;> cases orr <;> simp [fvReg, fdReg, fifoNStep, fifoNOut, fifoNAccepted, nextRegVal, evalExpr, muxE, pushE, bvE, bdE, acceptE, popE, var, cst, asBit, BitVec.ofBool, hiv, hdin, hor, c_iv, c_id, c_or, c_fv0, c_fv1, c_fv2, c_fv3, c_fd0, c_fd1, c_fd2, c_fd3, f0, f1, f2, f3, g0, g1, g2, g3] at hj ⊢
  · simp at hq

end LeanEDA.HLS
