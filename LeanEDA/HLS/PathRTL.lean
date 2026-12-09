/-
LeanEDA / HLS — 組成資料路徑的 RTL（roadmap §2.8 Q8 的 RTL 部分）

路徑：深度 4 FIFO（`fifo4Rtl`）→ skid buffer（`skidRtl`），以握手相連。
組成方式：兩個元件的暫存器以訊號更名併入同一模組（同層級展開的手工版本）：
- FIFO 的 out_ready 更名為 `rdy_f`（= skid 的 in_ready = ¬sv）；
- skid 的 in_valid / in_d 更名為 `v_s` / `d_s`（= FIFO 的 out_valid / out_d = fv0 / fd0）；
- skid 的 out_ready 即路徑的 out_ready（外部）。

精化：`pathRtl_refine`——組成單步 == 抽象的 `cStep`（佇列內容與 skid 有效項目的對應）。
證明路線：更名保持求值（`evalExpr_rename`）→ 各元件的既有精化定理 → 暫存器次態逐一對應。
-/

import LeanEDA.HLS.CompOrder
import LeanEDA.HLS.Fifo4RTL
import LeanEDA.HLS.SkidRTL

namespace LeanEDA.HLS

/-- 運算式的訊號更名。 -/
def renameE (σ : SigId → SigId) : CombExpr → CombExpr
  | .const w v => .const w v
  | .sig id => .sig (σ id)
  | .mux c t f => .mux (renameE σ c) (renameE σ t) (renameE σ f)
  | .bin op l r => .bin op (renameE σ l) (renameE σ r)
  | .zext e w => .zext (renameE σ e) w
  | .trunc e w => .trunc (renameE σ e) w

/-- 單一暫存器（無致能）的更名。 -/
def renameReg (σ : SigId → SigId) (r : RegDecl) : RegDecl :=
  { r with nextExpr := renameE σ r.nextExpr }

/-- FIFO 的更名：out_ready ↦ rdy_f。 -/
def σF (k : SigId) : SigId := if k = "out_ready" then "rdy_f" else k

/-- skid 的更名：in_valid ↦ v_s、in_d ↦ d_s。 -/
def σS (k : SigId) : SigId := if k = "in_valid" then "v_s" else if k = "in_d" then "d_s" else k

/-- 更名保持求值：在更名後的狀態上求值 == 在原狀態上以 σ 讀取。 -/
theorem evalExpr_rename (σ : SigId → SigId) (st : State) :
    ∀ e : CombExpr, evalExpr st (renameE σ e) = evalExpr (fun k => st (σ k)) e
  | .const _ _ => rfl
  | .sig _ => rfl
  | .mux c t f => by
    simp only [renameE, evalExpr, evalExpr_rename σ st c, evalExpr_rename σ st t, evalExpr_rename σ st f]
  | .bin op l r => by
    simp only [renameE, evalExpr, evalExpr_rename σ st l, evalExpr_rename σ st r]
  | .zext e w => by
    simp only [renameE, evalExpr, evalExpr_rename σ st e]
  | .trunc e w => by
    simp only [renameE, evalExpr, evalExpr_rename σ st e]

/-- 路徑的組合（rdy_f、v_s、d_s 先於使用它們的 in_ready）。 -/
def pathComb : List CombAssign :=
  [ { target := "rdy_f", expr := .bin .xor (var "sv") (cst 1#1) },
    { target := "v_s", expr := var "fv0" },
    { target := "d_s", expr := var "fd0" },
    { target := "in_ready",
      expr := renameE σF (.bin .or (.bin .xor (var "fv3") (cst 1#1))
        (.bin .and (var "fv0") (var "out_ready"))) },
    { target := "out_valid", expr := var "mv" },
    { target := "out_d", expr := var "md" } ]

/-- 組成路徑的 RTL（寬度 w）：FIFO4 的暫存器（更名）、skid 的暫存器（更名）。 -/
def pathRtl (w : Nat) : RtlModule where
  name := "path4_skid"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := pathComb
  regs := ((List.range 4).map (fvReg w) ++ (List.range 4).map (fdReg w)).map (renameReg σF)
    ++ [mvReg, mdReg w, svReg, sdReg w].map (renameReg σS)

example : checkModule (pathRtl 8) = none := by decide

example : emitVeryl (pathRtl 8) |>.isSome := by rfl

/-! ## 暫存器更新的通用引理 -/

/-- 更新成功 ⇒ 每個暫存器的次態皆成功。 -/
theorem updateRegs_each_some (C : State) : ∀ (regs : List RegDecl) (acc F : State),
    updateRegs C false regs acc = some F → ∀ r ∈ regs, ∃ v, nextRegVal C r false = some v
  | [], _, _, _, r, hr => by cases hr
  | q :: rest, acc, F, h, r, hr => by
    simp only [updateRegs] at h
    cases hq : nextRegVal C q false with
    | none => simp [hq] at h
    | some vq =>
      rcases List.mem_cons.1 hr with rfl | hrest
      · exact ⟨vq, hq⟩
      · simp only [hq, Option.bind_some] at h
        exact updateRegs_each_some C rest _ F h r hrest

/-- 單步成功 ⇒ 各暫存器寫入其組合階段下的次態。 -/
theorem stepClock_regs_value (m : RtlModule) (s s' : State)
    (hnd : (m.regs.map RegDecl.name).Nodup) (h : stepClock m s false = some s') :
    ∃ Cm, evalCombList s m.combLogic = some Cm ∧
      ∀ r ∈ m.regs, s' r.name = nextRegVal Cm r false := by
  unfold stepClock at h
  cases hc : evalCombList s m.combLogic with
  | none => simp [hc] at h
  | some Cm =>
    simp only [hc, Option.bind_some] at h
    refine ⟨Cm, rfl, fun r hr => ?_⟩
    obtain ⟨v, hv⟩ := updateRegs_each_some Cm m.regs Cm s' h r hr
    rw [hv]
    exact updateRegs_get Cm m.regs Cm s' r v h hnd hr hv

/-- 次態只依賴 nextExpr 讀取的訊號（無致能）。 -/
theorem nextRegVal_congr (C C' : State) (r : RegDecl) (hen : r.enable = none)
    (h : ∀ k ∈ sigsRead r.nextExpr, C k = C' k) :
    nextRegVal C r false = nextRegVal C' r false := by
  unfold nextRegVal
  simp only [hen, Bool.false_eq_true, ite_false]
  rw [evalExpr_congr C C' r.nextExpr h]

/-- 更名後的暫存器次態 == 在更名後狀態上的次態。 -/
theorem nextRegVal_rename (σ : SigId → SigId) (C : State) (r : RegDecl) (hen : r.enable = none) :
    nextRegVal C (renameReg σ r) false = nextRegVal (fun k => C (σ k)) r false := by
  unfold nextRegVal renameReg
  simp only [hen, Bool.false_eq_true, ite_false]
  rw [evalExpr_rename]

/-! ## 不讀取組合輸出名稱的運算式 -/

/-- 訊號是否為組合輸出（in_ready / out_valid / out_d）。 -/
def isCombName (id : SigId) : Bool := id == "in_ready" || id == "out_valid" || id == "out_d"

/-- 運算式不讀取任何組合輸出名稱。 -/
def avoidsComb : CombExpr → Bool
  | .const _ _ => true
  | .sig id => !isCombName id
  | .mux c t f => avoidsComb c && avoidsComb t && avoidsComb f
  | .bin _ l r => avoidsComb l && avoidsComb r
  | .zext e _ => avoidsComb e
  | .trunc e _ => avoidsComb e

/-- 不讀組合輸出的運算式，在兩個於非組合名稱上一致的狀態上求值相同。 -/
theorem evalExpr_avoids (C C' : State) (hC : ∀ k, isCombName k = false → C k = C' k) :
    ∀ e : CombExpr, avoidsComb e = true → evalExpr C e = evalExpr C' e
  | .const _ _, _ => rfl
  | .sig id, h => by
    have hn : isCombName id = false := by simpa [avoidsComb] using h
    simp only [evalExpr]
    exact hC id hn
  | .mux c t f, h => by
    simp only [avoidsComb, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_avoids C C' hC c h.1.1, evalExpr_avoids C C' hC t h.1.2,
      evalExpr_avoids C C' hC f h.2]
  | .bin op l r, h => by
    simp only [avoidsComb, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_avoids C C' hC l h.1, evalExpr_avoids C C' hC r h.2]
  | .zext e w, h => by
    simp only [avoidsComb] at h
    simp only [evalExpr, evalExpr_avoids C C' hC e h]
  | .trunc e w, h => by
    simp only [avoidsComb] at h
    simp only [evalExpr, evalExpr_avoids C C' hC e h]

theorem isCombName_of_ne (x : SigId) (h1 : x ≠ "in_ready") (h2 : x ≠ "out_valid") (h3 : x ≠ "out_d") :
    isCombName x = false := by
  unfold isCombName
  simp [h1, h2, h3]

theorem fv_ne_comb (i : Nat) : fvName i ≠ "in_ready" ∧ fvName i ≠ "out_valid" ∧ fvName i ≠ "out_d" :=
  fvName_ne_io i

theorem isCombName_fvName (i : Nat) : isCombName (fvName i) = false :=
  isCombName_of_ne _ (fvName_ne_io i).1 (fvName_ne_io i).2.1 (fvName_ne_io i).2.2

theorem isCombName_fdName (i : Nat) : isCombName (fdName i) = false :=
  isCombName_of_ne _ (fdName_ne_io i).1 (fdName_ne_io i).2.1 (fdName_ne_io i).2.2

/-! ## FIFO4 暫存器不讀組合輸出 -/

theorem nc_out_ready : isCombName "out_ready" = false := by decide
theorem nc_in_valid : isCombName "in_valid" = false := by decide
theorem nc_in_d : isCombName "in_d" = false := by decide

theorem av_cst {w : Nat} (v : BitVec w) : avoidsComb (cst v) = true := rfl

theorem av_nxtE (i : Nat) (c : CombExpr) (hc : avoidsComb c = true) :
    avoidsComb (if i + 1 < 4 then var (fvName (i + 1)) else c) = true := by
  split
  · simp [avoidsComb, var, isCombName_fvName]
  · exact hc

theorem av_nxtD (i : Nat) (c : CombExpr) (hc : avoidsComb c = true) :
    avoidsComb (if i + 1 < 4 then var (fdName (i + 1)) else c) = true := by
  split
  · simp [avoidsComb, var, isCombName_fdName]
  · exact hc

theorem av_fv (i : Nat) : avoidsComb (var (fvName i)) = true := by
  simp [var, avoidsComb, isCombName_fvName]

theorem av_fd (i : Nat) : avoidsComb (var (fdName i)) = true := by
  simp [var, avoidsComb, isCombName_fdName]

theorem av_inv : avoidsComb (var "in_valid") = true := by
  simp [var, avoidsComb, nc_in_valid]

theorem av_ind : avoidsComb (var "in_d") = true := by
  simp [var, avoidsComb, nc_in_d]

theorem av_orr : avoidsComb (var "out_ready") = true := by
  simp [var, avoidsComb, nc_out_ready]

theorem av_c1 : avoidsComb (cst (1#1)) = true := rfl

theorem av_nxtFv1 (i : Nat) : avoidsComb (if i + 1 < 4 then var (fvName (i + 1)) else cst (0#1)) = true := by
  split
  · exact av_fv _
  · rfl

theorem av_nxtFdW (i w : Nat) : avoidsComb (if i + 1 < 4 then var (fdName (i + 1)) else cst (0#w)) = true := by
  split
  · exact av_fd _
  · rfl

theorem av_popE : avoidsComb popE = true := by
  unfold popE
  show (avoidsComb (var (fvName 0)) && avoidsComb (var "out_ready")) = true
  rw [av_fv, av_orr]; rfl

theorem av_bvE (w i : Nat) : avoidsComb (bvE w i) = true := by
  simp only [bvE, avoidsComb, Bool.and_eq_true, av_popE, av_nxtFv1, av_fv, av_c1, true_and, and_true]

theorem av_bdE (w i : Nat) : avoidsComb (bdE w i) = true := by
  simp only [bdE, muxE, avoidsComb, Bool.and_eq_true, av_popE, av_nxtFdW, av_fd, true_and, and_true]

theorem av_acceptE (w : Nat) : avoidsComb (acceptE w) = true := by
  simp only [acceptE, avoidsComb, Bool.and_eq_true, av_inv, av_bvE, av_c1, true_and, and_true]

theorem av_pushE (w i : Nat) : avoidsComb (pushE w i) = true := by
  unfold pushE
  split
  · simp only [avoidsComb, Bool.and_eq_true, av_acceptE, av_c1, av_bvE, true_and, and_true]
  · simp only [avoidsComb, Bool.and_eq_true, av_acceptE, av_c1, av_bvE, true_and, and_true]

theorem fvReg_avoids (w i : Nat) : avoidsComb (fvReg w i).nextExpr = true := by
  simp only [fvReg, avoidsComb, Bool.and_eq_true, Bool.or_eq_true, av_bvE, av_pushE, and_self, true_and, and_true, Bool.or_self]

theorem fdReg_avoids (w i : Nat) : avoidsComb (fdReg w i).nextExpr = true := by
  simp only [fdReg, muxE, avoidsComb, Bool.and_eq_true, av_pushE, av_bdE, av_ind, true_and, and_true]

end LeanEDA.HLS
