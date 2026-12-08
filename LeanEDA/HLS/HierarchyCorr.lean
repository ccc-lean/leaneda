/-
LeanEDA / HLS — 層級扁平化的正確性（roadmap §2.7 P0-1b）

單一子實例的扁平化保持語義：扁平模組的單步 == 子模組在「重新命名後的狀態」上的單步。

設定：`W` 為只含一個實例的包裝模組（無自身組合與暫存器），`flat = addInst W inst child`。
狀態對應 `Rel inst F C`：扁平狀態 F 在子模組訊號 s 的重新命名處，與子模組狀態 C 相同。
假設 `hinj`：`renameSig inst` 為單射（連線與前綴不碰撞；由呼叫端保證）。

主定理 `addInst_stepClock_iff`：扁平單步成功 ⟺ 子模組單步成功，且結果在重新命名下一致。
-/

import LeanEDA.HLS.Hierarchy
import LeanEDA.HLS.Semantic

namespace LeanEDA.HLS

/-- 子模組視角的狀態：子訊號 s 取扁平狀態中 renameSig 後的值。 -/
def cstOf (inst : ModuleInst) (st : State) : State := fun s => st (renameSig inst s)

/-- 扁平狀態 F 與子模組狀態 C 的對應。 -/
def Rel (inst : ModuleInst) (F C : State) : Prop := ∀ s, F (renameSig inst s) = C s

/-- 組合賦值的重新命名（與 `addInst` 相同的映射）。 -/
def renA (inst : ModuleInst) (as : List CombAssign) : List CombAssign :=
  as.map (fun a => { target := renameSig inst a.target, expr := prefixExpr inst a.expr })

/-- 單一暫存器的重新命名（與 `addInst` 相同的映射）。 -/
def renReg (inst : ModuleInst) (r : RegDecl) : RegDecl :=
  { r with name := renameSig inst r.name,
           nextExpr := prefixExpr inst r.nextExpr,
           enable := r.enable.map (prefixExpr inst) }

/-- 暫存器串列的重新命名。 -/
def renR (inst : ModuleInst) (rs : List RegDecl) : List RegDecl := rs.map (renReg inst)

/-- 運算式在對應狀態下求值相同。 -/
theorem evalExpr_prefix (inst : ModuleInst) (F C : State) (h : Rel inst F C) :
    ∀ e : CombExpr, evalExpr F (prefixExpr inst e) = evalExpr C e
  | .const _ _ => rfl
  | .sig s => by simp [prefixExpr, evalExpr, h s]
  | .mux c t f => by
    simp only [prefixExpr, evalExpr, evalExpr_prefix inst F C h c,
      evalExpr_prefix inst F C h t, evalExpr_prefix inst F C h f]
  | .bin op l r => by
    simp only [prefixExpr, evalExpr, evalExpr_prefix inst F C h l, evalExpr_prefix inst F C h r]
  | .zext e w => by
    simp only [prefixExpr, evalExpr, evalExpr_prefix inst F C h e]
  | .trunc e w => by
    simp only [prefixExpr, evalExpr, evalExpr_prefix inst F C h e]

/-- 單射下，setSig 保持對應。 -/
theorem rel_setSig (inst : ModuleInst) (hinj : ∀ a b, renameSig inst a = renameSig inst b → a = b)
    (F C : State) (h : Rel inst F C) (t : SigId) (v : Σ w : Nat, BitVec w) :
    Rel inst (setSig F (renameSig inst t) v) (setSig C t v) := by
  intro s
  by_cases hst : s = t
  · subst hst
    simp [setSig]
  · have hne : renameSig inst s ≠ renameSig inst t := fun heq => hst (hinj s t heq)
    have hne' : (renameSig inst s == renameSig inst t) = false := by simpa using hne
    have hne2 : (s == t) = false := by simpa using hst
    simp only [setSig, hne', hne2, Bool.false_eq_true, if_false]
    exact h s

/-- 組合賦值串列：扁平端成功 ⟹ 子模組端成功，且結果對應（正向）。 -/
theorem evalCombList_fwd (inst : ModuleInst) (hinj : ∀ a b, renameSig inst a = renameSig inst b → a = b) :
    ∀ (as : List CombAssign) (F C C1 : State), Rel inst F C →
      evalCombList C as = some C1 →
      ∃ F1, evalCombList F (renA inst as) = some F1 ∧ Rel inst F1 C1
  | [], F, C, C1, h, he => by
    simp only [evalCombList] at he
    cases he
    exact ⟨F, rfl, h⟩
  | a :: rest, F, C, C1, h, he => by
    simp only [evalCombList] at he
    cases hv : evalExpr C a.expr with
    | none => simp [hv] at he
    | some v =>
      simp only [hv, Option.bind_some] at he
      have hF : evalExpr F (prefixExpr inst a.expr) = some v := by
        rw [evalExpr_prefix inst F C h a.expr, hv]
      obtain ⟨F1, hF1, hR⟩ := evalCombList_fwd inst hinj rest _ _ C1
        (rel_setSig inst hinj F C h a.target v) he
      refine ⟨F1, ?_, hR⟩
      simp only [renA, List.map_cons, evalCombList, hF, Option.bind_some]
      simpa [renA] using hF1

/-- 組合賦值串列：子模組端成功 ⟹ 扁平端成功（反向）。 -/
theorem evalCombList_bwd (inst : ModuleInst) (hinj : ∀ a b, renameSig inst a = renameSig inst b → a = b) :
    ∀ (as : List CombAssign) (F C F1 : State), Rel inst F C →
      evalCombList F (renA inst as) = some F1 →
      ∃ C1, evalCombList C as = some C1 ∧ Rel inst F1 C1
  | [], F, C, F1, h, he => by
    simp only [renA, List.map_nil, evalCombList] at he
    cases he
    exact ⟨C, rfl, h⟩
  | a :: rest, F, C, F1, h, he => by
    simp only [renA, List.map_cons, evalCombList] at he
    cases hv : evalExpr F (prefixExpr inst a.expr) with
    | none => simp [hv] at he
    | some v =>
      simp only [hv, Option.bind_some] at he
      have hC : evalExpr C a.expr = some v := by
        rw [← evalExpr_prefix inst F C h a.expr, hv]
      obtain ⟨C1, hC1, hR⟩ := evalCombList_bwd inst hinj rest _ _ F1
        (rel_setSig inst hinj F C h a.target v) (by simpa [renA] using he)
      refine ⟨C1, ?_, hR⟩
      simp only [evalCombList, hC, Option.bind_some]
      exact hC1

/-! ## 暫存器更新的對應 -/

/-- 下一值的對應：扁平 nextRegVal == 子模組 nextRegVal。 -/
theorem nextRegVal_ren (inst : ModuleInst) (F C : State) (h : Rel inst F C) (r : RegDecl)
    (rst : Bool) :
    nextRegVal F (renReg inst r) rst = nextRegVal C r rst := by
  unfold nextRegVal renReg
  by_cases hr : rst
  · simp [hr]
  · cases hen : r.enable with
    | none =>
      simp [hr, hen, evalExpr_prefix inst F C h r.nextExpr]
    | some en =>
      simp [hr, hen, evalExpr_prefix inst F C h r.nextExpr, evalExpr_prefix inst F C h en, h r.name]

/-- 暫存器更新（正向）：扁平成功 ⟹ 子模組成功，且結果對應。 -/
theorem updateRegs_fwd (inst : ModuleInst) (hinj : ∀ a b, renameSig inst a = renameSig inst b → a = b)
    (rst : Bool) : ∀ (rs : List RegDecl) (F1 C1 accF accC F2 : State), Rel inst F1 C1 → Rel inst accF accC →
      updateRegs F1 rst (renR inst rs) accF = some F2 →
      ∃ C2, updateRegs C1 rst rs accC = some C2 ∧ Rel inst F2 C2
  | [], F1, C1, accF, accC, F2, h1, h2, he => by
    simp only [renR, List.map_nil, updateRegs] at he
    cases he
    exact ⟨accC, rfl, h2⟩
  | r :: rest, F1, C1, accF, accC, F2, h1, h2, he => by
    simp only [renR, List.map_cons, updateRegs] at he
    rw [nextRegVal_ren inst F1 C1 h1 r rst] at he
    cases hv : nextRegVal C1 r rst with
    | none => simp [hv] at he
    | some v =>
      simp only [hv, Option.bind_some] at he
      obtain ⟨C2, hC2, hR⟩ := updateRegs_fwd inst hinj rst rest F1 C1 _ _ F2 h1
        (rel_setSig inst hinj accF accC h2 r.name v) (by simpa [renR, renReg] using he)
      refine ⟨C2, ?_, hR⟩
      simp only [updateRegs, hv, Option.bind_some]
      exact hC2

/-- 暫存器更新（反向）：子模組成功 ⟹ 扁平成功，且結果對應。 -/
theorem updateRegs_bwd (inst : ModuleInst) (hinj : ∀ a b, renameSig inst a = renameSig inst b → a = b)
    (rst : Bool) : ∀ (rs : List RegDecl) (F1 C1 accF accC C2 : State), Rel inst F1 C1 → Rel inst accF accC →
      updateRegs C1 rst rs accC = some C2 →
      ∃ F2, updateRegs F1 rst (renR inst rs) accF = some F2 ∧ Rel inst F2 C2
  | [], F1, C1, accF, accC, C2, h1, h2, he => by
    simp only [updateRegs] at he
    cases he
    exact ⟨accF, by simp [renR, updateRegs], h2⟩
  | r :: rest, F1, C1, accF, accC, C2, h1, h2, he => by
    simp only [updateRegs] at he
    cases hv : nextRegVal C1 r rst with
    | none => simp [hv] at he
    | some v =>
      simp only [hv, Option.bind_some] at he
      obtain ⟨F2, hF2, hR⟩ := updateRegs_bwd inst hinj rst rest F1 C1 _ _ C2 h1
        (rel_setSig inst hinj accF accC h2 r.name v) he
      refine ⟨F2, ?_, hR⟩
      have hn : nextRegVal F1 (renReg inst r) rst = some v := by
        rw [nextRegVal_ren inst F1 C1 h1 r rst, hv]
      show (nextRegVal F1 (renReg inst r) rst).bind
          (fun v => updateRegs F1 rst (renR inst rest) (setSig accF (renameSig inst r.name) v)) = some F2
      rw [hn]
      exact hF2

/-! ## 主定理：單一子實例的扁平化保持單步語義 -/

/--
扁平化保持單步語義（roadmap §2.7 P0-1b）。

`W`：只含實例 `inst` 的包裝模組（無自身組合與暫存器）；`child`：扁平子模組；
`hinj`：重新命名單射。結論：扁平單步成功 ⟺ 子模組在 `cstOf inst st` 上單步成功，
且結果在重新命名下一致。
-/
theorem addInst_stepClock_iff (W child : RtlModule) (inst : ModuleInst)
    (hWc : W.combLogic = []) (hWr : W.regs = [])
    (hinj : ∀ a b, renameSig inst a = renameSig inst b → a = b)
    (st : State) (rst : Bool) :
    (∀ st', stepClock (addInst W inst child) st rst = some st' →
      ∃ C', stepClock child (cstOf inst st) rst = some C' ∧ Rel inst st' C') ∧
    (∀ C', stepClock child (cstOf inst st) rst = some C' →
      ∃ st', stepClock (addInst W inst child) st rst = some st' ∧ Rel inst st' C') := by
  have hcomb : (addInst W inst child).combLogic = renA inst child.combLogic := by
    simp [addInst, renA, hWc]
  have hregs : (addInst W inst child).regs = renR inst child.regs := by
    simp [addInst, renR, renReg, hWr]
  have hR0 : Rel inst st (cstOf inst st) := fun s => rfl
  constructor
  · intro st' h
    unfold stepClock at h
    rw [hcomb, hregs] at h
    cases hF : evalCombList st (renA inst child.combLogic) with
    | none => simp [hF] at h
    | some F1 =>
      simp only [hF, Option.bind_some] at h
      obtain ⟨C1, hC1, hR1⟩ := evalCombList_bwd inst hinj child.combLogic st (cstOf inst st) F1 hR0 hF
      obtain ⟨C2, hC2, hR2⟩ := updateRegs_fwd inst hinj rst child.regs F1 C1 F1 C1 st' hR1 hR1 h
      refine ⟨C2, ?_, hR2⟩
      unfold stepClock
      rw [hC1]
      exact hC2
  · intro C' h
    unfold stepClock at h
    cases hC : evalCombList (cstOf inst st) child.combLogic with
    | none => simp [hC] at h
    | some C1 =>
      simp only [hC, Option.bind_some] at h
      obtain ⟨F1, hF1, hR1⟩ := evalCombList_fwd inst hinj child.combLogic st (cstOf inst st) C1 hR0 hC
      obtain ⟨F2, hF2, hR2⟩ := updateRegs_bwd inst hinj rst child.regs F1 C1 F1 C1 C' hR1 hR1 h
      refine ⟨F2, ?_, hR2⟩
      unfold stepClock
      rw [hcomb, hregs, hF1]
      simpa [renR] using hF2

/-! ## 與 flattenModule 的銜接 -/

/-- 單一實例的包裝模組經 flattenModule 等於 addInst（子模組為扁平、且父層只含該實例）。 -/
theorem flattenModule_single (lib : List RtlModule) (W child : RtlModule) (inst : ModuleInst)
    (hW : W.insts = [inst]) (hfind : findModule lib inst.childName = some child)
    (hflat : child.insts = []) :
    flattenModule lib W = some (addInst { W with insts := [] } inst child) := by
  unfold flattenModule
  rw [hW]
  simp [hfind, hflat, guard]

end LeanEDA.HLS
