/-
LeanEDA / HLS — FSM 控制的握手資料路徑（roadmap §2.8 Q7，承接 §3.4）

兩狀態控制器 `fsmBuf`：0 = 空、1 = 滿。
- 空：in_valid → 滿；
- 滿：out_ready ∧ in_valid → 滿（同拍補入）；out_ready ∧ ¬in_valid → 空；¬out_ready → 滿（保持）。
輸出：in_ready = ¬s ∨ out_ready（Mealy，依狀態與 out_ready）、out_valid = s（Moore）、out_d = dat。

狀態暫存器由通用 FSM lowering（`dispatchE`，承接 §2.5.3）產生；資料暫存器於 in_ready 時載入。
精化：`fsmBufRtl_refine`（狀態 == `fsmStep fsmBuf`，資料 == 握手語義）與
`fsmBuf_matches_regStage`（與 `regStageStep` 的 valid / data 一致）。
死結與可達性：`fsmBuf_hasExit`、`fsmBuf_no_unreachable`（靜態，見檔案末尾）。
-/

import LeanEDA.HLS.Fsm
import LeanEDA.HLS.MicroArch
import LeanEDA.HLS.Handshake
import LeanEDA.HLS.Fifo4RTL
import LeanEDA.HLS.SkidRTL

namespace LeanEDA.HLS

/-- 兩狀態握手控制器的轉移（空 / 滿）。 -/
def fsmBuf : FsmDecl where
  numStates := 2
  trans := fun s =>
    if s = 0 then [(var "in_valid", 1)]
    else [(.bin .and (var "out_ready") (var "in_valid"), 1), (var "out_ready", 0)]

/-- 狀態暫存器 `s`（通用 FSM lowering 的分派式）。 -/
def fbSReg : RegDecl :=
  { name := "s", width := 1, resetVal := 0#1, nextExpr := dispatchE fsmBuf 1 2 }

/-- 資料暫存器 `dat`：in_ready 時載入 in_d。 -/
def fbDatReg (w : Nat) : RegDecl :=
  { name := "dat", width := w, resetVal := 0#w,
    nextExpr := muxE (.bin .or (.bin .xor (var "s") (cst 1#1)) (var "out_ready"))
      (var "in_d") (var "dat") }

/-- FSM 控制的握手資料路徑。 -/
def fsmBufRtl (w : Nat) : RtlModule where
  name := "fsm_buf"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := [
    { target := "in_ready", expr := .bin .or (.bin .xor (var "s") (cst 1#1)) (var "out_ready") },
    { target := "out_valid", expr := var "s" },
    { target := "out_d", expr := var "dat" } ]
  regs := [fbSReg, fbDatReg w]

example : checkModule (fsmBufRtl 8) = none := by decide

example : emitVeryl (fsmBufRtl 8) |>.isSome := by rfl

/-- 靜態死結檢查：每個狀態皆有出邊（語法層）。 -/
theorem fsmBuf_hasExit : fsmHasExit fsmBuf = true := by decide

/-- 靜態可達性：自重置狀態 0 出發，所有狀態皆可達（無死碼）。 -/
theorem fsmBuf_no_unreachable : unreachableStates fsmBuf = [] := by decide

/-- 不變式：候選可達集封閉。 -/
theorem fsmBuf_closed : fsmClosed fsmBuf (fsmReach fsmBuf 2) = true := by decide

/-- 組合階段的存在性與保持（輸出只寫 in_ready / out_valid / out_d）。 -/
theorem comb_fsmBuf (w : Nat) (st : State)
    (hs : ∃ b : BitVec 1, st "s" = some ⟨1, b⟩) (hd : ∃ d : BitVec w, st "dat" = some ⟨w, d⟩)
    (hor : ∃ b : BitVec 1, st "out_ready" = some ⟨1, b⟩) :
    ∃ C, evalCombList st (fsmBufRtl w).combLogic = some C ∧
      ∀ k, k ≠ "in_ready" → k ≠ "out_valid" → k ≠ "out_d" → C k = st k := by
  obtain ⟨bs, hbs⟩ := hs
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨bo, hbo⟩ := hor
  refine ⟨setSig (setSig (setSig st "in_ready" ⟨1, bs ^^^ 1#1 ||| bo⟩) "out_valid" ⟨1, bs⟩)
    "out_d" ⟨w, d⟩, ?_, ?_⟩
  · simp [fsmBufRtl, evalCombList, evalExpr, var, cst, hbs, hd', hbo, setSig]
  · intro k h1 h2 h3
    simp [setSig, h1, h2, h3]

/-- 狀態暫存器的下一值（通用 FSM lowering）：== fsmStep。 -/
theorem fbS_next (cur : Nat) (hcur : cur < 2) (st C : State)
    (hs : st "s" = some ⟨1, BitVec.ofNat 1 cur⟩)
    (hC : ∀ k, k = "in_valid" ∨ k = "out_ready" ∨ k = "s" → C k = st k)
    (hiv : ∃ b : BitVec 1, st "in_valid" = some ⟨1, b⟩)
    (hor : ∃ b : BitVec 1, st "out_ready" = some ⟨1, b⟩) :
    nextRegVal C fbSReg false = some ⟨1, BitVec.ofNat 1 (fsmStep fsmBuf cur st)⟩ := by
  have hCs : C "s" = some ⟨1, BitVec.ofNat 1 cur⟩ := by rw [hC "s" (Or.inr (Or.inr rfl))]; exact hs
  have hwf : ∀ s' < fsmBuf.numStates, ∀ p ∈ fsmBuf.trans s', ∃ b : BitVec 1,
      evalExpr C p.1 = some ⟨1, b⟩ := by
    intro s' hs' p hp
    obtain ⟨biv, hbiv⟩ := hiv
    obtain ⟨bor, hbor⟩ := hor
    have h01 : s' = 0 ∨ s' = 1 := by simp [fsmBuf] at hs'; omega
    rcases h01 with rfl | rfl
    · simp [fsmBuf] at hp
      subst hp
      exact ⟨biv, by simp [evalExpr, var, hC "in_valid" (Or.inl rfl), hbiv]⟩
    · simp [fsmBuf] at hp
      rcases hp with rfl | rfl
      · exact ⟨biv &&& bor, by simp [evalExpr, var, hC "in_valid" (Or.inl rfl), hC "out_ready" (Or.inr (Or.inl rfl)), hbiv, hbor, BitVec.and_comm]⟩
      · exact ⟨bor, by simp [evalExpr, var, hC "out_ready" (Or.inr (Or.inl rfl)), hbor]⟩
  have hdisp := dispatchE_eval fsmBuf 1 C cur 2 (by decide) hcur hCs hwf
  have hfs : fsmStep fsmBuf cur C = fsmStep fsmBuf cur st := by
    unfold fsmStep
    apply fsmPick_congr
    intro p hp
    simp only [fsmBuf] at hp
    split at hp
    · simp at hp; subst hp
      simp [evalExpr, var, hC "in_valid" (Or.inl rfl)]
    · simp at hp
      rcases hp with rfl | rfl
      · simp [evalExpr, var, hC "in_valid" (Or.inl rfl), hC "out_ready" (Or.inr (Or.inl rfl))]
      · simp [evalExpr, var, hC "out_ready" (Or.inr (Or.inl rfl))]
  simp only [fbSReg, nextRegVal, Bool.false_eq_true, ite_false]
  rw [hdisp, hfs]
  simp

/-- 資料暫存器的下一值：就緒（空，或 out_ready）時載入 in_d，否則保持。 -/
theorem fbDat_next (w cur : Nat) (hcur : cur < 2) (dat din : BitVec w) (orr : Bool) (C : State)
    (hs : C "s" = some ⟨1, BitVec.ofNat 1 cur⟩) (hd : C "dat" = some ⟨w, dat⟩)
    (hdin : C "in_d" = some ⟨w, din⟩) (hor : C "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    nextRegVal C (fbDatReg w) false = some ⟨w, if (cur == 0 || orr) then din else dat⟩ := by
  rcases (show cur = 0 ∨ cur = 1 by omega) with rfl | rfl <;> cases orr <;>
    simp [fbDatReg, nextRegVal, evalExpr, muxE, var, cst, asBit, BitVec.ofBool, hs, hd, hdin, hor]

/--
FSM 控制的握手資料路徑的精化（roadmap §2.8 Q7）：單步 RTL 的狀態暫存器 == `fsmStep fsmBuf`，
資料暫存器 == 握手語義（就緒時載入 in_d）。
-/
theorem fsmBufRtl_refine (w cur : Nat) (hcur : cur < 2) (dat din : BitVec w) (iv orr : Bool)
    (st : State)
    (hs : st "s" = some ⟨1, BitVec.ofNat 1 cur⟩) (hd : st "dat" = some ⟨w, dat⟩)
    (hiv : st "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : st "in_d" = some ⟨w, din⟩)
    (hor : st "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    ∃ st', stepClock (fsmBufRtl w) st false = some st' ∧
      st' "s" = some ⟨1, BitVec.ofNat 1 (fsmStep fsmBuf cur st)⟩ ∧
      st' "dat" = some ⟨w, if (cur == 0 || orr) then din else dat⟩ := by
  obtain ⟨C, hC, hCk⟩ := comb_fsmBuf w st ⟨_, hs⟩ ⟨dat, hd⟩ ⟨_, hor⟩
  have hC' : ∀ k, k = "in_valid" ∨ k = "out_ready" ∨ k = "s" → C k = st k := by
    rintro k (rfl | rfl | rfl)
    · exact hCk _ (by decide) (by decide) (by decide)
    · exact hCk _ (by decide) (by decide) (by decide)
    · exact hCk _ (by decide) (by decide) (by decide)
  have cS : C "s" = st "s" := hC' "s" (Or.inr (Or.inr rfl))
  have cD : C "dat" = st "dat" := hCk _ (by decide) (by decide) (by decide)
  have cI : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
  have hnd : ((fsmBufRtl w).regs.map RegDecl.name).Nodup := by
    simp [fsmBufRtl, fbSReg, fbDatReg]
  have hiv' : ∃ b : BitVec 1, st "in_valid" = some ⟨1, b⟩ := ⟨_, hiv⟩
  have hor' : ∃ b : BitVec 1, st "out_ready" = some ⟨1, b⟩ := ⟨_, hor⟩
  have hsC : C "s" = some ⟨1, BitVec.ofNat 1 cur⟩ := by rw [cS]; exact hs
  have hdC : C "dat" = some ⟨w, dat⟩ := by rw [cD]; exact hd
  have hdinC : C "in_d" = some ⟨w, din⟩ := by rw [cI]; exact hdin
  have horC : C "out_ready" = some ⟨1, BitVec.ofBool orr⟩ := by
    rw [hC' "out_ready" (Or.inr (Or.inl rfl))]; exact hor
  obtain ⟨F, hS, hFr⟩ := step_regs_get (fsmBufRtl w) st C hC hnd (by
    intro r hr
    simp only [fsmBufRtl, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · rw [fbS_next cur hcur st C hs hC' hiv' hor']
      rfl
    · rw [fbDat_next w cur hcur dat din orr C hsC hdC hdinC horC]
      rfl)
  refine ⟨F, hS, ?_, ?_⟩
  · rw [show F "s" = nextRegVal C fbSReg false from hFr fbSReg (by simp [fsmBufRtl])]
    exact fbS_next cur hcur st C hs hC' hiv' hor'
  · rw [show F "dat" = nextRegVal C (fbDatReg w) false from hFr (fbDatReg w) (by simp [fsmBufRtl])]
    exact fbDat_next w cur hcur dat din orr C hsC hdC hdinC horC

/-- 與 regStageStep 的對應：valid 為「狀態 == 滿」，資料依就緒載入（以語義模型逐條比對）。 -/
theorem fsmBuf_matches_regStage (w cur : Nat) (hcur : cur < 2) (dat din : BitVec w) (iv orr : Bool)
    (st : State)
    (hiv : st "in_valid" = some ⟨1, BitVec.ofBool iv⟩)
    (hor : st "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    (fsmStep fsmBuf cur st == 1) = (regStageStep iv din orr ⟨cur == 1, dat⟩).v ∧
    (regStageStep iv din orr ⟨cur == 1, dat⟩).d = if (cur == 0 || orr) then din else dat := by
  rcases (show cur = 0 ∨ cur = 1 by omega) with rfl | rfl <;> cases iv <;> cases orr <;>
    simp [fsmStep, fsmPick, condHolds, fsmBuf, regStageStep, evalExpr, var, asBit, hiv, hor,
      BitVec.ofBool] at *

end LeanEDA.HLS
