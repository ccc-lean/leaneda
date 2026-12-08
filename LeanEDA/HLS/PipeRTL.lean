/-
LeanEDA / HLS — 無背壓管線的 RTL 降階與精化（roadmap §2.8 Q5，承接 §3.3）

`pipeNRTL n w`：n 級暫存器鏈（第 j 級 = 暫存器 pv_j / pd_j；第 0 級取輸入，第 j 級取第 j-1 級）；
輸出為最末級（組合別名）。精化定理：狀態對應 `List (RegStage w)`（第 j 級 == `ss.getD j`）時，
單步 RTL 後的狀態對應 `pipeNStep`；多拍（串流）版本 `pipeNRTL_fold` 對應 `pipeNFold`。
-/

import LeanEDA.HLS.Param
import LeanEDA.HLS.SchedRTL
import LeanEDA.HLS.MemRegs
import LeanEDA.HLS.PipeFill

namespace LeanEDA.HLS

/-- 第 j 級的 valid / data 暫存器名稱。 -/
def pvName (j : Nat) : SigId := "pv" ++ toString j
def pdName (j : Nat) : SigId := "pd" ++ toString j

theorem pvName_inj {i j : Nat} (h : pvName i = pvName j) : i = j := by
  unfold pvName at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have h2 := List.append_cancel_left h'
  exact Nat.repr_injective (String.toList_inj.1 h2)

theorem pdName_inj {i j : Nat} (h : pdName i = pdName j) : i = j := by
  unfold pdName at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have h2 := List.append_cancel_left h'
  exact Nat.repr_injective (String.toList_inj.1 h2)

theorem pvName_ne_pdName (i j : Nat) : pvName i ≠ pdName j := by
  intro h
  have h' := congrArg (fun t => t.toList[1]?) h
  simp [pvName, pdName] at h'

/-- 第 j 級的 valid 暫存器。 -/
def pvReg (j : Nat) : RegDecl :=
  { name := pvName j, width := 1, resetVal := 0#1,
    nextExpr := if j = 0 then var "in_valid" else var (pvName (j - 1)) }

/-- 第 j 級的 data 暫存器。 -/
def pdReg (w j : Nat) : RegDecl :=
  { name := pdName j, width := w, resetVal := 0#w,
    nextExpr := if j = 0 then var "in_d" else var (pdName (j - 1)) }

/-- n 級無背壓管線的 RTL（n ≥ 1）。 -/
def pipeNRTL (n w : Nat) : RtlModule where
  name := "pipe_n" ++ toString n
  syncReset := true
  ports := [
    { name := "in_valid", width := 1, dir := .input },
    { name := "in_d",     width := w, dir := .input },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := [
    { target := "out_valid", expr := var (pvName (n - 1)) },
    { target := "out_d",     expr := var (pdName (n - 1)) } ]
  regs := (List.range n).map pvReg ++ (List.range n).map (pdReg w)

/-- 狀態對應：第 j 級的暫存器 == `ss.getD j`（取值以 valid / data 表示）。 -/
def PipeRel {w : Nat} (n : Nat) (st : State) (ss : List (RegStage w)) : Prop :=
  ∀ j < n, st (pvName j) = some ⟨1, BitVec.ofBool (ss.getD j ⟨false, 0#w⟩).v⟩ ∧
    st (pdName j) = some ⟨w, (ss.getD j ⟨false, 0#w⟩).d⟩

theorem pvName_ne_out (j : Nat) : pvName j ≠ "out_valid" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pvName] at h'

theorem pdName_ne_out (j : Nat) : pdName j ≠ "out_d" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pdName] at h'

/-- 最末級輸出名稱不與暫存器衝突（out_d 同理）。 -/
theorem pvName_ne_outd (j : Nat) : pvName j ≠ "out_d" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pvName] at h'

theorem pdName_ne_outv (j : Nat) : pdName j ≠ "out_valid" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pdName] at h'

/-- 條件索引：`((x :: ss).take n).getD j` 的閉式（j < n）。 -/
theorem getD_take_cons {w : Nat} (x : RegStage w) (ss : List (RegStage w)) (n j : Nat)
    (hn : n = ss.length) (hj : j < n) (dflt : RegStage w) :
    ((x :: ss).take n).getD j dflt = if j = 0 then x else ss.getD (j - 1) dflt := by
  subst hn
  cases j with
  | zero =>
    have hpos : 0 < (x :: ss).length := by simp
    simp only [if_true]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]
    simp
  | succ k =>
    have hk : k + 1 < ss.length := hj
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD]

/-- 單步精化：RTL 單步後的狀態對應 `pipeNStep`；輸出為最末級（單步前）。 -/
theorem pipeNRTL_step (n w : Nat) (hn : 1 ≤ n) (ss : List (RegStage w)) (hlen : ss.length = n)
    (st : State) (hR : PipeRel n st ss) (b : Bool) (d : BitVec w)
    (hib : st "in_valid" = some ⟨1, BitVec.ofBool b⟩) (hid : st "in_d" = some ⟨w, d⟩) :
    ∃ st', stepClock (pipeNRTL n w) st false = some st' ∧
      PipeRel n st' (pipeNStep b d ss) ∧
      st' "out_valid" = some ⟨1, BitVec.ofBool (ss.getD (n - 1) ⟨false, 0#w⟩).v⟩ ∧
      st' "out_d" = some ⟨w, (ss.getD (n - 1) ⟨false, 0#w⟩).d⟩ := by
  have hlast := hR (n - 1) (by omega)
  -- 組合階段：輸出為最末級（單步前）
  have hC : evalCombList st (pipeNRTL n w).combLogic
      = some (setSig (setSig st "out_valid" ⟨1, BitVec.ofBool (ss.getD (n - 1) ⟨false, 0#w⟩).v⟩)
          "out_d" ⟨w, (ss.getD (n - 1) ⟨false, 0#w⟩).d⟩) := by
    have hne1 : pdName (n - 1) ≠ "out_valid" := pdName_ne_outv _
    simp [pipeNRTL, evalCombList, evalExpr, var, hlast.1, hlast.2, setSig, hne1]
  generalize hCdef : setSig (setSig st "out_valid" ⟨1, BitVec.ofBool (ss.getD (n - 1) ⟨false, 0#w⟩).v⟩)
      "out_d" ⟨w, (ss.getD (n - 1) ⟨false, 0#w⟩).d⟩ = C at hC
  have hCo : ∀ k, k ≠ "out_valid" → k ≠ "out_d" → C k = st k := by
    intro k h1 h2
    rw [← hCdef, setSig_other _ _ _ _ h2, setSig_other _ _ _ _ h1]
  have hCp : ∀ j < n, C (pvName j) = st (pvName j) := fun j _ => hCo _ (pvName_ne_out j) (pvName_ne_outd j)
  have hCd : ∀ j < n, C (pdName j) = st (pdName j) := fun j _ => hCo _ (pdName_ne_outv j) (pdName_ne_out j)
  -- 每個暫存器的下一值
  have hnextV : ∀ j < n, nextRegVal C (pvReg j) false
      = some ⟨1, BitVec.ofBool ((pipeNStep b d ss).getD j ⟨false, 0#w⟩).v⟩ := by
    intro j hj
    rw [pipeNStep_take b d ss, hlen, getD_take_cons _ ss n j hlen.symm hj]
    by_cases hj0 : j = 0
    · subst hj0
      simp [nextRegVal, pvReg, evalExpr, var, hCo "in_valid" (by decide) (by decide), hib]
    · have hprev := hR (j - 1) (by omega)
      simp [nextRegVal, pvReg, hj0, evalExpr, var, hCp (j - 1) (by omega), hprev.1]
  have hnextD : ∀ j < n, nextRegVal C (pdReg w j) false
      = some ⟨w, ((pipeNStep b d ss).getD j ⟨false, 0#w⟩).d⟩ := by
    intro j hj
    rw [pipeNStep_take b d ss, hlen, getD_take_cons _ ss n j hlen.symm hj]
    by_cases hj0 : j = 0
    · subst hj0
      simp [nextRegVal, pdReg, evalExpr, var, hCo "in_d" (by decide) (by decide), hid]
    · have hprev := hR (j - 1) (by omega)
      simp [nextRegVal, pdReg, hj0, evalExpr, var, hCd (j - 1) (by omega), hprev.2]
  let regs : List RegDecl := (List.range n).map pvReg ++ (List.range n).map (pdReg w)
  have hex : ∀ r ∈ regs, ∃ v, nextRegVal C r false = some v := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact ⟨_, hnextV j (List.mem_range.1 hj)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact ⟨_, hnextD j (List.mem_range.1 hj)⟩
  obtain ⟨F, hF⟩ := updateRegs_exists C regs C hex
  have hS : stepClock (pipeNRTL n w) st false = updateRegs C false regs C := by
    unfold stepClock
    rw [hC]
    rfl
  have hnd : (regs.map RegDecl.name).Nodup := by
    have e1 : (List.range n).map (fun j => (pvReg j).name) = (List.range n).map pvName := by
      simp [pvReg]
    have e2 : (List.range n).map (fun j => (pdReg w j).name) = (List.range n).map pdName := by
      simp [pdReg]
    rw [show regs.map RegDecl.name
        = (List.range n).map (fun j => (pvReg j).name) ++ (List.range n).map (fun j => (pdReg w j).name) from by
      simp [regs, List.map_append, List.map_map, Function.comp_def]]
    rw [e1, e2]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map pvName (fun a b hab h => hab (pvName_inj h)) List.nodup_range,
      List.Pairwise.map pdName (fun a b hab h => hab (pdName_inj h)) List.nodup_range, ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact pvName_ne_pdName i k
  refine ⟨F, by rw [hS]; exact hF, ?_, ?_, ?_⟩
  · intro j hj
    have hget1 := updateRegs_get C regs C F (pvReg j) _ hF hnd
      (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
      (hnextV j hj)
    have hget2 := updateRegs_get C regs C F (pdReg w j) _ hF hnd
      (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
      (hnextD j hj)
    exact ⟨by simpa [pvReg] using hget1, by simpa [pdReg] using hget2⟩
  · rw [updateRegs_other C regs C F "out_valid" hF (fun r hr => by
      rcases List.mem_append.1 hr with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        exact pvName_ne_out j
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        exact pdName_ne_outv j)]
    rw [← hCdef, setSig_other _ _ _ _ (by decide), setSig_self]
  · rw [updateRegs_other C regs C F "out_d" hF (fun r hr => by
      rcases List.mem_append.1 hr with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        exact pvName_ne_outd j
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        exact pdName_ne_out j)]
    rw [← hCdef, setSig_self]

/-- 餵入一串輸入（每拍先設定 in_valid / in_d，再單步）。 -/
def pipeRun {w : Nat} (m : RtlModule) : List (Bool × BitVec w) → State → Option State
  | [], st => some st
  | (b, d) :: rest, st => do
    let st1 := setSig (setSig st "in_valid" ⟨1, BitVec.ofBool b⟩) "in_d" ⟨w, d⟩
    let st2 ← stepClock m st1 false
    pipeRun m rest st2

theorem pipeNStep_length {w : Nat} (b : Bool) (d : BitVec w) (ss : List (RegStage w)) :
    (pipeNStep b d ss).length = ss.length := by
  rw [pipeNStep_take]
  simp

theorem pvName_ne_invalid (j : Nat) : pvName j ≠ "in_valid" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pvName] at h'

theorem pdName_ne_ind (j : Nat) : pdName j ≠ "in_d" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pdName] at h'

theorem pvName_ne_ind (j : Nat) : pvName j ≠ "in_d" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pvName] at h'

theorem pdName_ne_invalid (j : Nat) : pdName j ≠ "in_valid" := by
  intro h
  have h' := congrArg (fun t => t.toList[0]?) h
  simp [pdName] at h'

/--
串流精化（roadmap §2.8 Q5）：RTL 餵入一串輸入後的狀態對應 `pipeNFold`（與參數化管線的語義一致）。
-/
theorem pipeNRTL_fold (n w : Nat) (hn : 1 ≤ n) (ins : List (Bool × BitVec w)) :
    ∀ (ss : List (RegStage w)) (st : State), ss.length = n → PipeRel n st ss →
      ∃ st', pipeRun (pipeNRTL n w) ins st = some st' ∧ PipeRel n st' (pipeNFold ins ss) := by
  induction ins with
  | nil =>
    intro ss st _ hR
    exact ⟨st, rfl, by simpa [pipeNFold] using hR⟩
  | cons x xs ih =>
    intro ss st hlen hR
    obtain ⟨b, d⟩ := x
    -- 設定輸入後的狀態仍對應 ss（輸入名與級暫存器名不同）
    have hR1 : PipeRel n (setSig (setSig st "in_valid" ⟨1, BitVec.ofBool b⟩) "in_d" ⟨w, d⟩) ss := by
      intro j hj
      obtain ⟨h1, h2⟩ := hR j hj
      constructor
      · rw [setSig_other _ _ _ _ (pvName_ne_ind j), setSig_other _ _ _ _ (pvName_ne_invalid j)]
        exact h1
      · rw [setSig_other _ _ _ _ (pdName_ne_ind j), setSig_other _ _ _ _ (pdName_ne_invalid j)]
        exact h2
    have hin1 : (setSig (setSig st "in_valid" ⟨1, BitVec.ofBool b⟩) "in_d" ⟨w, d⟩) "in_valid"
        = some ⟨1, BitVec.ofBool b⟩ := by
      rw [setSig_other _ _ _ _ (by decide), setSig_self]
    have hin2 : (setSig (setSig st "in_valid" ⟨1, BitVec.ofBool b⟩) "in_d" ⟨w, d⟩) "in_d"
        = some ⟨w, d⟩ := setSig_self _ _ _
    obtain ⟨st2, hst2, hR2⟩ := pipeNRTL_step n w hn ss hlen _ hR1 b d hin1 hin2
    have hlen2 : (pipeNStep b d ss).length = n := by rw [pipeNStep_length, hlen]
    obtain ⟨st', hrun, hfin⟩ := ih (pipeNStep b d ss) st2 hlen2 hR2.1
    refine ⟨st', ?_, ?_⟩
    · simp only [pipeRun]
      rw [hst2]
      exact hrun
    · simpa [pipeNFold] using hfin

/-- 具體實例：3 級、8 bit。 -/
def pipe3RTL8 : RtlModule := pipeNRTL 3 8

example : checkModule pipe3RTL8 = none := by decide

example : emitVeryl pipe3RTL8 |>.isSome := by rfl

end LeanEDA.HLS
