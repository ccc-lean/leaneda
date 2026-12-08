/-
LeanEDA / HLS — 排程 DFG → 流水化 RTL 降階（roadmap v1.4.1）

`dfgToRtl`：每個 DFG 節點降為一個暫存器，next = op(lhs, rhs)；
輸出埠為 `outNode` 暫存器的組合別名（延遲一拍）。
精化定理 `dfgRTL_refine`：節點暫存器在 cycle(n) 週期之後，等於順序語義 `dfgRun` 的值
（cycle 來自 `asap`，依賴時序由 `validSchedule` 保證）。

前提（見各定理）：拓撲唯一（`topoUnique`）、運算為算術 / 位元（`arithOp`，寬度一致）、
輸入名與節點目標不衝突、輸出名不與節點目標衝突且不被節點讀取。
-/

import LeanEDA.HLS.Schedule
import LeanEDA.HLS.Fsm

namespace LeanEDA.HLS

/-- 算術 / 位元運算（寬度保持）；比較運算（結果 1 bit）不在本降階範圍。 -/
def arithOp : BinOp → Bool
  | .eq => false
  | .ult => false
  | _ => true

/-- 節點的 RTL 運算式。 -/
def nodeExpr (n : DfgNode) : CombExpr := .bin n.op (.sig n.lhs) (.sig n.rhs)

/-- 順序語義：依節點串列逐一求值並寫入（拓撲序）。 -/
def dfgRun (I : State) : List DfgNode → Option State
  | [] => some I
  | n :: rest => do
    let v ← evalExpr I (nodeExpr n)
    dfgRun (setSig I n.target v) rest

/-- 輸入埠名稱。 -/
def inputNames (df : Dataflow) : List SigId := df.inputs.map (·.name)

/-- 節點 n 對應的暫存器（寬度 W，reset 0）。 -/
def regOf (W : Nat) (n : DfgNode) : RegDecl :=
  { name := n.target, width := W, resetVal := 0#W, nextExpr := nodeExpr n }

/-- DFG → RTL：節點暫存器 + 輸出埠組合別名。 -/
def dfgToRtl (df : Dataflow) (outNode : SigId) (W : Nat) : RtlModule where
  name := df.name
  ports := df.inputs ++ [df.output]
  combLogic := [ { target := df.output.name, expr := .sig outNode } ]
  regs := df.nodes.map (regOf W)

/-! ## 通用引理：updateRegs -/

theorem updateRegs_other (C : State) : ∀ (regs : List RegDecl) (acc F : State) (k : SigId),
    updateRegs C false regs acc = some F → (∀ r ∈ regs, r.name ≠ k) → F k = acc k
  | [], acc, F, k, h, _ => by
    simp only [updateRegs] at h
    cases h
    rfl
  | r :: rest, acc, F, k, h, hk => by
    simp only [updateRegs] at h
    cases hv : nextRegVal C r false with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_some] at h
      rw [updateRegs_other C rest _ F k h (fun q hq => hk q (List.mem_cons_of_mem _ hq)),
        setSig_other acc r.name k v (hk r (List.mem_cons_self ..)).symm]

theorem updateRegs_get (C : State) : ∀ (regs : List RegDecl) (acc F : State) (r : RegDecl)
    (v : Σ w : Nat, BitVec w),
    updateRegs C false regs acc = some F → (regs.map RegDecl.name).Nodup →
    r ∈ regs → nextRegVal C r false = some v → F r.name = some v
  | [], _, _, _, _, _, _, hm, _ => by cases hm
  | q :: rest, acc, F, r, v, h, hnd, hm, hr => by
    simp only [updateRegs] at h
    cases hq : nextRegVal C q false with
    | none => simp [hq] at h
    | some vq =>
      simp only [hq, Option.bind_some] at h
      have hnd' := (List.nodup_cons.1 hnd)
      rcases List.mem_cons.1 hm with rfl | hrest
      · have hv : vq = v := by rw [hq] at hr; exact Option.some.inj hr
        subst hv
        rw [updateRegs_other C rest _ F r.name h (fun q' hq' heq => hnd'.1 (heq ▸ List.mem_map_of_mem hq')),
          setSig_self]
      · exact updateRegs_get C rest _ F r v h hnd'.2 hrest hr

theorem updateRegs_exists (C : State) : ∀ (regs : List RegDecl) (acc : State),
    (∀ r ∈ regs, ∃ v, nextRegVal C r false = some v) → ∃ F, updateRegs C false regs acc = some F
  | [], acc, _ => ⟨acc, rfl⟩
  | q :: rest, acc, h => by
    obtain ⟨vq, hq⟩ := h q (List.mem_cons_self ..)
    obtain ⟨F, hF⟩ := updateRegs_exists C rest _ (fun r hr => h r (List.mem_cons_of_mem _ hr))
    exact ⟨F, by simp only [updateRegs, hq, Option.bind_some]; exact hF⟩

/-! ## 順序語義 dfgRun 的性質 -/

theorem dfgRun_other : ∀ (nodes : List DfgNode) (I F : State) (k : SigId),
    dfgRun I nodes = some F → (∀ m ∈ nodes, m.target ≠ k) → F k = I k
  | [], I, F, k, h, _ => by
    simp only [dfgRun] at h
    cases h
    rfl
  | n :: rest, I, F, k, h, hk => by
    simp only [dfgRun] at h
    cases hv : evalExpr I (nodeExpr n) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_some] at h
      rw [dfgRun_other rest _ F k h (fun m hm => hk m (List.mem_cons_of_mem _ hm)),
        setSig_other I n.target k v (hk n (List.mem_cons_self ..)).symm]

/-- 節點運算式只讀 lhs / rhs。 -/
theorem sigsRead_nodeExpr (n : DfgNode) : ∀ k, k ∈ sigsRead (nodeExpr n) ↔ k = n.lhs ∨ k = n.rhs := by
  intro k
  simp [nodeExpr, sigsRead]

/-- 拓撲唯一 ⇒ 順序語義的不動點：F 的節點值 == 以 F 求值的運算式。 -/
theorem dfgRun_fixed : ∀ (nodes : List DfgNode) (I F : State),
    topoUnique nodes = true → dfgRun I nodes = some F →
    ∀ n ∈ nodes, F n.target = evalExpr F (nodeExpr n)
  | [], _, _, _, _, n, hn => by cases hn
  | m :: rest, I, F, htu, h, n, hn => by
    simp only [topoUnique, Bool.and_eq_true, decide_eq_true_eq] at htu
    obtain ⟨⟨⟨h1b, h2b⟩, h3b⟩, h4⟩ := htu
    have h1 := h1b
    have h2 := h2b
    have h3 := h3b
    simp only [dfgRun] at h
    cases hv : evalExpr I (nodeExpr m) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_some] at h
      have hnotrest : ∀ q ∈ rest, q.target ≠ m.target :=
        fun q hq heq => h3 (heq ▸ List.mem_map_of_mem hq)
      have hF_m : F m.target = some v := by
        rw [dfgRun_other rest _ F m.target h hnotrest, setSig_self]
      have hF_ops : ∀ k, (k = m.lhs ∨ k = m.rhs) → F k = I k := by
        intro k hk
        have hkr : ∀ q ∈ rest, q.target ≠ k := by
          intro q hq heq
          have : k ∈ targetsOf (m :: rest) := by
            unfold targetsOf
            exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem hq)
          rcases hk with rfl | rfl
          · exact h1 this
          · exact h2 this
        have hkm : k ≠ m.target := by
          intro heq
          have hmem : k ∈ targetsOf (m :: rest) := by
            simp [targetsOf, heq]
          rcases hk with rfl | rfl
          · exact h1 hmem
          · exact h2 hmem
        rw [dfgRun_other rest _ F k h hkr, setSig_other I m.target k v hkm]
      rcases List.mem_cons.1 hn with rfl | hrest
      · have hcongr : evalExpr F (nodeExpr n) = evalExpr I (nodeExpr n) :=
          evalExpr_congr F I _ (fun k hk => hF_ops k ((sigsRead_nodeExpr n k).1 hk))
        rw [hF_m, hcongr, hv]
      · exact dfgRun_fixed rest _ F h4 h n hrest

/-! ## 算術運算的寬度保持 -/

theorem arith_eval (W : Nat) (I : State) (n : DfgNode) (hop : arithOp n.op = true)
    (hl : ∃ v : BitVec W, I n.lhs = some ⟨W, v⟩) (hr : ∃ v : BitVec W, I n.rhs = some ⟨W, v⟩) :
    ∃ v : BitVec W, evalExpr I (nodeExpr n) = some ⟨W, v⟩ := by
  obtain ⟨lv, hl⟩ := hl
  obtain ⟨rv, hr⟩ := hr
  unfold nodeExpr
  generalize n.op = op at hop ⊢
  generalize n.lhs = l at hl ⊢
  generalize n.rhs = r at hr ⊢
  cases op <;> first
    | exact absurd hop (by decide)
    | (refine ⟨lv + rv, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv - rv, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv &&& rv, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv ||| rv, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv ^^^ rv, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv * rv, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv <<< rv.toNat, ?_⟩; simp [evalExpr, hl, hr]; done)
    | (refine ⟨lv >>> rv.toNat, ?_⟩; simp [evalExpr, hl, hr]; done)

/-! ## 節點串列的良好性（寬度 W 的輸入與前置節點） -/

/--
`dfgRun` 的良好性：若輸入在 I 中皆為寬度 W，且運算元要麼是輸入、要麼由先前節點寫入，
則順序語義成功，且每個節點值寬度為 W。
-/
theorem dfgRun_good (W : Nat) : ∀ (nodes : List DfgNode) (I : State),
    topoUnique nodes = true → (∀ m ∈ nodes, arithOp m.op = true) →
    (∀ m ∈ nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∉ targetsOf nodes →
      ∃ v : BitVec W, I x = some ⟨W, v⟩) →
    ∃ F, dfgRun I nodes = some F ∧ ∀ n ∈ nodes, ∃ v : BitVec W, F n.target = some ⟨W, v⟩
  | [], I, _, _, _ => ⟨I, rfl, fun n hn => by cases hn⟩
  | m :: rest, I, htu, harith, hH => by
    simp only [topoUnique, Bool.and_eq_true, decide_eq_true_eq] at htu
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := htu
    have hl : ∃ v : BitVec W, I m.lhs = some ⟨W, v⟩ :=
      hH m (List.mem_cons_self ..) m.lhs (Or.inl rfl) h1
    have hr : ∃ v : BitVec W, I m.rhs = some ⟨W, v⟩ :=
      hH m (List.mem_cons_self ..) m.rhs (Or.inr rfl) h2
    obtain ⟨v, hv⟩ := arith_eval W I m (harith m (List.mem_cons_self ..)) hl hr
    have hH' : ∀ q ∈ rest, ∀ x, (x = q.lhs ∨ x = q.rhs) → x ∉ targetsOf rest →
        ∃ w : BitVec W, setSig I m.target ⟨W, v⟩ x = some ⟨W, w⟩ := by
      intro q hq x hx hxn
      by_cases hxm : x = m.target
      · subst hxm
        exact ⟨v, by rw [setSig_self]⟩
      · have hxn' : x ∉ targetsOf (m :: rest) := by
          intro h
          have h2 : x ∈ m.target :: targetsOf rest := h
          rcases List.mem_cons.1 h2 with h' | h'
          · exact hxm h'
          · exact hxn h'
        obtain ⟨w, hw⟩ := hH q (List.mem_cons_of_mem _ hq) x hx hxn'
        exact ⟨w, by rw [setSig_other I m.target x ⟨W, v⟩ hxm, hw]⟩
    obtain ⟨F, hF, hgood⟩ := dfgRun_good W rest (setSig I m.target ⟨W, v⟩) h4
      (fun q hq => harith q (List.mem_cons_of_mem _ hq)) hH'
    refine ⟨F, ?_, ?_⟩
    · simp only [dfgRun, hv]
      exact hF
    · intro n hn
      rcases List.mem_cons.1 hn with rfl | hrest
      · refine ⟨v, ?_⟩
        rw [dfgRun_other rest _ F n.target hF
          (fun q hq heq => h3 (heq ▸ List.mem_map_of_mem hq)), setSig_self]
      · exact hgood n hrest

/-! ## 單週期步進（stepClock）的值 -/

/--
單步：若各節點運算式在 s 中求值為寬度 W，且輸出來源 outNode 有值，
則 `stepClock` 成功；節點暫存器寫入運算式的值，未被寫入的訊號保持不變。
-/
theorem dfg_step (df : Dataflow) (outNode : SigId) (W : Nat) (s : State)
    (vout : Σ w : Nat, BitVec w) (hout : s outNode = some vout)
    (hnodup : (targetsOf df.nodes).Nodup)
    (hnoOutT : df.output.name ∉ targetsOf df.nodes)
    (hnoOutRead : ∀ m ∈ df.nodes, m.lhs ≠ df.output.name ∧ m.rhs ≠ df.output.name)
    (hW : ∀ m ∈ df.nodes, ∃ v : BitVec W, evalExpr s (nodeExpr m) = some ⟨W, v⟩) :
    ∃ s', stepClock (dfgToRtl df outNode W) s false = some s' ∧
      (∀ m ∈ df.nodes, ∃ v : BitVec W, s' m.target = some ⟨W, v⟩ ∧
        evalExpr s (nodeExpr m) = some ⟨W, v⟩) ∧
      (∀ x, x ∉ targetsOf df.nodes → x ≠ df.output.name → s' x = s x) ∧
      s' df.output.name = s outNode := by
  have hC : evalCombList s (dfgToRtl df outNode W).combLogic = some (setSig s df.output.name vout) := by
    simp [dfgToRtl, evalCombList, evalExpr, hout]
  have hstep : stepClock (dfgToRtl df outNode W) s false
      = updateRegs (setSig s df.output.name vout) false (dfgToRtl df outNode W).regs (setSig s df.output.name vout) := by
    unfold stepClock
    rw [hC]
    rfl
  have hregs : (dfgToRtl df outNode W).regs = df.nodes.map (regOf W) := rfl
  have hCk : ∀ k, k ≠ df.output.name → (setSig s df.output.name vout) k = s k := fun k hk => setSig_other s df.output.name k vout hk
  have hreadC : ∀ m ∈ df.nodes, evalExpr (setSig s df.output.name vout) (nodeExpr m) = evalExpr s (nodeExpr m) := by
    intro m hm
    refine evalExpr_congr (setSig s df.output.name vout) s _ (fun k hk => ?_)
    rcases (sigsRead_nodeExpr m k).1 hk with h | h
    · rw [h]; exact hCk _ (hnoOutRead m hm).1
    · rw [h]; exact hCk _ (hnoOutRead m hm).2
  have hnext : ∀ r ∈ (df.nodes.map (regOf W)), ∃ v, nextRegVal (setSig s df.output.name vout) r false = some v := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
    obtain ⟨v, hv⟩ := hW m hm
    refine ⟨⟨W, v⟩, ?_⟩
    simp [nextRegVal, regOf, hreadC m hm, hv]
  obtain ⟨F, hF⟩ := updateRegs_exists (setSig s df.output.name vout) _ (setSig s df.output.name vout) hnext
  have hnd : ((df.nodes.map (regOf W)).map RegDecl.name).Nodup := by
    have : ((df.nodes.map (regOf W)).map RegDecl.name) = targetsOf df.nodes := by
      simp [targetsOf, regOf, List.map_map, Function.comp_def]
    rw [this]; exact hnodup
  have hregnames : ∀ x, x ∉ targetsOf df.nodes → ∀ r ∈ (df.nodes.map (regOf W)), r.name ≠ x := by
    intro x hx r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
    exact fun h => hx (h ▸ mem_targetsOf_of_mem hm)
  refine ⟨F, by rw [hstep, hregs]; exact hF, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨v, hv⟩ := hW m hm
    refine ⟨v, ?_, hv⟩
    have hget := updateRegs_get (setSig s df.output.name vout) _ (setSig s df.output.name vout) F (regOf W m) ⟨W, v⟩ hF hnd
      (List.mem_map_of_mem hm) (by simp [nextRegVal, regOf, hreadC m hm, hv])
    simpa [regOf] using hget
  · intro x hx hxo
    rw [updateRegs_other (setSig s df.output.name vout) _ (setSig s df.output.name vout) F x hF (fun r hr => hregnames x hx r hr), hCk x hxo]
  · 
    rw [updateRegs_other (setSig s df.output.name vout) _ (setSig s df.output.name vout) F df.output.name hF (fun r hr => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
      exact fun h => hnoOutT (h ▸ mem_targetsOf_of_mem hm)), setSig_self, hout]

/-! ## 排程時序與初始狀態 -/

/-- 初始狀態：節點暫存器為 0（reset 值），其餘訊號取自 I（輸入）。 -/
def initState (df : Dataflow) (W : Nat) (I : State) : State :=
  fun k => if k ∈ targetsOf df.nodes then some ⟨W, 0#W⟩ else I k

/-- 流水化 RTL 的逐週期軌跡：每週期以 stepClock 前進一拍。 -/
def dfgTrace (df : Dataflow) (outNode : SigId) (W : Nat) (st0 : State) : Nat → Option State
  | 0 => some st0
  | t + 1 => do
    let s ← dfgTrace df outNode W st0 t
    stepClock (dfgToRtl df outNode W) s false

theorem asap_cycle_ge1 (df : Dataflow) (htu : topoUnique df.nodes = true) (n : DfgNode)
    (hn : n ∈ df.nodes) : 1 ≤ cycleOf (asap df) n.target := by
  have h := asapAux_defining df.nodes [] htu n hn
  unfold cycleOf asap
  rw [h]
  simp only [Option.getD_some]
  omega

theorem asap_order (df : Dataflow) (htu : topoUnique df.nodes = true) (n : DfgNode)
    (hn : n ∈ df.nodes) :
    cycleOf (asap df) n.lhs < cycleOf (asap df) n.target ∧
      cycleOf (asap df) n.rhs < cycleOf (asap df) n.target := by
  have hv := asap_valid df htu
  unfold validSchedule at hv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  exact hv.2 n hn

/-- 單步保持性：輸入與節點暫存器皆為寬度 W 時，單步成功且性質保持。 -/
theorem step_ok (df : Dataflow) (outNode : SigId) (W : Nat) (I : State)
    (harith : ∀ m ∈ df.nodes, arithOp m.op = true)
    (hops : ∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∈ inputNames df ∨ x ∈ targetsOf df.nodes)
    (hIin : ∀ x ∈ inputNames df, ∃ v : BitVec W, I x = some ⟨W, v⟩)
    (hout : outNode ∈ targetsOf df.nodes)
    (hnoOutT : df.output.name ∉ targetsOf df.nodes)
    (hnoOutRead : ∀ m ∈ df.nodes, m.lhs ≠ df.output.name ∧ m.rhs ≠ df.output.name)
    (hnodup : (targetsOf df.nodes).Nodup)
    (s : State) (hI : ∀ x ∈ inputNames df, s x = I x)
    (hG : ∀ m ∈ df.nodes, ∃ v : BitVec W, s m.target = some ⟨W, v⟩) :
    ∃ s', stepClock (dfgToRtl df outNode W) s false = some s' ∧
      (∀ m ∈ df.nodes, ∃ v : BitVec W, s' m.target = some ⟨W, v⟩ ∧
        evalExpr s (nodeExpr m) = some ⟨W, v⟩) ∧
      (∀ x, x ∉ targetsOf df.nodes → x ≠ df.output.name → s' x = s x) ∧
      s' df.output.name = s outNode := by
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
  obtain ⟨vo, hvo⟩ := hgood outNode (Or.inr hout)
  obtain ⟨s', h1, h2, h3, h4⟩ := dfg_step df outNode W s ⟨W, vo⟩ hvo hnodup hnoOutT hnoOutRead hW
  exact ⟨s', h1, h2, h3, h4⟩

/--
流水化 RTL 精化定理（roadmap v1.4.1）。

前提：拓撲唯一；運算為算術 / 位元；輸入寬度 W 且與節點目標 / 輸出不衝突；
輸出名不與節點目標衝突且不被節點讀取。

結論：
1. 順序語義 `dfgRun I` 成功，得到 F；
2. 每個週期 t 的軌跡存在，且 cycle(n) ≤ t 時節點暫存器 == F 的節點值；
3. 輸出埠在 cycle(outNode) 之後一拍 == F outNode（組合別名延遲一拍）。
-/
theorem dfgRTL_refine (df : Dataflow) (outNode : SigId) (W : Nat) (I : State)
    (htu : topoUnique df.nodes = true)
    (harith : ∀ m ∈ df.nodes, arithOp m.op = true)
    (hops : ∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∈ inputNames df ∨ x ∈ targetsOf df.nodes)
    (hIin : ∀ x ∈ inputNames df, ∃ v : BitVec W, I x = some ⟨W, v⟩)
    (hin : ∀ x ∈ inputNames df, x ∉ targetsOf df.nodes ∧ x ≠ df.output.name)
    (hout : outNode ∈ targetsOf df.nodes)
    (hnoOutT : df.output.name ∉ targetsOf df.nodes)
    (hnoOutRead : ∀ m ∈ df.nodes, m.lhs ≠ df.output.name ∧ m.rhs ≠ df.output.name)
    (hnodup : (targetsOf df.nodes).Nodup) :
    ∃ F : State, dfgRun I df.nodes = some F ∧
      (∀ t, ∃ s, dfgTrace df outNode W (initState df W I) t = some s ∧
        ∀ n ∈ df.nodes, cycleOf (asap df) n.target ≤ t → s n.target = F n.target) ∧
      (∀ t, ∃ s, dfgTrace df outNode W (initState df W I) (t + 1) = some s ∧
        (cycleOf (asap df) outNode ≤ t → s df.output.name = F outNode)) := by
  have hHI : ∀ m ∈ df.nodes, ∀ x, (x = m.lhs ∨ x = m.rhs) → x ∉ targetsOf df.nodes →
      ∃ v : BitVec W, I x = some ⟨W, v⟩ := by
    intro m hm x hx hxn
    rcases hops m hm x hx with h | h
    · exact hIin x h
    · exact absurd h hxn
  obtain ⟨F, hFrun, hFgood⟩ := dfgRun_good W df.nodes I htu harith hHI
  have hA : ∀ t, ∃ s, dfgTrace df outNode W (initState df W I) t = some s ∧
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
      obtain ⟨s', h1, h2, h3, h4⟩ :=
        step_ok df outNode W I harith hops hIin hout hnoOutT hnoOutRead hnodup s hinS hGS
      refine ⟨s', ?_, ?_, ?_, ?_⟩
      · simp only [dfgTrace, hs]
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
      step_ok df outNode W I harith hops hIin hout hnoOutT hnoOutRead hnodup s hinS hGS
    refine ⟨s', ?_, ?_⟩
    · simp only [dfgTrace, hs]
      exact h1
    · intro hc
      have hout' : outNode ∈ df.nodes.map (fun y => y.target) := hout
      obtain ⟨m, hm, hmo⟩ := List.mem_map.1 hout'
      rw [h4, ← hmo]
      exact hfixS m hm (by rw [hmo]; exact hc)

/-! ## 範例：四輸入加法樹（t1 = a+b, t2 = c+d, t3 = t1+t2） -/

def addTree4 : Dataflow where
  name := "add_tree4_pipe"
  inputs := [ { name := "a", width := 8, dir := .input },
              { name := "b", width := 8, dir := .input },
              { name := "c", width := 8, dir := .input },
              { name := "d", width := 8, dir := .input } ]
  output := { name := "y", width := 8, dir := .output }
  nodes := [ { target := "t1", op := .add, lhs := "a", rhs := "b" },
             { target := "t2", op := .add, lhs := "c", rhs := "d" },
             { target := "t3", op := .add, lhs := "t1", rhs := "t2" } ]

example : topoUnique addTree4.nodes = true := by decide

example : asap addTree4 = [("t3", 2), ("t2", 1), ("t1", 1)] := by decide

example : validSchedule addTree4 (asap addTree4) = true := by decide

example : checkModule (dfgToRtl addTree4 "t3" 8) = none := by rfl

example : (emitVeryl (dfgToRtl addTree4 "t3" 8)).isSome := by rfl

end LeanEDA.HLS
