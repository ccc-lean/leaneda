/-
LeanEDA / HLS — 組成路徑的精化（roadmap2.x v2.2.0，C1 `pathRtl_refine`）

`pathRtlG w`：與 `pathRtl`（PathRTL.lean）相同的組合與更名，但 FIFO 暫存器取自通用深度的 `fvRegG 4` / `fdRegG 4 w`
（使 FIFO 的次態可直接沿用 `GenFifoRTL` 的逐暫存器引理）。

精化關係 `RP`：FIFO 部分為 `GF 4`（完整對應）；skid 部分只要求「可觀察」的對應：
- mv、sv 必須相等（Bool 位元）；
- md（sd）只在 mv（sv）為真時與抽象的主槽（側槽）資料相等。

理由：FIFO 空時 `fd0` 無定義，而抽象的 `cStep` 以 `headD din` 餵給 skid；兩者只在不可觀察的位置不同。
-/

import LeanEDA.HLS.GenFifoRTL
import LeanEDA.HLS.PathRTL
import LeanEDA.HLS.CompOrder

namespace LeanEDA.HLS

/-- 組成路徑（通用 FIFO 暫存器版）。 -/
def pathRtlG (w : Nat) : RtlModule where
  name := "path4g_skid"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := pathComb
  regs := (((List.range 4).map (fvRegG 4)) ++ ((List.range 4).map (fdRegG 4 w))).map (renameReg σF)
    ++ [mvReg, mdReg w, svReg, sdReg w].map (renameReg σS)

/-- 可觀察的精化關係（新狀態的 FIFO 與 skid 部分）。 -/
def RP (w : Nat) (S : State) (q : FifoN w) (s : Skid w) (iv : Bool) (din : BitVec w) (orr : Bool) : Prop :=
  GF 4 w S q iv din orr ∧
  S "mv" = some ⟨1, BitVec.ofBool s.main.v⟩ ∧ S "sv" = some ⟨1, BitVec.ofBool s.skid.v⟩ ∧
  (∃ v : (Σ w' : Nat, BitVec w'), S "md" = some v ∧ v.1 = w) ∧
  (∃ v : (Σ w' : Nat, BitVec w'), S "sd" = some v ∧ v.1 = w) ∧
  (s.main.v = true → S "md" = some ⟨w, s.main.d⟩) ∧
  (s.skid.v = true → S "sd" = some ⟨w, s.skid.d⟩)

/-! ## skid 暫存器的次態（以 Y 為輸入狀態；Y 的 md/sd 只在有效時受約束） -/

theorem skid_mv_nv (w : Nat) (Y : State) (s : Skid w) (iv : Bool) (d : BitVec w) (orr : Bool)
    (hiv : Y "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : Y "in_d" = some ⟨w, d⟩)
    (hor : Y "out_ready" = some ⟨1, BitVec.ofBool orr⟩)
    (hmv : Y "mv" = some ⟨1, BitVec.ofBool s.main.v⟩)
    (hsv : Y "sv" = some ⟨1, BitVec.ofBool s.skid.v⟩) :
    nextRegVal Y mvReg false = some ⟨1, BitVec.ofBool (skidStep iv d orr s).main.v⟩ := by
  obtain ⟨⟨mv, md⟩, ⟨sv, sd⟩⟩ := s
  cases mv <;> cases sv <;> cases iv <;> cases orr <;>
    simp [mvReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
      hiv, hor, hmv, hsv, skidStep]

theorem skid_sv_nv (w : Nat) (Y : State) (s : Skid w) (iv : Bool) (d : BitVec w) (orr : Bool)
    (hiv : Y "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : Y "in_d" = some ⟨w, d⟩)
    (hor : Y "out_ready" = some ⟨1, BitVec.ofBool orr⟩)
    (hmv : Y "mv" = some ⟨1, BitVec.ofBool s.main.v⟩)
    (hsv : Y "sv" = some ⟨1, BitVec.ofBool s.skid.v⟩) :
    nextRegVal Y svReg false = some ⟨1, BitVec.ofBool (skidStep iv d orr s).skid.v⟩ := by
  obtain ⟨⟨mv, md⟩, ⟨sv, sd⟩⟩ := s
  cases mv <;> cases sv <;> cases iv <;> cases orr <;>
    simp [svReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
      hiv, hor, hmv, hsv, skidStep]

/-- 主槽資料次態的顯式值（與 `mdReg` 的 mux 結構一致）。 -/
def mdW {w : Nat} (mv sv iv orr : Bool) (md0 sd0 d : BitVec w) : BitVec w :=
  if (mv && orr) then (if sv then sd0 else d) else (if mv then md0 else d)

/-- 側槽資料次態的顯式值（與 `sdReg` 的 mux 結構一致）。 -/
def sdW {w : Nat} (mv sv iv orr : Bool) (md0 sd0 d : BitVec w) : BitVec w :=
  if (mv && orr) then (if sv then d else 0#w) else (if (mv && (iv && !sv)) then d else sd0)

theorem skid_md_nv (w : Nat) (Y : State) (s : Skid w) (iv : Bool) (d : BitVec w) (orr : Bool)
    (hiv : Y "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : Y "in_d" = some ⟨w, d⟩)
    (hor : Y "out_ready" = some ⟨1, BitVec.ofBool orr⟩)
    (hmv : Y "mv" = some ⟨1, BitVec.ofBool s.main.v⟩)
    (hsv : Y "sv" = some ⟨1, BitVec.ofBool s.skid.v⟩)
    (hmd : s.main.v = true → Y "md" = some ⟨w, s.main.d⟩)
    (hsd : s.skid.v = true → Y "sd" = some ⟨w, s.skid.d⟩) :
    nextRegVal Y (mdReg w) false = some ⟨w, mdW s.main.v s.skid.v iv orr s.main.d s.skid.d d⟩ ∧
      ((skidStep iv d orr s).main.v = true → mdW s.main.v s.skid.v iv orr s.main.d s.skid.d d
        = (skidStep iv d orr s).main.d) := by
  obtain ⟨⟨mv, md0⟩, ⟨sv, sd0⟩⟩ := s
  simp only at hmd hsd hmv hsv ⊢
  constructor
  · cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [mdReg, mdW, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
        hiv, hdin, hor, hmv, hsv, hmd, hsd]
  · cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [mdW, skidStep, hmd, hsd]

theorem skid_sd_nv (w : Nat) (Y : State) (s : Skid w) (iv : Bool) (d : BitVec w) (orr : Bool)
    (hiv : Y "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : Y "in_d" = some ⟨w, d⟩)
    (hor : Y "out_ready" = some ⟨1, BitVec.ofBool orr⟩)
    (hmv : Y "mv" = some ⟨1, BitVec.ofBool s.main.v⟩)
    (hsv : Y "sv" = some ⟨1, BitVec.ofBool s.skid.v⟩)
    (sdv : BitVec w) (hsd : Y "sd" = some ⟨w, sdv⟩) (hsdS : s.skid.v = true → sdv = s.skid.d) :
    nextRegVal Y (sdReg w) false = some ⟨w, sdW s.main.v s.skid.v iv orr s.main.d sdv d⟩ ∧
      ((skidStep iv d orr s).skid.v = true → sdW s.main.v s.skid.v iv orr s.main.d sdv d
        = (skidStep iv d orr s).skid.d) := by
  obtain ⟨⟨mv, md0⟩, ⟨sv, sd0⟩⟩ := s
  simp only at hmv hsv ⊢
  constructor
  · cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [sdReg, sdW, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
        hiv, hdin, hor, hmv, hsv, hsd]
  · cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [sdW, skidStep, hsdS]

/-- 出列輸入的無關性：`in_valid` 為真時資料須相同；否則主槽／側槽的資料只在無效時變化（不可觀察）。 -/
theorem skid_obs {w : Nat} (s : Skid w) (iv : Bool) (d1 d2 : BitVec w) (orr : Bool)
    (h : iv = true → d1 = d2) :
    (skidStep iv d1 orr s).main.v = (skidStep iv d2 orr s).main.v ∧
    (skidStep iv d1 orr s).skid.v = (skidStep iv d2 orr s).skid.v ∧
    ((skidStep iv d1 orr s).main.v = true →
      (skidStep iv d1 orr s).main.d = (skidStep iv d2 orr s).main.d) ∧
    ((skidStep iv d1 orr s).skid.v = true →
      (skidStep iv d1 orr s).skid.d = (skidStep iv d2 orr s).skid.d) := by
  obtain ⟨⟨mv, md⟩, ⟨sv, sd⟩⟩ := s
  cases iv with
  | true =>
    have e := h rfl
    subst e
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | false =>
    cases mv <;> cases sv <;> cases orr <;> simp [skidStep]

/-- 組成路徑的組合階段：rdy_f、v_s、d_s 的值，以及其餘名稱不變。 -/
theorem path_comb (w : Nat) (S : State) (q : FifoN w) (s : Skid w) (iv : Bool) (din : BitVec w)
    (orr : Bool) (h : RP w S q s iv din orr) (hL : q.length ≤ 4) :
    ∃ Cm, evalCombList S pathComb = some Cm ∧
      Cm "rdy_f" = some ⟨1, BitVec.ofBool (!s.skid.v)⟩ ∧
      Cm "v_s" = some ⟨1, BitVec.ofBool (decide (0 < q.length))⟩ ∧
      (∃ d0 : BitVec w, Cm "d_s" = some ⟨w, d0⟩ ∧ S (fdName 0) = some ⟨w, d0⟩) ∧
      (∀ k, k ≠ "rdy_f" → k ≠ "v_s" → k ≠ "d_s" → k ≠ "in_ready" → k ≠ "out_valid" → k ≠ "out_d" →
        Cm k = S k) := by
  have hor : S "out_ready" = some ⟨1, BitVec.ofBool orr⟩ := h.1.2.2.2.2.2
  obtain ⟨⟨hfv, hfdW, -, -, -, -⟩, hmv, hsv, ⟨vmd, hmd, -⟩, -, -, -⟩ := h
  have hf0 : S "fv0" = some ⟨1, BitVec.ofBool (decide (0 < q.length))⟩ := hfv 0 (by decide)
  have hf3 : S "fv3" = some ⟨1, BitVec.ofBool (decide (3 < q.length))⟩ := hfv 3 (by decide)
  obtain ⟨⟨w', d0⟩, hd0, hw'⟩ := hfdW 0 (by decide)
  simp only at hw'
  subst hw'
  have hd0' : S "fd0" = some ⟨w', d0⟩ := hd0
  have ea : evalExpr S (.bin .xor (var "sv") (cst 1#1)) = some ⟨1, BitVec.ofBool (!s.skid.v)⟩ := by
    simp [evalExpr, var, cst, hsv, bnot1]
  have eb : evalExpr (setSig S "rdy_f" ⟨1, BitVec.ofBool (!s.skid.v)⟩) (var "fv0")
      = some ⟨1, BitVec.ofBool (decide (0 < q.length))⟩ := by
    simp [evalExpr, var, setSig, hf0]
  have ec : evalExpr (setSig (setSig S "rdy_f" ⟨1, BitVec.ofBool (!s.skid.v)⟩) "v_s"
      ⟨1, BitVec.ofBool (decide (0 < q.length))⟩) (var "fd0") = some ⟨w', d0⟩ := by
    simp [evalExpr, var, setSig, hd0']
  have ed : evalExpr (setSig (setSig (setSig S "rdy_f" ⟨1, BitVec.ofBool (!s.skid.v)⟩) "v_s"
      ⟨1, BitVec.ofBool (decide (0 < q.length))⟩) "d_s" ⟨w', d0⟩)
      (renameE σF (.bin .or (.bin .xor (var "fv3") (cst 1#1)) (.bin .and (var "fv0") (var "out_ready"))))
      = some ⟨1, BitVec.ofBool ((!decide (3 < q.length)) || (decide (0 < q.length) && !s.skid.v))⟩ := by
    rw [evalExpr_rename]
    simp [evalExpr, var, cst, σF, setSig, hf0, hf3, hor, bnot1, bor1, band1]
  refine ⟨setSig (setSig (setSig (setSig (setSig (setSig S "rdy_f" ⟨1, BitVec.ofBool (!s.skid.v)⟩)
      "v_s" ⟨1, BitVec.ofBool (decide (0 < q.length))⟩) "d_s" ⟨w', d0⟩)
      "in_ready" ⟨1, BitVec.ofBool ((!decide (3 < q.length)) || (decide (0 < q.length) && !s.skid.v))⟩)
      "out_valid" ⟨1, BitVec.ofBool s.main.v⟩) "out_d" vmd, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pathComb, evalCombList]
    rw [ea]
    simp only [Bind.bind, Option.bind]
    rw [eb]
    simp only [Option.bind]
    rw [ec]
    simp only [Option.bind]
    rw [ed]
    simp only [Option.bind]
    simp [evalExpr, var, setSig, hmv, hmd]
  · simp [setSig]
  · simp [setSig]
  · exact ⟨d0, by simp [setSig], hd0'⟩
  · intro k h1 h2 h3 h4 h5 h6
    simp [setSig, h1, h2, h3, h4, h5, h6]

/-! ## 輔助引理 -/

theorem fvName_head (j : Nat) : (fvName j).toList.head? = some 'f' := by
  simp [fvName]

theorem fdName_head (j : Nat) : (fdName j).toList.head? = some 'f' := by
  simp [fdName]

theorem fvName_ne_of (j : Nat) (x : SigId) (hx : x.toList.head? ≠ some 'f') : fvName j ≠ x := by
  intro h; subst h; exact hx (fvName_head j)

theorem fdName_ne_of (j : Nat) (x : SigId) (hx : x.toList.head? ≠ some 'f') : fdName j ≠ x := by
  intro h; subst h; exact hx (fdName_head j)

theorem σF_fv (j : Nat) : σF (fvName j) = fvName j := by
  unfold σF
  rw [if_neg (fvName_ne_of j "out_ready" (by decide))]

theorem σF_fd (j : Nat) : σF (fdName j) = fdName j := by
  unfold σF
  rw [if_neg (fdName_ne_of j "out_ready" (by decide))]

theorem skidInReady_eq {w : Nat} (s : Skid w) : skidInReady s = !s.skid.v := rfl

theorem decide_pos_eq {w : Nat} (q : FifoN w) : decide (0 < q.length) = !q.isEmpty := by
  cases q <;> simp

theorem headD_eq_getD {w : Nat} (q : FifoN w) (d : BitVec w) (h : 0 < q.length) :
    q.headD d = q.getD 0 d := by
  cases q with
  | nil => simp at h
  | cons x t => simp

/-- 組成路徑暫存器的成員分類。 -/
theorem mem_pathG (w : Nat) (r : RegDecl) (hr : r ∈ (pathRtlG w).regs) :
    (∃ i, i < 4 ∧ r = renameReg σF (fvRegG 4 i)) ∨ (∃ i, i < 4 ∧ r = renameReg σF (fdRegG 4 w i)) ∨
    r = renameReg σS mvReg ∨ r = renameReg σS (mdReg w) ∨ r = renameReg σS svReg ∨
    r = renameReg σS (sdReg w) := by
  unfold pathRtlG at hr
  simp only at hr
  rcases List.mem_append.1 hr with h1 | h2
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
    rcases List.mem_append.1 ha with h3 | h4
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h3
      exact Or.inl ⟨i, List.mem_range.1 hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h4
      exact Or.inr (Or.inl ⟨i, List.mem_range.1 hi, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- 組成路徑的暫存器名稱互異。 -/
theorem pathG_names_nodup (w : Nat) : ((pathRtlG w).regs.map RegDecl.name).Nodup := by
  have e : (pathRtlG w).regs.map RegDecl.name
      = (List.range 4).map fvName ++ (List.range 4).map fdName ++ ["mv", "md", "sv", "sd"] := by
    simp [pathRtlG, fvRegG, fdRegG, renameReg, mvReg, mdReg, svReg, sdReg, List.map_append,
      List.map_map, Function.comp_def]
  have h1 : ((List.range 4).map fvName).Nodup :=
    List.Pairwise.map fvName (fun a b hab h => hab (fvName_inj h)) List.nodup_range
  have h2 : ((List.range 4).map fdName).Nodup :=
    List.Pairwise.map fdName (fun a b hab h => hab (fdName_inj h)) List.nodup_range
  have h3 : (["mv", "md", "sv", "sd"] : List SigId).Nodup := by decide
  have d12 : ∀ x ∈ (List.range 4).map fvName, ∀ y ∈ (List.range 4).map fdName, x ≠ y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact fvName_ne_fdName i k
  have d3 : ∀ x ∈ (List.range 4).map fvName ++ (List.range 4).map fdName,
      ∀ y ∈ (["mv", "md", "sv", "sd"] : List SigId), x ≠ y := by
    intro x hx y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      rcases hy with rfl | rfl | rfl | rfl <;> exact fvName_ne_of i _ (by decide)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      rcases hy with rfl | rfl | rfl | rfl <;> exact fdName_ne_of i _ (by decide)
  rw [e]
  exact List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, d12⟩, h3, d3⟩

theorem getD_nonempty {w : Nat} (q : FifoN w) (d d' : BitVec w) (h : 0 < q.length) :
    q.getD 0 d = q.getD 0 d' := by
  cases q with
  | nil => simp at h
  | cons x t => simp

/-- 組成路徑的精化（roadmap2.x C1）：關係 `RP` 在一步後成立，且結果對應 `cStep`
（FIFO 以 `fifoNStep 4` 與 `skidInReady` 接受；skid 以 `skidStep (!isEmpty) (headD din)`）。 -/
theorem pathG_refine (w : Nat) (q : FifoN w) (hL : q.length ≤ 4) (s : Skid w) (S : State)
    (iv : Bool) (din : BitVec w) (orr : Bool) (h : RP w S q s iv din orr) :
    ∃ S', stepClock (pathRtlG w) S false = some S' ∧
      RP w S' (fifoNStep 4 iv din (skidInReady s) q) (skidStep (!q.isEmpty) (q.headD din) orr s) iv din orr := by
  have hor : S "out_ready" = some ⟨1, BitVec.ofBool orr⟩ := h.1.2.2.2.2.2
  obtain ⟨Cm, hC, hrdy, hvs, ⟨d0, hdS, hfd0S⟩, hCk⟩ := path_comb w S q s iv din orr h hL
  obtain ⟨hGF, hmv, hsv, ⟨vmd, hmd, hmdw⟩, ⟨vsd, hsd, hsdw⟩, hmdI, hsdI⟩ := h
  obtain ⟨hfv, hfdW, hfdV, hiv, hdin, -⟩ := hGF
  -- 組合階段不改變的名稱
  have cfv : ∀ j, Cm (fvName j) = S (fvName j) := fun j =>
    hCk _ (fvName_ne_of j _ (by decide)) (fvName_ne_of j _ (by decide)) (fvName_ne_of j _ (by decide))
      (fvName_ne_of j _ (by decide)) (fvName_ne_of j _ (by decide)) (fvName_ne_of j _ (by decide))
  have cfd : ∀ j, Cm (fdName j) = S (fdName j) := fun j =>
    hCk _ (fdName_ne_of j _ (by decide)) (fdName_ne_of j _ (by decide)) (fdName_ne_of j _ (by decide))
      (fdName_ne_of j _ (by decide)) (fdName_ne_of j _ (by decide)) (fdName_ne_of j _ (by decide))
  have civ : Cm "in_valid" = S "in_valid" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cid : Cm "in_d" = S "in_d" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cor : Cm "out_ready" = S "out_ready" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cmv : Cm "mv" = S "mv" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cmd : Cm "md" = S "md" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have csv : Cm "sv" = S "sv" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have csd : Cm "sd" = S "sd" := hCk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- 更名的映射
  have sF_or : σF "out_ready" = "rdy_f" := by unfold σF; rw [if_pos rfl]
  have sF_iv : σF "in_valid" = "in_valid" := by unfold σF; rw [if_neg (by decide)]
  have sF_id : σF "in_d" = "in_d" := by unfold σF; rw [if_neg (by decide)]
  have sS_iv : σS "in_valid" = "v_s" := by unfold σS; rw [if_pos rfl]
  have sS_id : σS "in_d" = "d_s" := by unfold σS; rw [if_neg (by decide), if_pos rfl]
  have sS_or : σS "out_ready" = "out_ready" := by unfold σS; rw [if_neg (by decide), if_neg (by decide)]
  have sS_mv : σS "mv" = "mv" := by unfold σS; rw [if_neg (by decide), if_neg (by decide)]
  have sS_md : σS "md" = "md" := by unfold σS; rw [if_neg (by decide), if_neg (by decide)]
  have sS_sv : σS "sv" = "sv" := by unfold σS; rw [if_neg (by decide), if_neg (by decide)]
  have sS_sd : σS "sd" = "sd" := by unfold σS; rw [if_neg (by decide), if_neg (by decide)]
  -- FIFO 視圖 X 與 skid 視圖 Y
  have hX_or : Cm (σF "out_ready") = some ⟨1, BitVec.ofBool (!s.skid.v)⟩ := by rw [sF_or]; exact hrdy
  have hX_iv : Cm (σF "in_valid") = some ⟨1, BitVec.ofBool iv⟩ := by rw [sF_iv, civ]; exact hiv
  have hX_id : Cm (σF "in_d") = some ⟨w, din⟩ := by rw [sF_id, cid]; exact hdin
  have hGX : GF 4 w (fun k => Cm (σF k)) q iv din (!s.skid.v) := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hX_iv, hX_id, hX_or⟩
    · show Cm (σF (fvName j)) = _
      rw [σF_fv, cfv]; exact hfv j hj
    · obtain ⟨v, hv, hvw⟩ := hfdW j hj
      refine ⟨v, ?_, hvw⟩
      show Cm (σF (fdName j)) = _
      rw [σF_fd, cfd]; exact hv
    · show Cm (σF (fdName j)) = _
      rw [σF_fd, cfd]; exact hfdV j hj
  have hY_iv : Cm (σS "in_valid") = some ⟨1, BitVec.ofBool (decide (0 < q.length))⟩ := by rw [sS_iv]; exact hvs
  have hY_id : Cm (σS "in_d") = some ⟨w, d0⟩ := by rw [sS_id]; exact hdS
  have hY_or : Cm (σS "out_ready") = some ⟨1, BitVec.ofBool orr⟩ := by rw [sS_or, cor]; exact hor
  have hY_mv : Cm (σS "mv") = some ⟨1, BitVec.ofBool s.main.v⟩ := by rw [sS_mv, cmv]; exact hmv
  have hY_sv : Cm (σS "sv") = some ⟨1, BitVec.ofBool s.skid.v⟩ := by rw [sS_sv, csv]; exact hsv
  have hY_md : s.main.v = true → Cm (σS "md") = some ⟨w, s.main.d⟩ := fun hm => by
    rw [sS_md, cmd]; exact hmdI hm
  obtain ⟨⟨w2, sdv⟩, hvsd, hw2⟩ : ∃ v : (Σ w' : Nat, BitVec w'), S "sd" = some v ∧ v.1 = w := ⟨vsd, hsd, hsdw⟩
  simp only at hw2
  subst hw2
  have hY_sd : Cm (σS "sd") = some ⟨w2, sdv⟩ := by rw [sS_sd, csd]; exact hvsd
  have hsdS : s.skid.v = true → sdv = s.skid.d := fun hs => by
    have h' := hsdI hs
    rw [hvsd] at h'
    simpa using h'
  have hY_sd' : s.skid.v = true → Cm (σS "sd") = some ⟨w2, s.skid.d⟩ := fun hs => by
    rw [sS_sd, csd]; exact hsdI hs
  -- 暫存器的次態值
  have hex : ∀ r ∈ (pathRtlG w2).regs, (nextRegVal Cm r false).isSome = true := by
    intro r hr
    rcases mem_pathG w2 r hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [nextRegVal_rename σF Cm (fvRegG 4 i) rfl, fv_nv 4 w2 _ q iv din (!s.skid.v) hGX (by decide) hL i]
      rfl
    · obtain ⟨v, hv, hvw⟩ := data_w 4 w2 _ q iv din (!s.skid.v) hGX hL i
      rw [nextRegVal_rename σF Cm (fdRegG 4 w2 i) rfl, nv_eq _ _ v rfl hv hvw]
      rfl
    · rw [nextRegVal_rename σS Cm mvReg rfl,
        skid_mv_nv w2 (fun k => Cm (σS k)) s _ d0 orr hY_iv hY_id hY_or hY_mv hY_sv]
      rfl
    · rw [nextRegVal_rename σS Cm (mdReg w2) rfl,
        (skid_md_nv w2 (fun k => Cm (σS k)) s _ d0 orr hY_iv hY_id hY_or hY_mv hY_sv hY_md hY_sd').1]
      rfl
    · rw [nextRegVal_rename σS Cm svReg rfl,
        skid_sv_nv w2 (fun k => Cm (σS k)) s _ d0 orr hY_iv hY_id hY_or hY_mv hY_sv]
      rfl
    · rw [nextRegVal_rename σS Cm (sdReg w2) rfl,
        (skid_sd_nv w2 (fun k => Cm (σS k)) s _ d0 orr hY_iv hY_id hY_or hY_mv hY_sv sdv hY_sd hsdS).1]
      rfl
  obtain ⟨F, hF, hFr⟩ := step_regs_get (pathRtlG w2) S Cm hC (pathG_names_nodup w2) hex
  refine ⟨F, hF, ?_⟩
  -- 輸入名稱不變
  have hupd : updateRegs Cm false (pathRtlG w2).regs Cm = some F := by
    have hC' : evalCombList S (pathRtlG w2).combLogic = some Cm := hC
    unfold stepClock at hF; rw [hC'] at hF; exact hF
  have nin : ∀ r ∈ (pathRtlG w2).regs, r.name ≠ "in_valid" ∧ r.name ≠ "in_d" ∧ r.name ≠ "out_ready" := by
    intro r hr
    rcases mem_pathG w2 r hr with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨fvName_ne_of i _ (by decide), fvName_ne_of i _ (by decide), fvName_ne_of i _ (by decide)⟩
    · exact ⟨fdName_ne_of i _ (by decide), fdName_ne_of i _ (by decide), fdName_ne_of i _ (by decide)⟩
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by simp [renameReg, mdReg], by simp [renameReg, mdReg], by simp [renameReg, mdReg]⟩
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by simp [renameReg, sdReg], by simp [renameReg, sdReg], by simp [renameReg, sdReg]⟩
  have hin : ∀ k, (∀ r ∈ (pathRtlG w2).regs, r.name ≠ k) → F k = Cm k :=
    fun k hk => updateRegs_other Cm _ Cm F k hupd hk
  have Fiv : F "in_valid" = some ⟨1, BitVec.ofBool iv⟩ :=
    (hin _ (fun r hr => (nin r hr).1)).trans (civ.trans hiv)
  have Fid : F "in_d" = some ⟨w2, din⟩ :=
    (hin _ (fun r hr => (nin r hr).2.1)).trans (cid.trans hdin)
  have For : F "out_ready" = some ⟨1, BitVec.ofBool orr⟩ :=
    (hin _ (fun r hr => (nin r hr).2.2)).trans (cor.trans hor)
  -- 成員
  have mFv : ∀ j, j < 4 → renameReg σF (fvRegG 4 j) ∈ (pathRtlG w2).regs := fun j hj => by
    unfold pathRtlG
    exact List.mem_append_left _ (List.mem_map.2 ⟨fvRegG 4 j,
      List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), rfl⟩)
  have mFd : ∀ j, j < 4 → renameReg σF (fdRegG 4 w2 j) ∈ (pathRtlG w2).regs := fun j hj => by
    unfold pathRtlG
    exact List.mem_append_left _ (List.mem_map.2 ⟨fdRegG 4 w2 j,
      List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), rfl⟩)
  have mMv : renameReg σS mvReg ∈ (pathRtlG w2).regs := by
    unfold pathRtlG; simp
  have mMd : renameReg σS (mdReg w2) ∈ (pathRtlG w2).regs := by
    unfold pathRtlG; simp
  have mSv : renameReg σS svReg ∈ (pathRtlG w2).regs := by
    unfold pathRtlG; simp
  have mSd : renameReg σS (sdReg w2) ∈ (pathRtlG w2).regs := by
    unfold pathRtlG; simp
  -- 次態的 FIFO 部分
  have eIV : decide (0 < q.length) = !q.isEmpty := decide_pos_eq q
  have hFfv : ∀ j, j < 4 → F (fvName j) = some ⟨1, BitVec.ofBool (decide (j < (fifoNStep 4 iv din (!s.skid.v) q).length))⟩ := by
    intro j hj
    have := hFr _ (mFv j hj)
    rw [show (renameReg σF (fvRegG 4 j)).name = fvName j from rfl] at this
    rw [this, nextRegVal_rename σF Cm (fvRegG 4 j) rfl, fv_nv 4 w2 _ q iv din (!s.skid.v) hGX (by decide) hL j]
  have hFfd_w : ∀ j, j < 4 → ∃ v : (Σ w' : Nat, BitVec w'), F (fdName j) = some v ∧ v.1 = w2 := by
    intro j hj
    obtain ⟨v, hv, hvw⟩ := data_w 4 w2 (fun k => Cm (σF k)) q iv din (!s.skid.v) hGX hL j
    refine ⟨v, ?_, hvw⟩
    have := hFr _ (mFd j hj)
    rw [show (renameReg σF (fdRegG 4 w2 j)).name = fdName j from rfl] at this
    rw [this, nextRegVal_rename σF Cm (fdRegG 4 w2 j) rfl, nv_eq _ _ v rfl hv hvw]
  have hFfd_val : ∀ j, j < (fifoNStep 4 iv din (!s.skid.v) q).length →
      F (fdName j) = some ⟨w2, (fifoNStep 4 iv din (!s.skid.v) q).getD j (0#w2)⟩ := by
    intro j hj
    have hj4 : j < 4 := Nat.lt_of_lt_of_le hj (len_le 4 w2 (by decide) q iv din (!s.skid.v) hL)
    have := hFr _ (mFd j hj4)
    rw [show (renameReg σF (fdRegG 4 w2 j)).name = fdName j from rfl] at this
    rw [this, nextRegVal_rename σF Cm (fdRegG 4 w2 j) rfl,
      data_nv 4 w2 _ q iv din (!s.skid.v) hGX (by decide) hL j hj4 hj]
  have hGF'' : GF 4 w2 F (fifoNStep 4 iv din (skidInReady s) q) iv din orr :=
    ⟨fun j hj => hFfv j hj, fun j hj => hFfd_w j hj, fun j hj => hFfd_val j hj, Fiv, Fid, For⟩
  -- 側槽／主槽的可觀察對應（以 headD 版本的抽象為準）
  have eIV : decide (0 < q.length) = !q.isEmpty := decide_pos_eq q
  have hobs := skid_obs s (!q.isEmpty) d0 (q.headD din) orr (fun hne => by
    have hpos : 0 < q.length := by
      cases q with
      | nil => simp at hne
      | cons x t => simp
    have h0 := hfdV 0 hpos
    rw [hfd0S] at h0
    have hd : d0 = q.getD 0 (0#w2) := by
      simpa using Option.some.inj h0
    rw [headD_eq_getD q din hpos, hd, getD_nonempty q _ din hpos])
  -- 主槽有效位
  have hmvN := skid_mv_nv w2 (fun k => Cm (σS k)) s (decide (0 < q.length)) d0 orr hY_iv hY_id hY_or hY_mv hY_sv
  rw [eIV] at hmvN
  have hsvN := skid_sv_nv w2 (fun k => Cm (σS k)) s (decide (0 < q.length)) d0 orr hY_iv hY_id hY_or hY_mv hY_sv
  rw [eIV] at hsvN
  have hF_mv : F "mv" = some ⟨1, BitVec.ofBool (skidStep (!q.isEmpty) (q.headD din) orr s).main.v⟩ := by
    have := hFr (renameReg σS mvReg) mMv
    rw [show (renameReg σS mvReg).name = "mv" from rfl] at this
    rw [this, nextRegVal_rename σS Cm mvReg rfl, hmvN, hobs.1]
  have hF_sv : F "sv" = some ⟨1, BitVec.ofBool (skidStep (!q.isEmpty) (q.headD din) orr s).skid.v⟩ := by
    have := hFr (renameReg σS svReg) mSv
    rw [show (renameReg σS svReg).name = "sv" from rfl] at this
    rw [this, nextRegVal_rename σS Cm svReg rfl, hsvN, hobs.2.1]
  -- 主槽資料
  have hmdN := skid_md_nv w2 (fun k => Cm (σS k)) s (decide (0 < q.length)) d0 orr hY_iv hY_id hY_or hY_mv hY_sv
    hY_md hY_sd'
  rw [eIV] at hmdN
  have hF_md : F "md" = some ⟨w2, mdW s.main.v s.skid.v (!q.isEmpty) orr s.main.d s.skid.d d0⟩ := by
    have := hFr (renameReg σS (mdReg w2)) mMd
    rw [show (renameReg σS (mdReg w2)).name = "md" from rfl] at this
    rw [this, nextRegVal_rename σS Cm (mdReg w2) rfl, hmdN.1]
  -- 側槽資料
  have hsdN := skid_sd_nv w2 (fun k => Cm (σS k)) s (decide (0 < q.length)) d0 orr hY_iv hY_id hY_or hY_mv hY_sv
    sdv hY_sd hsdS
  rw [eIV] at hsdN
  have hF_sd : F "sd" = some ⟨w2, sdW s.main.v s.skid.v (!q.isEmpty) orr s.main.d sdv d0⟩ := by
    have := hFr (renameReg σS (sdReg w2)) mSd
    rw [show (renameReg σS (sdReg w2)).name = "sd" from rfl] at this
    rw [this, nextRegVal_rename σS Cm (sdReg w2) rfl, hsdN.1]
  refine ⟨hGF'', hF_mv, hF_sv, ⟨_, hF_md, rfl⟩, ⟨_, hF_sd, rfl⟩, ?_, ?_⟩
  · intro hm
    have h1 := hmdN.2 (hobs.1.trans hm)
    have h2 := hobs.2.2.1 (hobs.1.trans hm)
    rw [hF_md, h1.trans h2]
  · intro hs
    have h1 := hsdN.2 (hobs.2.1.trans hs)
    have h2 := hobs.2.2.2 (hobs.2.1.trans hs)
    rw [hF_sd, h1.trans h2]

/-- 具體實例：8 位元組成路徑。 -/
example : checkModule (pathRtlG 8) = none := by decide
example : emitVeryl (pathRtlG 8) |>.isSome := by rfl

end LeanEDA.HLS
