/-
LeanEDA / HLS — skid buffer 的 RTL 降階與精化（roadmap §2.8 Q8 的組成元件）

暫存器：主槽 (mv, md)、側槽 (sv, sd)。組合輸出：in_ready = ¬sv、out_valid = mv、out_d = md。
接受條件閘控 iv = in_valid ∧ ¬sv（見 `skidStep`，v1.4.7 修正）。
精化：`skidRtl_refine` 對應 `skidStep`（主槽與側槽的 valid 與 data 皆相等）。
-/

import LeanEDA.HLS.SkidOrder
import LeanEDA.HLS.SchedRTL
import LeanEDA.HLS.Fifo4RTL

namespace LeanEDA.HLS

/-- 閘控後的接受 iv = in_valid ∧ ¬sv（非 mux）。 -/
def skIvE : CombExpr := .bin .and (var "in_valid") (.bin .xor (var "sv") (cst 1#1))
/-- 出列 fire = mv ∧ out_ready。 -/
def skFireE : CombExpr := .bin .and (var "mv") (var "out_ready")

def mvReg : RegDecl :=
  { name := "mv", width := 1, resetVal := 0#1, nextExpr := muxE skFireE
      (.bin .or (var "sv") skIvE) (muxE (var "mv") (var "mv") skIvE) }

def mdReg (w : Nat) : RegDecl :=
  { name := "md", width := w, resetVal := 0#w, nextExpr := muxE skFireE
      (muxE (var "sv") (var "sd") (var "in_d")) (muxE (var "mv") (var "md") (var "in_d")) }

def svReg : RegDecl :=
  { name := "sv", width := 1, resetVal := 0#1, nextExpr := muxE skFireE (cst 0#1)
      (.bin .or (.bin .and (var "mv") skIvE) (var "sv")) }

def sdReg (w : Nat) : RegDecl :=
  { name := "sd", width := w, resetVal := 0#w, nextExpr := muxE skFireE
      (muxE (var "sv") (var "in_d") (cst 0#w))
      (muxE (.bin .and (var "mv") skIvE) (var "in_d") (var "sd")) }

/-- skid buffer 的 RTL（寬度 w）。 -/
def skidRtl (w : Nat) : RtlModule where
  name := "skid"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_ready", width := 1, dir := .input },
    { name := "in_ready",  width := 1, dir := .output },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := [
    { target := "in_ready",  expr := .bin .xor (var "sv") (cst 1#1) },
    { target := "out_valid", expr := var "mv" },
    { target := "out_d",     expr := var "md" } ]
  regs := [mvReg, mdReg w, svReg, sdReg w]

example : checkModule (skidRtl 8) = none := by decide

example : emitVeryl (skidRtl 8) |>.isSome := by rfl

/-- 組合階段的存在性與保持（輸出只寫 in_ready / out_valid / out_d）。 -/
theorem comb_skid (w : Nat) (st : State)
    (hmv : ∃ b : BitVec 1, st "mv" = some ⟨1, b⟩) (hsv : ∃ b : BitVec 1, st "sv" = some ⟨1, b⟩)
    (hmd : ∃ d : BitVec w, st "md" = some ⟨w, d⟩) :
    ∃ C, evalCombList st (skidRtl w).combLogic = some C ∧
      ∀ k, k ≠ "in_ready" → k ≠ "out_valid" → k ≠ "out_d" → C k = st k := by
  obtain ⟨bm, hbm⟩ := hmv
  obtain ⟨bs, hbs⟩ := hsv
  obtain ⟨d, hd⟩ := hmd
  refine ⟨setSig (setSig (setSig st "in_ready" ⟨1, bs ^^^ 1#1⟩) "out_valid" ⟨1, bm⟩) "out_d" ⟨w, d⟩,
    ?_, ?_⟩
  · simp [skidRtl, evalCombList, evalExpr, var, cst, hbs, hbm, hd, setSig]
  · intro k h1 h2 h3
    simp [setSig, h1, h2, h3]

theorem skid_names_nodup (w : Nat) : ((skidRtl w).regs.map RegDecl.name).Nodup := by
  simp [skidRtl, mvReg, mdReg, svReg, sdReg]

/-- 精化定理（roadmap §2.8 Q8 的組成元件）：RTL 單步的四個暫存器 == `skidStep` 的對應欄位。 -/
theorem skidRtl_refine (w : Nat) (s : Skid w) (iv : Bool) (din : BitVec w) (orr : Bool) (st : State)
    (hmv : st "mv" = some ⟨1, BitVec.ofBool s.main.v⟩) (hmd : st "md" = some ⟨w, s.main.d⟩)
    (hsv : st "sv" = some ⟨1, BitVec.ofBool s.skid.v⟩) (hsd : st "sd" = some ⟨w, s.skid.d⟩)
    (hiv : st "in_valid" = some ⟨1, BitVec.ofBool iv⟩) (hdin : st "in_d" = some ⟨w, din⟩)
    (hor : st "out_ready" = some ⟨1, BitVec.ofBool orr⟩) :
    ∃ st', stepClock (skidRtl w) st false = some st' ∧
      st' "mv" = some ⟨1, BitVec.ofBool (skidStep iv din orr s).main.v⟩ ∧
      st' "md" = some ⟨w, (skidStep iv din orr s).main.d⟩ ∧
      st' "sv" = some ⟨1, BitVec.ofBool (skidStep iv din orr s).skid.v⟩ ∧
      st' "sd" = some ⟨w, (skidStep iv din orr s).skid.d⟩ := by
  obtain ⟨⟨mv, md⟩, ⟨sv, sd⟩⟩ := s
  simp only at hmv hmd hsv hsd ⊢
  obtain ⟨C, hC, hCk⟩ := comb_skid w st ⟨_, hmv⟩ ⟨_, hsv⟩ ⟨md, hmd⟩
  have c_iv : C "in_valid" = st "in_valid" := hCk _ (by decide) (by decide) (by decide)
  have c_id : C "in_d" = st "in_d" := hCk _ (by decide) (by decide) (by decide)
  have c_or : C "out_ready" = st "out_ready" := hCk _ (by decide) (by decide) (by decide)
  have c_mv : C "mv" = st "mv" := hCk _ (by decide) (by decide) (by decide)
  have c_md : C "md" = st "md" := hCk _ (by decide) (by decide) (by decide)
  have c_sv : C "sv" = st "sv" := hCk _ (by decide) (by decide) (by decide)
  have c_sd : C "sd" = st "sd" := hCk _ (by decide) (by decide) (by decide)
  obtain ⟨F, hS, hFr⟩ := step_regs_get (skidRtl w) st C hC (skid_names_nodup w) (by
    intro r hr
    simp only [skidRtl, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [mvReg, mdReg, svReg, sdReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit,
        BitVec.ofBool, c_iv, c_id, c_or, c_mv, c_md, c_sv, c_sd, hiv, hdin, hor, hmv, hmd, hsv, hsd])
  refine ⟨F, hS, ?_, ?_, ?_, ?_⟩
  · rw [show F "mv" = nextRegVal C mvReg false from hFr mvReg (by simp [skidRtl])]
    cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [mvReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
        c_iv, c_or, c_mv, c_sv, hiv, hor, hmv, hsv, skidStep]
  · rw [show F "md" = nextRegVal C (mdReg w) false from hFr (mdReg w) (by simp [skidRtl])]
    cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [mdReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
        c_iv, c_id, c_or, c_mv, c_md, c_sv, c_sd, hiv, hdin, hor, hmv, hmd, hsv, hsd, skidStep]
  · rw [show F "sv" = nextRegVal C svReg false from hFr svReg (by simp [skidRtl])]
    cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [svReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
        c_iv, c_or, c_mv, c_sv, hiv, hor, hmv, hsv, skidStep]
  · rw [show F "sd" = nextRegVal C (sdReg w) false from hFr (sdReg w) (by simp [skidRtl])]
    cases mv <;> cases sv <;> cases iv <;> cases orr <;>
      simp [sdReg, nextRegVal, evalExpr, muxE, skFireE, skIvE, var, cst, asBit, BitVec.ofBool,
        c_iv, c_id, c_or, c_mv, c_sv, c_sd, hiv, hdin, hor, hmv, hsv, hsd, skidStep]

end LeanEDA.HLS
