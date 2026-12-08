/-
LeanEDA / HLS — 任意組合函數段的 RTL 降階（roadmap §2.8 Q8；承接 §3.2 `combStage`）

`combStageRtl w e`：valid 直通、資料經組合運算式 `e`（讀 in_d）產生 out_d（零延遲、無暫存器）。
精化 `combStageRtl_refine`：單步（組合）輸出 out_d == `evalExpr st e`，out_valid == in_valid；
與語義 `combStage`（`Handshake.lean`）一致：`combStage f inValid din = (inValid, f din)`。
-/

import LeanEDA.HLS.Handshake

namespace LeanEDA.HLS

/-- 組合函數段的 RTL（無暫存器；`e` 只讀 in_d）。 -/
def combStageRtl (w : Nat) (e : CombExpr) : RtlModule where
  name := "comb_stage"
  syncReset := true
  ports := [
    { name := "in_valid",  width := 1, dir := .input },
    { name := "in_d",      width := w, dir := .input },
    { name := "out_valid", width := 1, dir := .output },
    { name := "out_d",     width := w, dir := .output } ]
  combLogic := [
    { target := "out_valid", expr := var "in_valid" },
    { target := "out_d", expr := e } ]

/--
精化（組合）：若 `e` 在輸入狀態下可求值（且只讀 in_d），則 `combStageRtl` 的組合階段成功，
out_valid == in_valid，out_d == `evalExpr st e`。
-/
theorem combStageRtl_refine (w : Nat) (e : CombExpr) (st : State) (v : BitVec 1) (d : BitVec w)
    (hv : st "in_valid" = some ⟨1, v⟩) (hd : st "in_d" = some ⟨w, d⟩)
    (he : ∀ k ∈ sigsRead e, k = "in_d") (hr : ∃ r, evalExpr st e = some r) :
    ∃ C, evalCombList st (combStageRtl w e).combLogic = some C ∧
      C "out_valid" = some ⟨1, v⟩ ∧
      ∃ r, C "out_d" = some r ∧ evalExpr st e = some r := by
  obtain ⟨r, hr⟩ := hr
  have hcong : evalExpr (setSig st "out_valid" ⟨1, v⟩) e = evalExpr st e := by
    refine evalExpr_congr _ _ e (fun k hk => ?_)
    rw [he k hk, setSig_other st "out_valid" "in_d" _ (by decide)]
  refine ⟨setSig (setSig st "out_valid" ⟨1, v⟩) "out_d" r, ?_, ?_, r, ?_, hr⟩
  · have hcong' : evalExpr (setSig st "out_valid" (⟨1, v⟩ : Σ w' : Nat, BitVec w')) e = some r := by
      rw [hcong, hr]
    simp [combStageRtl, evalCombList, evalExpr, var, hv, hcong']
  · simp [setSig]
  · simp [setSig]

end LeanEDA.HLS
