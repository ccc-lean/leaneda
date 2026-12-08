/-
LeanEDA / HLS — 記憶體併入 IR（roadmap §2.8 Q1，承接 §2.2）

小深度記憶體以暫存器陣列降階為 `RtlModule`（`memRegsRTL aw dw`，N = 2^aw 個字）：
- 寫入：第 i 字的暫存器以致能 `we ∧ addr == i` 載入 `wdata`；
- 讀出：組合 mux 鏈 `rdata = mem[addr]`（非同步讀，取邊緣前的內容）。

精化定理 `memRegsRTL_refine`：狀態對應 `MemContents`（字 i 的暫存器值 == 語義內容 `ms (ofNat i)`）時，
單步 RTL 的 `rdata` == `memRead ms addr`，且下一狀態的字內容 == `memWrite`（僅在 we 時）。
限制：`memRead` 本身仍非 `CombExpr` 原語（v2.0）；本降階只適用於小深度（暫存器數 = 2^aw）。
-/

import LeanEDA.HLS.Memory
import LeanEDA.HLS.SchedRTL

namespace LeanEDA.HLS

/-- 第 i 字的暫存器名稱。 -/
def mName (i : Nat) : SigId := "mem_" ++ toString i

theorem mName_inj {i j : Nat} (h : mName i = mName j) : i = j := by
  unfold mName at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have h2 := List.append_cancel_left h'
  have h3 : (toString i) = (toString j) := String.toList_inj.1 h2
  exact Nat.repr_injective h3

/-- 讀出鏈：`k` 個字（字 0 … k-1）的 mux；地址 = 字號時取該字，其餘取字 0。 -/
def memRdChain (aw dw : Nat) : Nat → CombExpr
  | 0 => .const dw 0#dw
  | 1 => var (mName 0)
  | k + 2 => muxE (eqE (var "addr") (cst (BitVec.ofNat aw (k + 1)))) (var (mName (k + 1)))
      (memRdChain aw dw (k + 1))

/-- 多工運算式的求值（條件 → 分支）。 -/
theorem muxE_eval (st : State) (c t f : CombExpr) :
    evalExpr st (muxE c t f)
      = (evalExpr st c).bind (fun x => (asBit x).bind
          (fun cb => if cb == 1#1 then evalExpr st t else evalExpr st f)) := by
  rfl

/-- 地址位址比對：`a == ofNat k` 當且僅當 `a.toNat = k`（k < 2^aw）。 -/
theorem beq_ofNat_iff {aw : Nat} (a : BitVec aw) (k : Nat) (hk : k < 2 ^ aw) :
    (a == BitVec.ofNat aw k) = true ↔ a.toNat = k := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat (eq_of_beq h)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h'
    exact h'
  · intro h
    have : a = BitVec.ofNat aw k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, h]
    subst this
    simp

/-- 讀出鏈的求值：地址 a（< k 個字）時取字 a 的內容。 -/
theorem memRdChain_eval (aw dw : Nat) (st : State) (ms : BitVec aw → BitVec dw) (a : BitVec aw) :
    ∀ k : Nat, 1 ≤ k → k ≤ 2 ^ aw → a.toNat < k →
      st "addr" = some ⟨aw, a⟩ →
      (∀ i < k, st (mName i) = some ⟨dw, ms (BitVec.ofNat aw i)⟩) →
      evalExpr st (memRdChain aw dw k) = some ⟨dw, ms a⟩
  | 0, h, _, _, _, _ => absurd h (by omega)
  | 1, _, _, hlt, ha, hm => by
    have ha0 : a.toNat = 0 := by omega
    have hz : a = BitVec.ofNat aw 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      simp [ha0]
    simp only [memRdChain, var, evalExpr, hm 0 (by omega), ← hz]
  | k + 2, _, hk, hlt, ha, hm => by
    have hkb : k + 1 < 2 ^ aw := by omega
    have hcond : evalExpr st (eqE (var "addr") (cst (BitVec.ofNat aw (k + 1))))
        = some ⟨1, if (a == BitVec.ofNat aw (k + 1)) then 1#1 else 0#1⟩ := by
      simp [eqE, cst, var, evalExpr, ha]
    by_cases hak : a.toNat = k + 1
    · have hb : (a == BitVec.ofNat aw (k + 1)) = true := (beq_ofNat_iff a (k + 1) hkb).2 hak
      have hz : a = BitVec.ofNat aw (k + 1) := eq_of_beq hb
      subst hz
      simp only [memRdChain]
      rw [muxE_eval, hcond]
      simp [asBit, hb, var, evalExpr, hm (k + 1) (by omega)]
    · have hb : (a == BitVec.ofNat aw (k + 1)) = false := by
        cases h : (a == BitVec.ofNat aw (k + 1))
        · rfl
        · exact absurd ((beq_ofNat_iff a (k + 1) hkb).1 h) hak
      have ih := memRdChain_eval aw dw st ms a (k + 1) (by omega) (by omega) (by omega) ha
        (fun i hi => hm i (by omega))
      simp only [memRdChain]
      rw [muxE_eval, hcond]
      simp only [asBit, hb, Bool.false_eq_true, if_false]
      exact ih

/-- 字暫存器名稱不為 `rdata`。 -/
theorem mName_ne_rdata (i : Nat) : mName i ≠ "rdata" := by
  intro h
  have h' := congrArg (fun t => t.toList.head?) h
  simp [mName] at h'

/-- 小深度記憶體的暫存器陣列 RTL（2^aw 個字，寬度 dw）。 -/
def memRegsRTL (aw dw : Nat) : RtlModule where
  name := "mem_regs"
  syncReset := true
  ports := [
    { name := "addr",  width := aw, dir := .input },
    { name := "wdata", width := dw, dir := .input },
    { name := "we",    width := 1,  dir := .input },
    { name := "rdata", width := dw, dir := .output } ]
  combLogic := [ { target := "rdata", expr := memRdChain aw dw (2 ^ aw) } ]
  regs := (List.range (2 ^ aw)).map (fun i =>
    { name := mName i, width := dw, resetVal := 0#dw, nextExpr := var "wdata",
      enable := some (.bin .and (var "we") (eqE (var "addr") (cst (BitVec.ofNat aw i)))) })

/--
精化定理（roadmap §2.8 Q1）：狀態對應語義內容 `ms` 時，單步 RTL 的 `rdata` == `memRead ms a`，
且下一狀態的字 i == 寫入後內容（僅在 we 時寫入）。
-/
theorem memRegsRTL_refine (aw dw : Nat) (ms : MemContents aw dw) (st : State) (a : BitVec aw)
    (wd : BitVec dw) (we : Bool)
    (haddr : st "addr" = some ⟨aw, a⟩) (hwd : st "wdata" = some ⟨dw, wd⟩)
    (hwe : st "we" = some ⟨1, BitVec.ofBool we⟩)
    (hm : ∀ i < 2 ^ aw, st (mName i) = some ⟨dw, ms (BitVec.ofNat aw i)⟩) :
    ∃ st', stepClock (memRegsRTL aw dw) st false = some st' ∧
      st' "rdata" = some ⟨dw, memRead ms a⟩ ∧
      ∀ i < 2 ^ aw, st' (mName i)
        = some ⟨dw, (if we then memWrite ms a wd else ms) (BitVec.ofNat aw i)⟩ := by
  -- 組合階段：rdata 為讀出鏈；其餘訊號不變
  have hval := memRdChain_eval aw dw st ms a (2 ^ aw) (Nat.one_le_two_pow) (Nat.le_refl _) a.isLt haddr hm
  have hC : evalCombList st [({ target := "rdata", expr := memRdChain aw dw (2 ^ aw) } : CombAssign)]
      = some (setSig st "rdata" ⟨dw, memRead ms a⟩) := by
    simp [evalCombList, hval, memRead]
  generalize hCdef : setSig st "rdata" ⟨dw, memRead ms a⟩ = C
  have hCo : ∀ k, k ≠ "rdata" → C k = st k := by
    intro k hk
    rw [← hCdef]
    exact setSig_other st "rdata" k _ hk
  have hCm : ∀ i < 2 ^ aw, C (mName i) = some ⟨dw, ms (BitVec.ofNat aw i)⟩ := fun i hi => by
    rw [hCo _ (mName_ne_rdata i)]
    exact hm i hi
  have hCaddr : C "addr" = some ⟨aw, a⟩ := by rw [hCo _ (by decide)]; exact haddr
  have hCwd : C "wdata" = some ⟨dw, wd⟩ := by rw [hCo _ (by decide)]; exact hwd
  have hCwe : C "we" = some ⟨1, BitVec.ofBool we⟩ := by rw [hCo _ (by decide)]; exact hwe
  -- 每個字的下一值
  have hnext : ∀ i < 2 ^ aw, nextRegVal C
      { name := mName i, width := dw, resetVal := 0#dw, nextExpr := var "wdata",
        enable := some (.bin .and (var "we") (eqE (var "addr") (cst (BitVec.ofNat aw i)))) } false
      = some ⟨dw, (if we then memWrite ms a wd else ms) (BitVec.ofNat aw i)⟩ := by
    intro i hi
    by_cases hb : (a == BitVec.ofNat aw i) = true
    · have hz : a = BitVec.ofNat aw i := eq_of_beq hb
      cases we <;> simp [nextRegVal, evalExpr, asBit, var, cst, eqE, hCaddr, hCwd, hCwe, hCm i hi,
        memWrite, hb, hz, BitVec.ofBool]
    · have hne : a ≠ BitVec.ofNat aw i := fun h => hb (by rw [h]; simp)
      cases we <;> simp [nextRegVal, evalExpr, asBit, var, cst, eqE, hCaddr, hCwd, hCwe, hCm i hi,
        memWrite, hne, Ne.symm hne, BitVec.ofBool]
  -- 暫存器更新（SchedRTL 的通用引理）
  let regs : List RegDecl := (List.range (2 ^ aw)).map (fun i =>
    { name := mName i, width := dw, resetVal := 0#dw, nextExpr := var "wdata",
      enable := some (.bin .and (var "we") (eqE (var "addr") (cst (BitVec.ofNat aw i)))) })
  have hS : stepClock (memRegsRTL aw dw) st false = updateRegs C false regs C := by
    simp only [stepClock, memRegsRTL]
    rw [hC, hCdef]
    rfl
  have hex : ∀ r ∈ regs, ∃ v, nextRegVal C r false = some v := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact ⟨_, hnext i (List.mem_range.1 hi)⟩
  obtain ⟨F, hF⟩ := updateRegs_exists C regs C hex
  have hnd : (regs.map RegDecl.name).Nodup := by
    have : regs.map RegDecl.name = (List.range (2 ^ aw)).map mName := by
      simp [regs, List.map_map, Function.comp_def]
    rw [this]
    exact List.Pairwise.map mName (fun a b hab h => hab (mName_inj h)) List.nodup_range
  refine ⟨F, by rw [hS]; exact hF, ?_, ?_⟩
  · rw [updateRegs_other C regs C F "rdata" hF (fun r hr => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
      exact mName_ne_rdata i)]
    rw [← hCdef]
    exact setSig_self _ _ _
  · intro i hi
    have hget := updateRegs_get C regs C F
      { name := mName i, width := dw, resetVal := 0#dw, nextExpr := var "wdata",
        enable := some (.bin .and (var "we") (eqE (var "addr") (cst (BitVec.ofNat aw i)))) }
      _ hF hnd (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) (hnext i hi)
    exact hget

/-- 具體實例：4 字 × 8 bit。 -/
def memRegs4x8 : RtlModule := memRegsRTL 2 8

example : checkModule memRegs4x8 = none := by decide

example : emitVeryl memRegs4x8 |>.isSome := by rfl

end LeanEDA.HLS
