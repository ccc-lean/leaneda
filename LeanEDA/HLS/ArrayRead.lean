/-
LeanEDA / HLS — 陣列讀出（roadmap2.x v2.0.0，RFC-0002 方案 B）

`memReadE aw dw ad`：以任意位址運算式 `ad` 讀取 2^aw 個字（字 i 為暫存器 `mName i`）的
組合讀出。它是**糖衣**（由既有的 mux / eq / cst 組成），不是 `CombExpr` 的新建構子，
因此不改變 IR 的語義定義，也不是真正的記憶體原語（真正的 SRAM 語義見 RFC-0002 方案 A，列為 v2.x 候選）。

定理：
- `memRdChain_eq_arr`：既有的 `memRdChain`（位址固定為 `addr` 訊號）是 `arrRdChain` 的特例。
- `arrRdChain_eval`：位址運算式的值為 a 時，讀出字 a 的內容（對任意位址運算式成立）。
- `memReadE_eval`：整個 2^aw 字的讀出。
-/

import LeanEDA.HLS.MemRegs

namespace LeanEDA.HLS

/-- 以位址運算式 `ad` 的讀出鏈（前 k 個字）。 -/
def arrRdChain (aw dw : Nat) (ad : CombExpr) : Nat → CombExpr
  | 0 => .const dw 0#dw
  | 1 => var (mName 0)
  | k + 2 => muxE (eqE ad (cst (BitVec.ofNat aw (k + 1)))) (var (mName (k + 1)))
      (arrRdChain aw dw ad (k + 1))

/-- 完整的 2^aw 字陣列讀出（位址為運算式 `ad`）。 -/
def memReadE (aw dw : Nat) (ad : CombExpr) : CombExpr := arrRdChain aw dw ad (2 ^ aw)

/-- 既有讀出鏈是位址為 `addr` 訊號的特例。 -/
theorem memRdChain_eq_arr (aw dw : Nat) : ∀ k, memRdChain aw dw k = arrRdChain aw dw (var "addr") k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [memRdChain, arrRdChain, memRdChain_eq_arr aw dw (k + 1)]

/-- 讀出鏈的求值：位址運算式的值為 a（< k 個字）時取字 a 的內容。 -/
theorem arrRdChain_eval (aw dw : Nat) (ad : CombExpr) (st : State) (ms : BitVec aw → BitVec dw)
    (a : BitVec aw) :
    ∀ k : Nat, 1 ≤ k → k ≤ 2 ^ aw → a.toNat < k →
      evalExpr st ad = some ⟨aw, a⟩ →
      (∀ i < k, st (mName i) = some ⟨dw, ms (BitVec.ofNat aw i)⟩) →
      evalExpr st (arrRdChain aw dw ad k) = some ⟨dw, ms a⟩
  | 0, h, _, _, _, _ => absurd h (by omega)
  | 1, _, _, hlt, ha, hm => by
    have ha0 : a.toNat = 0 := by omega
    have hz : a = BitVec.ofNat aw 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      simp [ha0]
    simp only [arrRdChain, var, evalExpr, hm 0 (by omega), ← hz]
  | k + 2, _, hk, hlt, ha, hm => by
    have hkb : k + 1 < 2 ^ aw := by omega
    have hcond : evalExpr st (eqE ad (cst (BitVec.ofNat aw (k + 1))))
        = some ⟨1, if (a == BitVec.ofNat aw (k + 1)) then 1#1 else 0#1⟩ := by
      simp [eqE, cst, evalExpr, ha]
    by_cases hak : a.toNat = k + 1
    · have hb : (a == BitVec.ofNat aw (k + 1)) = true := (beq_ofNat_iff a (k + 1) hkb).2 hak
      have hz : a = BitVec.ofNat aw (k + 1) := eq_of_beq hb
      subst hz
      simp only [arrRdChain]
      rw [muxE_eval, hcond]
      simp [asBit, hb, var, evalExpr, hm (k + 1) (by omega)]
    · have hb : (a == BitVec.ofNat aw (k + 1)) = false := by
        cases h : (a == BitVec.ofNat aw (k + 1))
        · rfl
        · exact absurd ((beq_ofNat_iff a (k + 1) hkb).1 h) hak
      have ih := arrRdChain_eval aw dw ad st ms a (k + 1) (by omega) (by omega) (by omega) ha
        (fun i hi => hm i (by omega))
      simp only [arrRdChain]
      rw [muxE_eval, hcond]
      simp only [asBit, hb, Bool.false_eq_true, if_false]
      exact ih

/-- 完整讀出的求值：位址運算式的值為 a 時取字 a。 -/
theorem memReadE_eval (aw dw : Nat) (ad : CombExpr) (st : State) (ms : BitVec aw → BitVec dw)
    (a : BitVec aw) (ha : evalExpr st ad = some ⟨aw, a⟩)
    (hm : ∀ i < 2 ^ aw, st (mName i) = some ⟨dw, ms (BitVec.ofNat aw i)⟩) :
    evalExpr st (memReadE aw dw ad) = some ⟨dw, ms a⟩ := by
  have hlt : a.toNat < 2 ^ aw := a.isLt
  have hpos : 1 ≤ 2 ^ aw := Nat.one_le_two_pow
  exact arrRdChain_eval aw dw ad st ms a (2 ^ aw) hpos (Nat.le_refl _) hlt ha hm

/-- 範例：4 字暫存器檔，寫入埠 (waddr, wdata, we)，讀出埠位址為運算式 `raddr xor 1`（非直接訊號）。 -/
def arrReadRTL (aw dw : Nat) : RtlModule where
  name := "arr_read"
  syncReset := true
  ports := [
    { name := "waddr", width := aw, dir := .input },
    { name := "wdata", width := dw, dir := .input },
    { name := "we",    width := 1,  dir := .input },
    { name := "raddr", width := aw, dir := .input },
    { name := "rdata", width := dw, dir := .output } ]
  combLogic := [{ target := "rdata", expr := memReadE aw dw (.bin .xor (var "raddr") (cst (BitVec.ofNat aw 1))) }]
  regs := (List.range (2 ^ aw)).map (fun i =>
    { name := mName i, width := dw, resetVal := 0#dw, nextExpr := var "wdata",
      enable := some (.bin .and (var "we") (eqE (var "waddr") (cst (BitVec.ofNat aw i)))) })

example : checkModule (arrReadRTL 2 8) = none := by decide

example : emitVeryl (arrReadRTL 2 8) |>.isSome := by rfl

end LeanEDA.HLS
