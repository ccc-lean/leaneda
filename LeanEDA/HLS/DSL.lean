/-
LeanEDA / HLS — Combinator DSL（roadmap v0.3）

在 `CombExpr` 之上的型別安全建構器。DSL 只產生 IR（TCB 原則 B，spec §3）：
macro / combinator 的 bug 只會導致編譯失敗或產出不符合預期的 IR，
不會悄悄破壞已證明的語義。
-/

import Lean
import LeanEDA.HLS.WF

namespace LeanEDA.HLS

/-! ## 運算式建構器 -/

/-- 常數（位寬由 `BitVec` 值推導）。 -/
def cst {w : Nat} (v : BitVec w) : CombExpr := .const w v

/-- 具名訊號參考。 -/
def var (id : SigId) : CombExpr := .sig id

/-- 條件選擇（cond 須為 1 bit 運算式，如 `eqE` / `ultE` 的結果）。 -/
def muxE (cond tBranch fBranch : CombExpr) : CombExpr := .mux cond tBranch fBranch

def addE (l r : CombExpr) : CombExpr := .bin .add l r
def subE (l r : CombExpr) : CombExpr := .bin .sub l r
def andE (l r : CombExpr) : CombExpr := .bin .and l r
def orE  (l r : CombExpr) : CombExpr := .bin .or l r
def xorE (l r : CombExpr) : CombExpr := .bin .xor l r

/-- 乘法（截斷語義：低位 w bit，見 `mul_sem`）。 -/
def mulE (l r : CombExpr) : CombExpr := .bin .mul l r

/-- 邏輯左移（位移量為運算式）。 -/
def shlE (l r : CombExpr) : CombExpr := .bin .shl l r

/-- 邏輯右移（位移量為運算式）。 -/
def lshrE (l r : CombExpr) : CombExpr := .bin .lshr l r

/-! ## hls_simp：標準 simp 套件（roadmap v1.1 §1.3：帶參數版）

以 `elab` 程式化組建 `simp` 敘述（附加引理以識別碼寫在方括號內）：
`hls_simp [counter8, hcnt]`。方括號語法避免 ident+ 貪婪吞併後續 tactic。
-/

open Lean Elab Tactic in
partial def collectIdents : Syntax → Array Name
  | .ident _ _ n _ => #[n]
  | .node _ _ args => args.foldl (fun a s => a ++ collectIdents s) #[]
  | _ => #[]

open Lean Elab Tactic in
def hlsSimpTac (extraNames : List String) : TacticM Unit := do
  let base : List String := ["stepClock", "updateRegs", "evalCombList", "evalExpr",
    "nextRegVal", "asBit", "setSig", "muxE", "var", "cst"]
  let cmd := "simp [" ++ String.intercalate ", " (base ++ extraNames) ++ "]"
  match Lean.Parser.runParserCategory (← getEnv) `tactic cmd with
  | .ok stx => evalTactic stx
  | .error e => throwError e

open Lean Elab Tactic in
open Lean Elab Tactic in
syntax (name := hls_simp_t) "hls_simp" ("[" ident,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| hls_simp [$ids:ident,*]) =>
    hlsSimpTac (((ids : Array (TSyntax `ident)).toList.map
      (fun i => i.getId.toString (escape := false))))
  | `(tactic| hls_simp) =>
    hlsSimpTac []

/-- 相等比較（結果 1 bit，可作為 `muxE` 條件）。 -/
def eqE (l r : CombExpr) : CombExpr := .bin .eq l r

/-- 無號小於比較（結果 1 bit）。 -/
def ultE (l r : CombExpr) : CombExpr := .bin .ult l r

/-- 零擴充至 `nw` bit。 -/
def zextE (e : CombExpr) (nw : Nat) : CombExpr := .zext e nw

/-- 截斷至 `nw` bit（數學語義：mod 2^nw）。 -/
def truncE (e : CombExpr) (nw : Nat) : CombExpr := .trunc e nw

/-! ## 位寬語義（spec §3.3 / roadmap v0.3 文件化） -/

/-- `truncE` 的數學語義：截斷 == mod 2^nw。 -/
theorem trunc_sem {w : Nat} (v : BitVec w) (nw : Nat) :
    BitVec.truncate nw v = BitVec.ofNat nw (v.toNat % 2 ^ nw) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate]

/-- `zextE` 的數學語義：零擴充不改變數值。 -/
theorem zext_sem {w : Nat} (v : BitVec w) (nw : Nat) (_h : w ≤ nw) :
    BitVec.zeroExtend nw v = BitVec.ofNat nw v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend]

end LeanEDA.HLS
