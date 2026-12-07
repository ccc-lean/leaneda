/-
LeanEDA / HLS — 位寬推導（doc/hls/spec.md §8）
-/

import LeanEDA.HLS.Semantic

namespace LeanEDA.HLS

/-- 位寬環境：訊號 → 位寬。 -/
abbrev WidthEnv := SigId → Option Nat

/--
組合運算式位寬推導（doc/hls/spec.md §8）。
`mux` 條件須 1 bit、分支同寬；`eq` / `ult` 回傳 1 bit；其餘 `bin` 須左右同寬。
-/
def inferWidth (env : WidthEnv) : CombExpr → Option Nat
  | .const w _ => some w
  | .sig id    => env id
  | .mux c t f => do
    let wc ← inferWidth env c
    let wt ← inferWidth env t
    let wf ← inferWidth env f
    if wc == 1 && wt == wf then some wt else none
  | .bin op l r => do
    let wl ← inferWidth env l
    let wr ← inferWidth env r
    if wl == wr then
      match op with
      | .eq | .ult => some 1
      | _          => some wl
    else
      none
  | .zext _ nw  => some nw
  | .trunc _ nw => some nw

/--
由模組依序建構位寬環境：埠 → 暫存器 → 組合賦值。
任何一步失敗（未定義訊號、位寬不一致）即回傳 `none`，模組不良構。
-/
def buildWidthEnv (m : RtlModule) : Option WidthEnv := do
  let env0 : WidthEnv := fun _ => none
  let env1 := m.ports.foldl
    (fun e p => fun k => if k == p.name then some p.width else e k) env0
  let env2 := m.regs.foldl
    (fun e r => fun k => if k == r.name then some r.width else e k) env1
  m.combLogic.foldlM (fun e a => do
    let w ← inferWidth e a.expr
    pure (fun k => if k == a.target then some w else e k)) env2

end LeanEDA.HLS
