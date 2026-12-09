/-
LeanEDA / HLS — Veryl 後端 printer（doc/hls/spec.md §9）

原則：printer 忠實轉譯，不做最佳化；位寬一律由 WidthEnv 推導，禁止硬編碼。
Veryl 0.23 的 `if` 是敘述而非運算式，因此 mux 以 if-else 敘述 lowering
（`lowerAssign`），僅允許出現在賦值 RHS 頂層（WF 檢查強制）。
-/

import LeanEDA.HLS.WF

namespace LeanEDA.HLS

def binOpToVeryl : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .and => "&"
  | .or  => "|"
  | .xor => "^"
  | .eq  => "=="
  | .ult => "<:"
  | .mul => "*"
  | .shl => "<<"
  | .lshr => ">>"

/--
位寬轉換的 Veryl 形式：Veryl 0.23 的無號型別僅有 u8／u16／u32／u64，故 8、16、32、64 位元
以 `as uN`（對無號運算式為零擴充或截斷）輸出；其他寬度保留 `as logic<N>`，由 `veryl check` 拒絕。
-/
def castVeryl (e : String) (nw : Nat) : String :=
  if nw == 8 || nw == 16 || nw == 32 || nw == 64 then s!"(({e}) as u{nw})"
  else s!"(({e}) as logic<{nw}>)"

/-- 運算式列印。WF 的 `muxPositionOk` 保證此處不會遇到 mux。 -/
partial def exprToVeryl : CombExpr → String
  | .const w v => s!"{w}'d{v.toNat}"
  | .sig id    => id
  | .bin op l r => s!"({exprToVeryl l} {binOpToVeryl op} {exprToVeryl r})"
  | .zext e nw  => castVeryl (exprToVeryl e) nw
  | .trunc e nw => castVeryl (exprToVeryl e) nw
  | .mux _ _ _  => "<nested-mux>"  -- unreachable：WF.nestedMux 拒絕

def fmtLogic (w : Nat) : String :=
  if w <= 1 then "logic" else s!"logic<{w}>"

/-- 埠型別：`clk`/`rst` 用 Veryl 內建 `clock` / `reset` 型別，其餘用 `logic<W>`。 -/
def fmtPortType (w : Nat) : String :=
  if w <= 1 then " logic" else s!" logic<{w}>"

def renderPorts (ports : List PortDecl) : String :=
  let base : List String :=
    ["    clk: input clock", "    rst: input reset"]
  let user := ports.map (fun p =>
    let dir := match p.dir with | .input => "input" | .output => "output"
    s!"    {p.name}: {dir}{fmtPortType p.width}")
  String.intercalate ",\n" (base ++ user)

/-- 輸出埠名稱集合（不宣告 `var`、由專屬驅動區處理）。 -/
def isOutputPort (m : RtlModule) (id : SigId) : Bool :=
  m.ports.any (fun p => p.dir == .output && p.name == id)

def renderVarDecls (m : RtlModule) (env : WidthEnv) : Option String := do
  let wireLines ← m.combLogic.filterMapM (fun a => do
    if isOutputPort m a.target then pure none else do
      let w ← env a.target
      pure (some s!"    var {a.target}: {fmtLogic w};"))
  let regLines := m.regs.map (fun r => s!"    var {r.name}: {fmtLogic r.width};")
  let lines := wireLines ++ regLines
  if lines.isEmpty then pure "" else pure (String.intercalate "\n" lines ++ "\n")

/--
賦值 lowering：RHS 頂層的 mux 鏈展開為巢狀 if-else 敘述，
其餘運算式直接賦值。`ind` 為基準縮排。
-/
def lowerAssign (ind : String) (target : String) : CombExpr → String
  | .mux c t f =>
    ind ++ "if " ++ exprToVeryl c ++ " {\n"
      ++ lowerAssign (ind ++ "    ") target t ++ "\n"
      ++ ind ++ "} else {\n"
      ++ lowerAssign (ind ++ "    ") target f ++ "\n"
      ++ ind ++ "}"
  | e => ind ++ target ++ " = " ++ exprToVeryl e ++ ";"

def renderAlwaysComb (m : RtlModule) : String :=
  if m.combLogic.isEmpty then ""
  else
    let body := m.combLogic.map (fun a => lowerAssign "        " a.target a.expr)
    "    always_comb {\n" ++ String.intercalate "\n" body ++ "\n    }\n"

/--
暫存器賦值 lowering（value × enable 雙 mux）：
- value 頂層 mux → `if cv { target = tv } else { target = fv }`；
- enable 頂層 mux → 巢狀 if-else 傳遞；
- enable 葉端 → `if e { 賦值 }`（否則保持）；常數 0 → 保持、非零 → 賦值。
-/
def combSize : CombExpr → Nat
  | .const _ _ => 1
  | .sig _ => 1
  | .mux c t f => 1 + combSize c + combSize t + combSize f
  | .bin _ l r => 1 + combSize l + combSize r
  | .zext e _ => 1 + combSize e
  | .trunc e _ => 1 + combSize e

def lowerAssignFull (next : CombExpr) :
    CombExpr → CombExpr → String → String → String
  | value, .mux ce te fe, ind, target =>
    ind ++ "if " ++ exprToVeryl ce ++ " {\n"
      ++ lowerAssignFull next value te (ind ++ "    ") target ++ "\n"
      ++ ind ++ "} else {\n"
      ++ lowerAssignFull next value fe (ind ++ "    ") target ++ "\n"
      ++ ind ++ "}"
  | value, .const _ v, ind, target =>
    if v.toNat % 2 == 1 then lowerAssign ind target value
    else ind ++ "// hold (" ++ target ++ ")"
  | value, ee, ind, target =>
    ind ++ "if " ++ exprToVeryl ee ++ " {\n"
      ++ lowerAssign ind target value ++ "\n"
      ++ ind ++ "}"
  termination_by value enable _ _ => (combSize value, combSize enable)
  decreasing_by all_goals (simp_wf; simp [combSize]; omega)

def renderRegBlock (reg : RegDecl) : String :=
  let rstAssign := s!"            {reg.name} = {reg.width}'d{reg.resetVal.toNat};"
  let nextBody :=
    match reg.enable with
    | none => lowerAssignFull reg.nextExpr reg.nextExpr (.const 1 1#1) "            " reg.name
    | some enExpr =>
      lowerAssignFull reg.nextExpr reg.nextExpr enExpr "            " reg.name
  "    always_ff (clk, rst) {\n"
    ++ "        if_reset {\n" ++ rstAssign ++ "\n        } else {\n"
    ++ nextBody ++ "\n        }\n    }\n"

/--
將 RTL IR 轉譯為 Veryl（doc/hls/spec.md §9）。

前置條件：`checkModule` 良構通過（roadmap v0.2）；
位寬推導失敗（`buildWidthEnv = none`）時回傳 `none`，拒絕輸出。
-/
def emitVeryl (m : RtlModule) : Option String := do
  guard ((checkModule m).isNone)
  let env ← buildWidthEnv m
  let varSec ← renderVarDecls m env
  let combSec := renderAlwaysComb m
  let regSec := m.regs.map renderRegBlock |> String.intercalate "\n"
  pure ("module " ++ m.name ++ " (\n" ++ renderPorts m.ports ++ "\n) {\n"
    ++ varSec ++ "\n" ++ combSec ++ regSec ++ "}\n")

end LeanEDA.HLS
