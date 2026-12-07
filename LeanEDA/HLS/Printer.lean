/-
LeanEDA / HLS — Veryl 後端 printer（doc/hls/spec.md §9）

原則：printer 忠實轉譯，不做最佳化；位寬一律由 WidthEnv 推導，禁止硬編碼。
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
  | .ult => "<"

partial def exprToVeryl : CombExpr → String
  | .const w v => s!"{w}'d{v.toNat}"
  | .sig id    => id
  | .mux c t f => "(if " ++ exprToVeryl c ++ " { " ++ exprToVeryl t ++ " } else { " ++ exprToVeryl f ++ " })"
  | .bin op l r => s!"({exprToVeryl l} {binOpToVeryl op} {exprToVeryl r})"
  | .zext e nw  => s!"(({exprToVeryl e}) as logic<{nw}>)"
  | .trunc e nw => s!"(({exprToVeryl e}) as logic<{nw}>)"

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

/-- 輸出埠名稱集合（由 `assign` 驅動，不宣告 `var`、不進 `always_comb`）。 -/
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

def renderAlwaysComb (m : RtlModule) : String :=
  let assigns := m.combLogic.filter (fun a => !(isOutputPort m a.target))
  if assigns.isEmpty then ""
  else
    let body := assigns.map (fun a => s!"        {a.target} = {exprToVeryl a.expr};")
    "    always_comb {\n" ++ String.intercalate "\n" body ++ "\n    }\n"

def renderRegBlock (reg : RegDecl) : String :=
  let rstAssign := s!"            {reg.name} = {reg.width}'d{reg.resetVal.toNat};"
  let nextAssign := s!"            {reg.name} = {exprToVeryl reg.nextExpr};"
  let body :=
    match reg.enable with
    | none =>
      "        if_reset {\n" ++ rstAssign ++ "\n        } else {\n" ++ nextAssign ++ "\n        }"
    | some enExpr =>
      "        if_reset {\n" ++ rstAssign ++ "\n        } else if " ++ exprToVeryl enExpr
        ++ " {\n" ++ nextAssign ++ "\n        }"
  "    always_ff (clk, rst) {\n" ++ body ++ "\n    }\n"

def renderOutputAssigns (m : RtlModule) : String :=
  let assigns := m.combLogic.filter (fun a => isOutputPort m a.target)
  assigns.map (fun a => s!"    assign {a.target} = {exprToVeryl a.expr};")
    |> String.intercalate "\n"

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
  let outSec := renderOutputAssigns m
  let outSecStr := if outSec.isEmpty then "" else outSec ++ "\n"
  pure ("module " ++ m.name ++ " (\n" ++ renderPorts m.ports ++ "\n) {\n"
    ++ varSec ++ "\n" ++ combSec ++ regSec ++ outSecStr ++ "}\n")

end LeanEDA.HLS
