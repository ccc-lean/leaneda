/-
LeanEDA / HLS — 參考網表（LEC 的第二實作，roadmap §4.2 LEC 抽查）

與 Printer（Veryl）獨立的 IR → Verilog 降階：每個非葉運算式節點各自一條 wire（寬度由
`inferWidth` 決定），避免 Verilog 的上下文寬度規則；暫存器以 `always @(posedge clk)` 同步重置。
由 `scripts/lec.sh` 以 yosys 的 miter 與 Veryl 產生的 SystemVerilog 做等價性檢查。
-/

import LeanEDA.HLS.WF

namespace LeanEDA.HLS

/-- 寬度標註。 -/
def vDecl (w : Nat) (name : String) : String := s!"  wire [{w}-1:0] {name};"

/--
運算式降階：回傳（引用名稱或字面值，下一個節點編號，產生的行）。
葉節點不產生 wire；非葉節點各自產生一條 wire。
-/
partial def vExpr (env : WidthEnv) (n : Nat) : CombExpr → Option (String × Nat × List String)
  | .const w v => some (s!"{w}'d{v.toNat}", n, [])
  | .sig id => some (id, n, [])
  | e@(.mux c t f) => do
    let (sc, n1, lc) ← vExpr env n c
    let (st, n2, lt) ← vExpr env n1 t
    let (sf, n3, lf) ← vExpr env n2 f
    let w ← inferWidth env e
    let name := s!"w__{n3}"
    pure (name, n3 + 1, lc ++ lt ++ lf ++ [vDecl w name, s!"  assign {name} = {sc} ? {st} : {sf};"])
  | e@(.bin op l r) => do
    let (sl, n1, ll) ← vExpr env n l
    let (sr, n2, lr) ← vExpr env n1 r
    let w ← inferWidth env e
    let name := s!"w__{n2}"
    let body := match op with
      | .add => s!"{sl} + {sr}"
      | .sub => s!"{sl} - {sr}"
      | .and => s!"{sl} & {sr}"
      | .or => s!"{sl} | {sr}"
      | .xor => s!"{sl} ^ {sr}"
      | .eq => s!"{sl} == {sr}"
      | .ult => s!"{sl} < {sr}"
      | .mul => s!"{sl} * {sr}"
      | .shl => s!"{sl} << {sr}"
      | .lshr => s!"{sl} >> {sr}"
    pure (name, n2 + 1, ll ++ lr ++ [vDecl w name, s!"  assign {name} = {body};"])
  | e@(.zext x nw) => do
    let (sx, n1, lx) ← vExpr env n x
    let wx ← inferWidth env x
    let name := s!"w__{n1}"
    let rhs := if nw - wx == 0 then sx
      else "{{" ++ toString (nw - wx) ++ "{1'b0}}, " ++ sx ++ "}"
    pure (name, n1 + 1, lx ++ [vDecl nw name, s!"  assign {name} = {rhs};"])
  | e@(.trunc x nw) => do
    let (sx, n1, lx) ← vExpr env n x
    let name := s!"w__{n1}"
    pure (name, n1 + 1, lx ++ [vDecl nw name, s!"  assign {name} = {sx};"])

/-- 埠宣告（Verilog）。 -/
def vPort (p : PortDecl) : String :=
  let dir := match p.dir with | .input => "input" | .output => "output"
  s!"  {dir} wire [{p.width}-1:0] {p.name}"

/--
參考 Verilog：模組名 `m.name ++ "_ref"`，埠順序 clk, rst, 使用者埠。
回傳 none 表示位寬推導失敗（與 `emitVeryl` 的前置條件一致）。
-/
def refVerilog (m : RtlModule) : Option String := do
  guard ((checkModule m).isNone)
  let env ← buildWidthEnv m
  let outNames := m.ports.filter (fun p => p.dir == .output) |>.map (·.name)
  -- 組合賦值（依序；每個目標一條 assign，運算式節點各自成 wire）
  let mut cnt := 0
  let mut lines : List String := []
  for a in m.combLogic do
    let (sx, n', ls) ← vExpr env cnt a.expr
    cnt := n'
    lines := lines ++ ls
    if !(outNames.contains a.target) then
      let w ← env a.target
      lines := lines ++ [vDecl w a.target]
    lines := lines ++ [s!"  assign {a.target} = {sx};"]
  -- 暫存器
  let mut regLines : List String := []
  for r in m.regs do
    let (sv, n1, lv) ← vExpr env cnt r.nextExpr
    cnt := n1
    let mut en := "1'b1"
    let mut le : List String := []
    match r.enable with
    | none => pure ()
    | some e =>
      let (se, n2, ll) ← vExpr env cnt e
      cnt := n2
      en := se
      le := ll
    lines := lines ++ lv ++ le
    regLines := regLines ++ [s!"  reg [{r.width}-1:0] {r.name};"]
    regLines := regLines ++ [s!"  always @(posedge clk) begin"]
    regLines := regLines ++ [s!"    if (rst) {r.name} <= {r.width}'d{r.resetVal.toNat};"]
    regLines := regLines ++ [s!"    else if ({en}) {r.name} <= {sv};"]
    regLines := regLines ++ ["  end"]
  let ports := ["  input wire clk", "  input wire rst"] ++ m.ports.map vPort
  let header := [s!"module {m.name}_ref ("]
  pure (String.intercalate "\n"
    (header ++ [",\n".intercalate ports] ++ [");"] ++ regLines ++ lines ++ ["endmodule"]) ++ "\n")

end LeanEDA.HLS
