/-
LeanEDA / HLS — 模組層級扁平化（roadmap v0.2）

層級是語法糖：`flattenModule` 依模組庫 `lib` 查找子模組，
以 `instName_` 前綴內聯展開成扁平模組；層級模組的語義定義為「扁平化後的 stepClock」。

限制（v0.2）：`lib` 中的子模組須為扁平模組（無 `insts`）；
巢狀層級以由內而外多次呼叫 `flattenModule` 處理。
連線到子模組輸入埠的父層訊號須為父層埠或暫存器——
若是父層組合線，扁平化後會違反拓撲序，由 `checkModule` 拒絕（fail-safe）。
-/

import LeanEDA.HLS.WF

namespace LeanEDA.HLS

/-- 連線查詢：子模組埠名 → 父層訊號名。 -/
def connLookup (inst : ModuleInst) (s : SigId) : Option SigId :=
  inst.conns.lookup s

/-- 訊號重新命名：有連線用父層訊號名，否則加 `instName_` 前綴。 -/
def renameSig (inst : ModuleInst) (s : SigId) : SigId :=
  match connLookup inst s with
  | some ps => ps
  | none => inst.instName ++ "_" ++ s

/-- 以連線表 + 前綴改寫運算式中的訊號參考。 -/
def prefixExpr (inst : ModuleInst) : CombExpr → CombExpr
  | .const w v => .const w v
  | .sig s => .sig (renameSig inst s)
  | .mux c t f => .mux (prefixExpr inst c) (prefixExpr inst t) (prefixExpr inst f)
  | .bin op l r => .bin op (prefixExpr inst l) (prefixExpr inst r)
  | .zext e w  => .zext (prefixExpr inst e) w
  | .trunc e w => .trunc (prefixExpr inst e) w

/-- 把（扁平的）子模組內容併入父模組（子模組邏輯在前，利於拓撲序）。 -/
def addInst (parent : RtlModule) (inst : ModuleInst) (child : RtlModule) : RtlModule :=
  let newRegs := child.regs.map (fun r =>
      { r with
        name := renameSig inst r.name
        nextExpr := prefixExpr inst r.nextExpr
        enable := r.enable.map (prefixExpr inst) })
  let newComb := child.combLogic.map (fun a =>
      { target := renameSig inst a.target
        expr := prefixExpr inst a.expr })
  { parent with
    regs := parent.regs ++ newRegs
    combLogic := newComb ++ parent.combLogic }

/-- 依名稱查找模組庫。 -/
def findModule (lib : List RtlModule) (name : String) : Option RtlModule :=
  lib.find? (fun m => m.name == name)

/--
扁平化：依模組庫內聯所有（扁平的）子模組。
子模組不存在或非扁平時回傳 `none`（v0.2 限制）；
扁平化結果須通過 `checkModule`——未連線埠會在此被拒絕。
-/
def flattenModule (lib : List RtlModule) (m : RtlModule) : Option RtlModule :=
  m.insts.foldlM (fun cur inst => do
    let child ← findModule lib inst.childName
    guard child.insts.isEmpty
    pure (addInst cur inst child)) { m with insts := [] }

/-- 層級模組的單步語義：扁平化後套用 `stepClock`。 -/
def stepClockH (lib : List RtlModule) (m : RtlModule) (st : State) (rst : Bool) : Option State := do
  let flat ← flattenModule lib m
  stepClock flat st rst

/-! ## 深度扁平化（roadmap v1.1 §1.2：巢狀層級） -/

/--
深度扁平化：`fuel` 限制子模組遞迴深度。

- 巢狀層級（子模組自身含 `insts`）自動遞迴展開。
- 模組庫含環（互相引用）時 fuel 耗盡回傳 `none`（fail-safe，非無窮迴圈）。
- `flattenModule`（單層）為 `flattenDeep lib 1` 的特例。
-/
def flattenDeep (lib : List RtlModule) (fuel : Nat) (m : RtlModule) : Option RtlModule := do
  match fuel with
  | 0 => none
  | f' + 1 =>
    m.insts.foldlM (fun cur inst => do
      let child ← findModule lib inst.childName
      let childFlat ← flattenDeep lib f' child
      pure (addInst cur inst childFlat)) { m with insts := [] }

/-- 深度層級語義：深度扁平化後套用 `stepClock`。 -/
def stepClockHD (lib : List RtlModule) (fuel : Nat) (m : RtlModule) (st : State) (rst : Bool) :
    Option State := do
  let flat ← flattenDeep lib fuel m
  stepClock flat st rst

end LeanEDA.HLS
