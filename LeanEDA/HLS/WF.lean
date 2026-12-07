/-
LeanEDA / HLS — 良構檢查（roadmap v0.2；spec §6.2、§8）

checkModule 是 emitVeryl 的前置條件：良構不通過即拒絕輸出。
-/

import LeanEDA.HLS.Width

namespace LeanEDA.HLS

inductive WFError where
  /-- 訊號名稱衝突（含同一組合目標被賦值兩次 = 雙重驅動）。 -/
  | nameConflict (id : SigId)
  /-- 組合迴圈（回邊：讀取了尚未定義的組合目標）。 -/
  | combLoop (id : SigId)
  /-- 讀取了未定義的訊號。 -/
  | undefinedSig (id : SigId)
  /-- 位寬環境建構失敗（組合運算式位寬不一致）。 -/
  | widthFail
  /-- 暫存器 nextExpr / enable 位寬與暫存器寬度不符。 -/
  | regWidthMismatch (id : SigId)
  deriving DecidableEq, Repr

/-- 收集運算式中讀取的所有訊號。 -/
def sigsRead : CombExpr → List SigId
  | .const _ _ => []
  | .sig id    => [id]
  | .mux c t f => sigsRead c ++ sigsRead t ++ sigsRead f
  | .bin _ l r => sigsRead l ++ sigsRead r
  | .zext e _  => sigsRead e
  | .trunc e _ => sigsRead e

/-- 組合賦值目標串列。 -/
def combTargets (m : RtlModule) : List SigId :=
  m.combLogic.map (·.target)

/-- 訊號是否由埠、暫存器或既定組合目標定義。 -/
def isDefinedBy (m : RtlModule) (defined : List SigId) (s : SigId) : Bool :=
  m.ports.any (fun p => p.name == s)
  || m.regs.any (fun r => r.name == s)
  || defined.contains s

/--
組合邏輯拓撲序檢查：每個賦值讀取的訊號必須由埠、暫存器或**先前的**組合目標定義。
讀取到後方的組合目標即為回邊（組合迴圈）。
-/
def checkTopo (m : RtlModule) : List CombAssign → List SigId → Option WFError
  | [], _ => none
  | a :: rest, defined =>
    match (sigsRead a.expr).find? (fun s => !(isDefinedBy m defined s)) with
    | some s =>
      if (combTargets m).contains s then some (.combLoop s) else some (.undefinedSig s)
    | none => checkTopo m rest (defined ++ [a.target])

/-- 找出串列中第一個重複的元素。 -/
def firstDup : List SigId → Option SigId
  | [] => none
  | x :: xs => if xs.contains x then some x else firstDup xs

/-- 暫存器位寬一致性：nextExpr 寬度 == 暫存器寬度；enable 為 1 bit。 -/
def regWidthOk (env : WidthEnv) (r : RegDecl) : Bool :=
  inferWidth env r.nextExpr == some r.width
  && (match r.enable with
      | none => true
      | some e => inferWidth env e == some 1)

/--
模組良構檢查（doc/hls/spec.md §6.2；roadmap v0.2）：

1. 名稱唯一性：埠之間、暫存器之間、組合目標之間互不重複
   （重複組合目標 = 雙重驅動）；暫存器不得與埠或組合目標同名；
   組合目標不得為輸入埠（輸出埠由組合驅動是合法模式）。
2. 組合邏輯為拓撲序（DAG），且所有讀取訊號已定義。
3. 位寬環境可建構，且各暫存器位寬一致。
-/
def checkModule (m : RtlModule) : Option WFError :=
  match firstDup (m.ports.map (·.name)) with
  | some id => some (.nameConflict id)
  | none =>
    match firstDup (m.regs.map (·.name)) with
    | some id => some (.nameConflict id)
    | none =>
      match firstDup (combTargets m) with
      | some id => some (.nameConflict id)
      | none =>
        match (m.regs.map (·.name)).find?
            (fun r => m.ports.any (fun p => p.name == r) || (combTargets m).contains r) with
        | some id => some (.nameConflict id)
        | none =>
          match (combTargets m).find?
              (fun t => m.ports.any (fun p => p.name == t && p.dir == .input)) with
          | some id => some (.nameConflict id)
          | none =>
            match checkTopo m m.combLogic [] with
            | some e => some e
            | none =>
              match buildWidthEnv m with
              | none => some .widthFail
              | some env =>
                match m.regs.find? (fun r => !(regWidthOk env r)) with
                | some r => some (.regWidthMismatch r.name)
                | none => none

end LeanEDA.HLS
