/-
LeanEDA / HLS — 語義（doc/hls/spec.md §7）

單步時鐘轉移分兩階段：
1. 組合階段：由當前暫存器狀態求值組合賦值。
2. 時鐘邊緣階段：依 rst 與 enable 更新暫存器（reset 優先級最高）。
-/

import LeanEDA.HLS.Basic

namespace LeanEDA.HLS

/-- 1 bit 值提取：僅當寬度為 1 時回傳該 BitVec。 -/
def asBit (v : Σ w : Nat, BitVec w) : Option (BitVec 1) :=
  match v with
  | ⟨1, b⟩ => some b
  | _ => none

/-- 組合運算式求值（結構遞迴）。位寬不匹配回傳 `none`。 -/
def evalExpr (st : State) : CombExpr → Option (Σ w : Nat, BitVec w)
  | .const w v => some ⟨w, v⟩
  | .sig id => st id
  | .mux c t f => do
    let cb ← asBit (← evalExpr st c)
    if cb == 1#1 then evalExpr st t else evalExpr st f
  | .bin op l r => do
    let ⟨w1, lv⟩ ← evalExpr st l
    let ⟨w2, rv⟩ ← evalExpr st r
    if h : w1 = w2 then
      let rv' : BitVec w1 := h ▸ rv
      match op with
      | .add => some ⟨w1, lv + rv'⟩
      | .sub => some ⟨w1, lv - rv'⟩
      | .and => some ⟨w1, lv &&& rv'⟩
      | .or  => some ⟨w1, lv ||| rv'⟩
      | .xor => some ⟨w1, lv ^^^ rv'⟩
      | .eq  => some ⟨1, if lv == rv' then 1#1 else 0#1⟩
      | .ult => some ⟨1, if BitVec.ult lv rv' then 1#1 else 0#1⟩
      | .mul => some ⟨w1, lv * rv'⟩
      | .shl => some ⟨w1, lv <<< rv'.toNat⟩
      | .lshr => some ⟨w1, lv >>> rv'.toNat⟩
    else
      none
  | .zext e nw => do
    let ⟨_, v⟩ ← evalExpr st e
    some ⟨nw, BitVec.zeroExtend nw v⟩
  | .trunc e nw => do
    let ⟨_, v⟩ ← evalExpr st e
    some ⟨nw, BitVec.truncate nw v⟩

/-- 組合賦值串列依序執行（隱含拓撲序），後寫覆蓋前寫。 -/
def evalCombList (initSt : State) : List CombAssign → Option State
  | [] => some initSt
  | a :: rest => do
    let v ← evalExpr initSt a.expr
    evalCombList (setSig initSt a.target v) rest

/-- 單一暫存器的下一值：reset 優先；enable 為假時保持原值。 -/
def nextRegVal (combSt : State) (reg : RegDecl) (rst : Bool) : Option (Σ w : Nat, BitVec w) :=
  if rst then
    some ⟨reg.width, reg.resetVal⟩
  else
    match reg.enable with
    | none => do
      let ⟨w, v⟩ ← evalExpr combSt reg.nextExpr
      if w == reg.width then some ⟨w, v⟩ else none
    | some enExpr => do
      let en ← asBit (← evalExpr combSt enExpr)
      if en == 1#1 then do
        let ⟨w, v⟩ ← evalExpr combSt reg.nextExpr
        if w == reg.width then some ⟨w, v⟩ else none
      else
        combSt reg.name

/--
暫存器更新：各暫存器的 next 值一律由「進入本步前的 combSt」計算
（`acc` 僅累加寫入，不做讀取），即同週期讀寫不會看到其他暫存器的新值
（等同 Veryl 暫存器賦值語義）。
-/
def updateRegs (combSt : State) (rst : Bool) : List RegDecl → State → Option State
  | [], acc => some acc
  | reg :: rest, acc => do
    let v ← nextRegVal combSt reg rst
    updateRegs combSt rst rest (setSig acc reg.name v)

/--
單步時鐘轉移（doc/hls/spec.md §7.2）：先組合階段，再時鐘邊緣階段。
-/
def stepClock (m : RtlModule) (st : State) (rst : Bool) : Option State := do
  let combSt ← evalCombList st m.combLogic
  updateRegs combSt rst m.regs combSt

/-- 多步執行：對 reset 序列逐套用 `stepClock`。 -/
def runCycles (m : RtlModule) (st : State) : List Bool → Option State
  | [] => some st
  | rst :: rest => do
    let st' ← stepClock m st rst
    runCycles m st' rest

end LeanEDA.HLS
