/-
LeanEDA / HLS — RTL IR 基礎型別（doc/hls/spec.md §5–§6）
-/

import Std.Tactic.BVDecide

namespace LeanEDA.HLS

/-- 訊號識別碼（v0.1 使用字串；未來可改為 Nat 索引）。 -/
abbrev SigId := String

/-- 硬體狀態：訊號查表，未定義訊號為 `none`，使求值 total。 -/
abbrev State := SigId → Option (Σ w : Nat, BitVec w)

inductive PortDir where
  | input | output
  deriving DecidableEq, Repr

structure PortDecl where
  name  : SigId
  width : Nat
  dir   : PortDir
  deriving DecidableEq, Repr

/--
二元運算。`mul` 為截斷語義（低位 w bit，見 `LeanEDA.HLS.DSL.mul_sem`）；
`shl` / `lshr` 為邏輯位移（位移量為運算式，`BitVec.shiftLeft` / `shiftRight`）。
-/
inductive BinOp where
  | add | sub | and | or | xor | eq | ult | mul | shl | lshr
  deriving DecidableEq, Repr

/-- 組合運算式：純函數運算，不碰時鐘邊緣。 -/
inductive CombExpr where
  | const  (w : Nat) (val : BitVec w)
  | sig    (id : SigId)
  | mux    (cond tBranch fBranch : CombExpr)
  | bin    (op : BinOp) (lhs rhs : CombExpr)
  | zext   (expr : CombExpr) (newWidth : Nat)
  | trunc  (expr : CombExpr) (newWidth : Nat)
  deriving Repr

/-- 暫存器宣告：reset 值、下一值運算式、選用致能條件。 -/
structure RegDecl where
  name     : SigId
  width    : Nat
  resetVal : BitVec width
  nextExpr : CombExpr
  enable   : Option CombExpr := none
  deriving Repr

/-- 組合賦值：`target = expr`，串列須為拓撲序（DAG）。 -/
structure CombAssign where
  target : SigId
  expr   : CombExpr
  deriving Repr

/--
子模組實例（roadmap v0.2）。

`childName` 指向模組庫中的子模組（避免遞迴型別）；
`conns` 為 (子模組埠名, 父層訊號名) 連線表：
子模組的輸入埠由父層訊號驅動；子模組輸出埠驅動父層訊號。
未連線的埠會在扁平化後被 `checkModule` 判為未定義 / 懸空。
-/
structure ModuleInst where
  instName  : SigId
  childName : String
  conns     : List (SigId × SigId)
  deriving Repr

structure RtlModule where
  name      : String
  syncReset : Bool := true
  ports     : List PortDecl := []
  combLogic : List CombAssign := []
  regs      : List RegDecl := []
  insts     : List ModuleInst := []
  deriving Repr

deriving instance Inhabited for RtlModule

/-- 狀態更新：`setSig st id v k` 在 `k = id` 時為 `some v`，否則沿用 `st k`。 -/
def setSig (st : State) (id : SigId) (val : Σ w : Nat, BitVec w) : State :=
  fun k => if k == id then some val else st k

@[simp] theorem setSig_self (st : State) (id : SigId) (v : Σ w : Nat, BitVec w) :
    setSig st id v id = some v := by
  simp [setSig]

@[simp] theorem setSig_other (st : State) (id k : SigId) (v : Σ w : Nat, BitVec w)
    (h : k ≠ id) :
    setSig st id v k = st k := by
  simp [setSig, h]

end LeanEDA.HLS
