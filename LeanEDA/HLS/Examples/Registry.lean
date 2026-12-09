/-
LeanEDA — 範例註冊表（roadmap v0.9）

所有內建範例模組、良構檢查、資源報告與 Veryl 輸出，
供 CLI（`leaneda` 執行檔）與驗證腳本共用。
-/

import LeanEDA.HLS.Printer
import LeanEDA.HLS.Hierarchy
import LeanEDA.HLS.Perf
import LeanEDA.HLS.Fsm
import LeanEDA.HLS.Examples.Counter
import LeanEDA.HLS.Examples.ShiftReg
import LeanEDA.HLS.Examples.Hierarchy
import LeanEDA.HLS.Examples.Alu
import LeanEDA.HLS.Examples.Scheduled
import LeanEDA.HLS.Examples.LeanCipher
import LeanEDA.HLS.Examples.Fir
import LeanEDA.HLS.Loop
import LeanEDA.HLS.SchedRTL
import LeanEDA.HLS.Fifo2RTL
import LeanEDA.HLS.MemRegs
import LeanEDA.HLS.PipeRTL
import LeanEDA.HLS.Fifo4RTL
import LeanEDA.HLS.SkidRTL
import LeanEDA.HLS.FsmHandshake
import LeanEDA.HLS.CombStageRTL
import LeanEDA.HLS.PathRTL
import LeanEDA.HLS.ArrayRead
import LeanEDA.HLS.AsyncReset
import LeanEDA.HLS.GenFifoRTL
import LeanEDA.HLS.PathRefine
import LeanEDA.HLS.SharedUnit
import LeanEDA.HLS.CDC
import LeanEDA.HLS.FixedPoint
import LeanEDA.HLS.DSLOps
import LeanEDA.HLS.TensorLower
import LeanEDA.HLS.MatmulSeq
import LeanEDA.HLS.Examples.Mlp
import LeanEDA.HLS.Examples.CastOdd

namespace LeanEDA.HLS.Registry

open LeanEDA.HLS

def moduleLib : List RtlModule := [counter8, shiftreg2]

/-- 內建範例（層級範例以扁平化結果為輸出目標）。 -/
def examples : List (String × RtlModule) := [
  ("counter8", counter8),
  ("shiftreg2", shiftreg2),
  ("counter8_top", counter8Top),
  ("alu8", alu8),
  ("reg_stage", regStage8),
  ("adder_tree_sched", adderTreeSched),
  ("toggle_fsm", toggleRTL),
  ("toggle_gen", toggleGen),
  ("ring_gen", ringGen),
  ("add_tree4_pipe", dfgToRtl addTree4 "t3" 8),
  ("fifo2", fifo2Rtl8),
  ("mem_regs", memRegs4x8),
  ("pipe_n3", pipe3RTL8),
  ("fifo4", fifo4Rtl 8),
  ("skid", skidRtl 8),
  ("fsm_buf", fsmBufRtl 8),
  ("comb_stage8", combStageRtl 8 (.bin .xor (var "in_d") (cst 0xFF#8))),
  ("path4_skid", pathRtl 8),
  ("arr_read", arrReadRTL 2 8),
  ("counter_async", asyncCounterRTL 8),
  ("fifo_n3", fifoNRtl 3 8),
  ("fifo_n6", fifoNRtl 6 8),
  ("path4g_skid", pathRtlG 8),
  ("add2_shared", sharedAddRtl 8),
  ("add2_unshared", unsharedAddRtl 8),
  ("sync2", sync2),
  ("fix_mul", fixMulRtl),
  ("fix_add", fixAddRtl),
  ("ops_acc", opsAcc),
  ("tmm2", tensorRtl "tmm2" tMatmul2),
  ("tlin2", tensorRtl "tlin2" tLin2),
  ("tlinrelu", tensorRtl "tlinrelu" tLinRelu),
  ("tdot4", tensorRtl "tdot4" tDot4),
  ("matmul_seq", mmSeq2),
  ("mlp", Mlp.mlpRtl),
  ("cast_odd", castOdd),
  ("feistel_round", feistelRound),
  ("fir4", fir4),
  ("fir4_sched", fir4Sched),
  ("loop_acc", loopAccRTL 8 4 10)
]

/-- 取得可輸出的目標（層級模組先扁平化）。 -/
def emitTarget (fname : String) (mod : RtlModule) : IO RtlModule :=
  if mod.insts.isEmpty then pure mod
  else match flattenModule moduleLib mod with
       | some m => pure m
       | none => throw (IO.userError s!"flatten failed: {fname}")

/-- 同步範例輸出至 `dir`（含 Veryl.toml，reset_type = sync_high）；非同步範例輸出至 `dir ++ "_async"`（reset_type = async_high）。
Veryl 的 reset_type 為專案層級設定，因此兩類必須分屬不同專案。 -/
def emitAllTo (dir : System.FilePath) : IO Unit := do
  let adir : System.FilePath := System.FilePath.mk (dir.toString ++ "_async")
  IO.FS.createDirAll dir
  IO.FS.createDirAll adir
  IO.FS.writeFile (dir / "Veryl.toml")
    "[project]\nname = \"leaneda_examples\"\nversion = \"1.0.0\"\n\n[build]\nreset_type = \"sync_high\"\n"
  IO.FS.writeFile (adir / "Veryl.toml")
    "[project]\nname = \"leaneda_examples\"\nversion = \"1.0.0\"\n\n[build]\nreset_type = \"async_high\"\n"
  for (fname, mod) in examples do
    let target ← emitTarget fname mod
    let d := if mod.syncReset then dir else adir
    match emitVeryl target with
    | some s => IO.FS.writeFile (d / s!"{fname}.veryl") s
    | none => throw (IO.userError s!"emitVeryl failed: {fname}")

/-- 良構檢查全部範例；全過回傳 0，否則回傳 1 並印出錯誤。 -/
def checkAll : IO UInt32 := do
  let mut failed := 0
  for (fname, mod) in examples do
    let target ← emitTarget fname mod
    match checkModule target with
    | none => IO.println s!"[ok]    {fname}"
    | some e => IO.println s!"[FAIL]  {fname}: {repr e}"; failed := 1
  return failed

/-- 印出全部範例的資源報告。 -/
def reportAll : IO Unit := do
  IO.println "module              regBits combAssigns ports"
  for (fname, mod) in examples do
    let target ← emitTarget fname mod
    let r := resourceReport target
    IO.println s!"{fname}  {r.regBits}  {r.combAssigns}  {r.ports}"

end LeanEDA.HLS.Registry
