/-
LeanEDA — 範例輸出腳本（roadmap v0.2）

把所有範例模組的 Veryl 輸出寫入 build/veryl/，供 `veryl check` 驗證。
用法：lake env lean --run scripts/EmitExamples.lean
-/

import LeanEDA

open LeanEDA.HLS

def examples : List (String × RtlModule) := [
  ("counter8", counter8),
  ("shiftreg2", shiftreg2),
  ("counter8_top", counter8Top),
  ("alu8", alu8),
  ("reg_stage", regStage8),
  ("adder_tree_sched", adderTreeSched),
  ("toggle_fsm", toggleRTL)
]

def moduleLib : List RtlModule := [counter8, shiftreg2]

def emitTarget (fname : String) (mod : RtlModule) : IO RtlModule :=
  if mod.insts.isEmpty then pure mod
  else match flattenModule moduleLib mod with
       | some m => pure m
       | none => throw (IO.userError s!"flatten failed: {fname}")

def main : IO Unit := do
  let dir : System.FilePath := "build" / "veryl"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "Veryl.toml")
    "[project]\nname = \"leaneda_examples\"\nversion = \"0.1.0\"\n\n[build]\nreset_type = \"sync_high\"\n"
  for (fname, mod) in examples do
    let target ← emitTarget fname mod
    match emitVeryl target with
    | some s => IO.FS.writeFile (dir / s!"{fname}.veryl") s
    | none => throw (IO.userError s!"emitVeryl failed: {fname}")
  IO.FS.writeFile (dir / "mem_sp.veryl") (emitMemSP 4 8 16 "mem_sp")
  IO.println s!"emitted {examples.length} examples + mem_sp to {dir}"
