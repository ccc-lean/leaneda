/-
LeanEDA — 範例輸出腳本（roadmap v0.2 / v0.9）

用法：lake env lean --run scripts/EmitExamples.lean
-/

import LeanEDA

open LeanEDA.HLS

def main : IO Unit := do
  LeanEDA.HLS.Registry.emitAllTo ("build" / "veryl")
  IO.println "emitted examples to build/veryl"
