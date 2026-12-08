/-
LeanEDA CLI（roadmap v0.9）

用法：
  leaneda emit      — 全部範例輸出 Veryl 至 build/veryl/
  leaneda check     — 全部範例良構檢查
  leaneda report    — 全部範例資源報告
  leaneda vectors [name ...] — 產生共模擬向量與測試平台（預設全部範例）
-/

import LeanEDA
import LeanEDA.HLS.Examples.Registry
import LeanEDA.HLS.Vectors

open LeanEDA.HLS
open LeanEDA.HLS.Registry

def usage : String :=
  "usage: leaneda [emit|check|report|vectors [name ...]]"

/-- 全部範例（或指定名稱）的共模擬向量與測試平台（roadmap v1.4.2）。 -/
def genVectors (dir : System.FilePath) (only : List String) (cycles : Nat) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut ok : UInt32 := 0
  for (fname, mod) in examples do
    if only.isEmpty || only.contains fname then
      let target? := if mod.insts.isEmpty then some mod else flattenModule moduleLib mod
      match target? with
      | none => IO.eprintln s!"flatten failed: {fname}"; ok := 1
      | some m =>
        match simVectors m cycles with
        | none => IO.eprintln s!"IR simulation failed: {fname}"; ok := 1
        | some rows =>
          IO.FS.writeFile (dir / s!"{fname}.vectors") (renderVectors rows)
          IO.FS.writeFile (dir / s!"{fname}_tb.sv") (renderTb m fname ("leaneda_examples_" ++ m.name))
          IO.println s!"wrote {fname}.vectors ({rows.length} cycles) and {fname}_tb.sv"
  return ok

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit"] => Registry.emitAllTo ("build" / "veryl"); IO.println "emitted examples to build/veryl"; return 0
  | ["check"] => Registry.checkAll
  | ["report"] => Registry.reportAll; return 0
  | "vectors" :: rest =>
    let cycles := 16
    genVectors ("build" / "sim") rest cycles
  | _ => IO.println usage; return 1
