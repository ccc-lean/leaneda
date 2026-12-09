/-
LeanEDA CLI（roadmap v0.9）

用法：
  leaneda emit      — 全部範例輸出 Veryl 至 build/veryl/
  leaneda check     — 全部範例良構檢查
  leaneda report    — 全部範例資源報告
  leaneda vectors [name ...] — 產生共模擬向量與測試平台（預設全部範例）
  leaneda mlp       — 量化 MLP：參考語義、RTL 模擬與 Python 推論的三方比對（roadmap3.x v3.4.0）
-/

import LeanEDA
import LeanEDA.HLS.Examples.Registry
import LeanEDA.HLS.Vectors
import LeanEDA.HLS.Sva
import LeanEDA.HLS.MemSim
import LeanEDA.HLS.IRVerilog
import LeanEDA.HLS.Examples.Mlp

open LeanEDA.HLS
open LeanEDA.HLS.Registry

def usage : String :=
  "usage: leaneda [emit|check|report|vectors [name ...]|sva [name ...]|mem|lec [name ...]|mlp]"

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

/-- 握手斷言檢查模組與其測試平台（roadmap v1.4.3）；僅對含輸出側 valid/ready 通道的範例產生。 -/
def genSva (dir : System.FilePath) (only : List String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut n : Nat := 0
  for (fname, mod) in examples do
    if mod.syncReset && (only.isEmpty || only.contains fname) then
      let target? := if mod.insts.isEmpty then some mod else flattenModule moduleLib mod
      match target? with
      | none => IO.eprintln s!"flatten failed: {fname}"
      | some m =>
        if (outChannels m).isEmpty then continue
        IO.FS.writeFile (dir / s!"{m.name}_sva.sv") (svaChecker m)
        IO.FS.writeFile (dir / s!"{fname}_sva_tb.sv")
          (renderTb m fname ("leaneda_examples_" ++ m.name) (some (m.name ++ "_sva")))
        IO.println s!"wrote {m.name}_sva.sv and {fname}_sva_tb.sv"
        n := n + 1
  if n == 0 then IO.eprintln "no valid/ready output channels found"; return 1
  return 0

/-- 記憶體語義對照（roadmap §2.7 P0-3）：emitMemSP/DP 的 Veryl 與語義模擬向量與測試平台。 -/
def genMem (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  let veryl := dir / ".." / "veryl"
  IO.FS.createDirAll veryl
  IO.FS.writeFile (veryl / "mem_sp.veryl") (emitMemSP 4 8 16 "mem_sp")
  IO.FS.writeFile (veryl / "mem_dp.veryl") (emitMemDP 4 8 16 "mem_dp")
  IO.FS.writeFile (dir / "mem_sp.vectors") (renderVectors (simSP 4 8 64))
  IO.FS.writeFile (dir / "mem_sp_tb.sv")
    (renderTb (memSPPorts 4 8) "mem_sp" "leaneda_examples_mem_sp" none false 16)
  IO.FS.writeFile (dir / "mem_dp.vectors") (renderVectors (simDP 4 8 64))
  IO.FS.writeFile (dir / "mem_dp_tb.sv")
    (renderTb (memDPPorts 4 8) "mem_dp" "leaneda_examples_mem_dp" none false 16)
  IO.println "wrote mem_sp / mem_dp: veryl sources, vectors and testbenches"
  return 0

/-- 參考網表與 yosys 等價性腳本（roadmap §4.2 LEC）。 -/
def genLec (dir : System.FilePath) (only : List String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut n : Nat := 0
  for (fname, mod) in examples do
    if mod.syncReset && (only.isEmpty || only.contains fname) then
      let target? := if mod.insts.isEmpty then some mod else flattenModule moduleLib mod
      match target? with
      | none => IO.eprintln s!"flatten failed: {fname}"
      | some m =>
        match refVerilog m with
        | none => IO.eprintln s!"reference netlist failed: {fname}"
        | some v =>
          IO.FS.writeFile (dir / s!"{fname}_ref.v") v
          let ys := s!"read_verilog -sv ../sim/veryl/{fname}.sv\n" ++
            s!"read_verilog {fname}_ref.v\n" ++
            "proc\n" ++
            s!"miter -equiv -flatten -make_assert -make_outputs leaneda_examples_{m.name} {m.name}_ref miter_{fname}\n" ++
            s!"hierarchy -top miter_{fname}\n" ++
            "sat -seq 40 -set-init-zero -prove-asserts\n"
          IO.FS.writeFile (dir / s!"{fname}.ys") ys
          -- 無界等價（roadmap3.x v3.5.0）：依名稱對應訊號與暫存器，equiv_simple 證明每個對應點，
          -- equiv_induct 以「所有對應點在前幾拍成立」為歸納假設補上其餘的點。
          let eq := s!"read_verilog -sv ../sim/veryl/{fname}.sv\n" ++
            s!"read_verilog {fname}_ref.v\n" ++
            "proc\nopt_clean\n" ++
            s!"rename leaneda_examples_{m.name} gold\n" ++
            s!"rename {m.name}_ref gate\n" ++
            "equiv_make gold gate equiv\nhierarchy -top equiv\n" ++
            "equiv_simple -seq 2\nequiv_induct -seq 2\nequiv_status -assert\n"
          IO.FS.writeFile (dir / s!"{fname}.eq.ys") eq
          n := n + 1
  IO.println s!"wrote {n} reference netlists and yosys scripts"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit"] => Registry.emitAllTo ("build" / "veryl"); IO.println "emitted examples to build/veryl"; return 0
  | ["check"] => Registry.checkAll
  | ["report"] => Registry.reportAll; return 0
  | "sva" :: rest => genSva ("build" / "sim") rest
  | ["mem"] => genMem ("build" / "sim")
  | ["mlp"] => IO.println Mlp.mlpReport; return 0
  | "lec" :: rest => genLec ("build" / "lec") rest
  | "vectors" :: rest =>
    let cycles := 256
    genVectors ("build" / "sim") rest cycles
  | _ => IO.println usage; return 1
