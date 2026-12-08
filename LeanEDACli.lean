/-
LeanEDA CLI（roadmap v0.9）

用法：
  leaneda emit      — 全部範例輸出 Veryl 至 build/veryl/
  leaneda check     — 全部範例良構檢查
  leaneda report    — 全部範例資源報告
  leaneda vectors   — 產生 counter8 共模擬測試向量與 testbench
-/

import LeanEDA
import LeanEDA.HLS.Examples.Registry

open LeanEDA.HLS
open LeanEDA.HLS.Registry

def usage : String :=
  "usage: leaneda [emit|check|report|vectors]"

/-- counter8 共模擬：激勵序列 (rst, en)。 -/
def counter8Stim : List (Bool × Bool) :=
  [(true, false), (false, true), (false, true), (false, true),
   (false, false), (false, false)]

/-- 以 IR 語義模擬 counter8，產生每 cycle 的期望 cnt 值。 -/
def counter8Expected : List (Bool × Bool × Nat) :=
  loop counter8Stim (fun k =>
    if k = "cnt" then some ⟨8, 0#8⟩
    else if k = "en" then some ⟨1, 0#1⟩
    else none) []
where
  loop : List (Bool × Bool) → State → List (Bool × Bool × Nat) → List (Bool × Bool × Nat)
    | [], _, acc => acc
    | (rst, en) :: rest, st, acc =>
      let st := setSig st "en" ⟨1, BitVec.ofBool en⟩
      match stepClock counter8 st rst with
      | some st' =>
        match st' "cnt" with
        | some ⟨_, v⟩ => loop rest st' (acc ++ [(rst, en, v.toNat)])
        | none => loop rest st' (acc ++ [(rst, en, 0)])
      | none => loop rest st (acc ++ [(rst, en, 0)])

/-- 產生 counter8 testbench 與期望值檔。 -/
def genVectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  -- 期望值檔：rst en expected_cnt
  let mut lines : List String := []
  for (rst, en, cnt) in counter8Expected do
    lines := lines ++ [s!"{if rst then 1 else 0} {if en then 1 else 0} {cnt}"]
  IO.FS.writeFile (dir / "counter8.expected") (String.intercalate "\n" lines ++ "\n")
  -- testbench
  let tb := "
module tb;
  logic clk = 0;
  logic rst, en;
  logic [7:0] cnt_out;
  integer i;
  integer expected;

  counter8 dut (.clk(clk), .rst(rst), .en(en), .cnt_out(cnt_out));

  always #5 clk = ~clk;

  initial begin
    rst = 1; en = 0;
    @(negedge clk);
    for (i = 0; i < 6; i = i + 1) begin
      case (i)
        0: begin rst = 1; en = 0; end
        1: begin rst = 0; en = 1; end
        2: begin rst = 0; en = 1; end
        3: begin rst = 0; en = 1; end
        4: begin rst = 0; en = 0; end
        5: begin rst = 0; en = 0; end
      endcase
      @(negedge clk);
      $display(\"%0d %0d %0d\", rst, en, cnt_out);
    end
    $finish;
  end
endmodule
"
  IO.FS.writeFile (dir / "counter8_tb.sv") tb
  IO.println "wrote counter8_tb.sv and counter8.expected"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit"] => Registry.emitAllTo ("build" / "veryl"); IO.println "emitted examples to build/veryl"; return 0
  | ["check"] => Registry.checkAll
  | ["report"] => Registry.reportAll; return 0
  | ["vectors"] => genVectors ("build" / "sim"); return 0
  | _ => IO.println usage; return 1
