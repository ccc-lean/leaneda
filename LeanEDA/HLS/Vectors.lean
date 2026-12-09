/-
LeanEDA / HLS — 通用模組向量（roadmap v1.4.2）

對任意 `RtlModule`，以 IR 語義（`evalCombList` / `stepClock`）產生確定性激勵的期望輸出，
並渲染為：
- `<name>.vectors`：每列 `rst 輸入… 期望輸出…`（十六進位）；
- `<name>_tb.sv`：讀取向量檔、驅動輸入、比對輸出的 SystemVerilog testbench。

取樣規則：每週期於時脈負緣後 1 單位時間取樣，此時組合輸出反映「邊緣前」的暫存器值，
與 IR 的 `evalCombList st` 一致（非 reset 的第 0 週期不比對，因 Verilog 暫存器初值為 X）。
-/

import LeanEDA.HLS.Semantic
import LeanEDA.HLS.Basic
import LeanEDA.HLS.AsyncReset

namespace LeanEDA.HLS

/-- 帶索引的串列（List.enum 於此版本不可用）。 -/
def enumL {α : Type} (xs : List α) : List (Nat × α) := (List.range xs.length).zip xs

/-- 第 t 週期、第 i 個輸入的確定性激勵值（寬度 w）。 -/
def stimRaw (t i : Nat) : Nat :=
  (((t + 1) * (2 * i + 3) * 11400714819323198485 + i * 7919) % 2 ^ 64) / 2 ^ 32

/--
第 t 週期、第 i 個輸入的確定性激勵值（寬度 w）。1-bit 控制訊號依相位切換佔空比
（25% / 50% / 75%，每 32 週期換相），使佇列能達到滿與空的狀態；多位元訊號為均勻混合。
-/
def stimVal (t i w : Nat) : Nat :=
  if w = 1 then
    let thr := [64, 128, 192, 32][(t / 32 + i) % 4]!
    if stimRaw t i % 256 < thr then 1 else 0
  else
    stimRaw t i % 2 ^ w

/-- 十六進位字串（無前綴）。 -/
def hexStr (n : Nat) : String := String.mk (Nat.toDigits 16 n)

/-- 訊號值（無定義視為 0）。 -/
def valOf (st : State) (name : SigId) : Nat :=
  match st name with
  | some ⟨_, v⟩ => v.toNat
  | none => 0

/-- 初始狀態：輸入為 0，暫存器為 reset 值。 -/
def initSimState (m : RtlModule) : State := fun k =>
  match m.ports.find? (fun p => p.name == k && p.dir == .input) with
  | some p => some ⟨p.width, 0#p.width⟩
  | none =>
    match m.regs.find? (fun r => r.name == k) with
    | some r => some ⟨r.width, r.resetVal⟩
    | none => none

/--
逐週期模擬：每列 = rst :: 輸入值 ++ 輸出值（取樣於邊緣前）。
第 0 週期 rst = 1，其後 rst = 0。回傳 none 表示 IR 語義失敗（位寬或未定義）。
-/
def simRows (m : RtlModule) : Nat → Nat → State → List (List Nat) → Option (List (List Nat))
  | _, 0, _, acc => some acc.reverse
  | t, n + 1, st, acc =>
    let ins := enumL (m.ports.filter (fun p => p.dir == .input))
    let outs := m.ports.filter (fun p => p.dir == .output)
    let st1 := ins.foldl (fun s (ip : Nat × PortDecl) =>
      setSig s ip.2.name ⟨ip.2.width, BitVec.ofNat ip.2.width (stimVal t ip.1 ip.2.width)⟩) st
    -- 非同步模組另於 t ≡ 20 (mod 37) 施加 reset 脈衝（測試 reset 立即生效）；同步模組的向量不變。
    let rst := t == 0 || (!m.syncReset && t % 37 == 20)
    let row : List Nat :=
      (if rst then 1 else 0) :: (ins.map (fun ip => stimVal t ip.1 ip.2.width))
        ++ (match evalCombList (asyncView m st1 rst) m.combLogic with
            | some c => outs.map (fun p => valOf c p.name)
            | none => outs.map (fun _ => 0))
    match stepClock m st1 rst with
    | some st' => simRows m (t + 1) n st' (row :: acc)
    | none => none

/-- 模擬 `cycles` 週期，回傳各列（rst、輸入、輸出）。 -/
def simVectors (m : RtlModule) (cycles : Nat) : Option (List (List Nat)) :=
  simRows m 0 cycles (initSimState m) []

/-- 向量檔內容。 -/
def renderVectors (rows : List (List Nat)) : String :=
  String.intercalate "\n" (rows.map (fun r => String.intercalate " " (r.map hexStr))) ++ "\n"

/-- 測試平台（SystemVerilog）：檔案基底名 `base`（向量檔 `base.vectors`、模組 `base_tb`），DUT 模組名 `dutName`。 -/
def renderTb (m : RtlModule) (base dutName : String) (checker : Option String := none)
    (withRst : Bool := true) (warm : Nat := 1) : String :=
  let ins := m.ports.filter (fun p => p.dir == .input)
  let outs := m.ports.filter (fun p => p.dir == .output)
  let rng (w : Nat) : String := s!"[{w}-1:0]"
  let inDecl := ins.map (fun p => s!"  logic {rng p.width} {p.name};")
  let outDecl := outs.map (fun p => s!"  logic {rng p.width} {p.name};")
  let tmpIn := ins.map (fun p => s!"  logic {rng p.width} t_{p.name};")
  let tmpOut := outs.map (fun p => s!"  logic {rng p.width} t_e_{p.name};")
  let conns := (ins ++ outs).map (fun p => s!".{p.name}({p.name})")
  let nFields := (if withRst then 1 else 0) + ins.length + outs.length
  let rstCol : List String := if withRst then ["rst_t"] else []
  let rstConn : String := if withRst then ".rst(rst), " else ""
  let rstDecl : List String := if withRst then ["  logic rst;", "  logic rst_t;"] else []
  let rstInit : String := if withRst then "rst = 1; " else ""
  let fmt := String.intercalate " " (List.replicate nFields "%h")
  let scanArgs := String.intercalate ", " (rstCol ++ ins.map (fun p => s!"t_{p.name}")
    ++ outs.map (fun p => s!"t_e_{p.name}"))
  let assigns := (if withRst then ["    rst = rst_t;"] else []) ++ ins.map (fun p => s!"    {p.name} = t_{p.name};")
  let checks := outs.map (fun p =>
    s!"        if (tb_ok && {p.name} !== t_e_{p.name}) begin $display(\"MISMATCH {p.name} k=%0d got=%h exp=%h\", tb_k, {p.name}, t_e_{p.name}); tb_errs = tb_errs + 1; end")
  let lines : List String :=
    [s!"module {base}_tb;",
     "  logic clk = 0;"] ++ rstDecl ++ inDecl ++ outDecl ++ tmpIn ++ tmpOut ++
    [s!"  {dutName} dut (.clk(clk), {rstConn}{String.intercalate ", " conns});"] ++
    (match checker with
     | some cn => [s!"  {cn} chk (.clk(clk), .rst(rst), {String.intercalate ", " conns});"]
     | none => []) ++
    [
     "  always #5 clk = ~clk;",
     "  integer tb_fd;",
     "  integer tb_code;",
     "  integer tb_k;",
     "  integer tb_errs;",
     "  logic tb_ok;",
     "  initial begin",
     s!"    tb_fd = $fopen(\"{base}.vectors\", \"r\");",
     "    if (tb_fd == 0) begin $display(\"VECTORS FAIL: cannot open vectors\"); $finish; end",
     s!"    tb_k = 0; tb_errs = 0; {rstInit}",
     "    while (!$feof(tb_fd)) begin",
     "      @(negedge clk);",
     s!"      tb_code = $fscanf(tb_fd, \"{fmt}\", {scanArgs});",
     s!"      if (tb_code == {nFields}) begin"] ++
    assigns ++
    ["      #1;",
     s!"      tb_ok = (tb_k >= {warm});"] ++
    checks.map (fun c => "  " ++ c) ++
    ["      tb_k = tb_k + 1;",
     "      end",
     "    end",
     "    if (tb_errs == 0) $display(\"VECTORS PASS %0d cycles\", tb_k);",
     "    else $display(\"VECTORS FAIL %0d mismatches\", tb_errs);",
     "    $finish;",
     "  end",
     "endmodule"]
  String.intercalate "\n" lines ++ "\n"

end LeanEDA.HLS
