# LeanEDA HLS Tutorial

從零開始：定義硬體 → 良構檢查 → 證明 → 輸出 Veryl → EDA。
對應規格 [spec.md](spec.md)，版本規劃見 [roadmap.md](roadmap.md)。

## 0. 建置

```sh
lake build            # Lean 套件（零 sorry）
lake build leaneda    # CLI 執行檔
```

## 1. 定義模組（DSL combinator）

```lean
import LeanEDA.HLS.DSL
open LeanEDA.HLS

def alu8Y : CombExpr :=
  muxE (eqE (var "op") (cst 0#2))
    (addE (var "a") (var "b"))
    (muxE (eqE (var "op") (cst 1#2))
      (subE (var "a") (var "b"))
      (muxE (eqE (var "op") (cst 2#2))
        (andE (var "a") (var "b"))
        (orE (var "a") (var "b"))))

def alu8 : RtlModule where
  name := "alu8"
  ports := [
    { name := "op", width := 2, dir := .input },
    { name := "a",  width := 8, dir := .input },
    { name := "b",  width := 8, dir := .input },
    { name := "y",  width := 8, dir := .output }
  ]
  combLogic := [ { target := "y", expr := alu8Y } ]
```

可用建構器：`cst` / `var` / `muxE` / `addE` / `subE` / `andE` / `orE` /
`xorE` / `eqE` / `ultE` / `zextE` / `truncE`。

## 2. 良構檢查與輸出

```lean
example : checkModule alu8 = none := by rfl
example : emitVeryl alu8 |>.isSome := by rfl
```

CLI 一次處理全部內建範例：

```sh
.lake/build/bin/leaneda check   # 良構檢查
.lake/build/bin/leaneda emit    # 輸出 Veryl 至 build/veryl/
.lake/build/bin/leaneda report  # 資源報告（regBits / combAssigns / ports）
```

輸出送 `veryl check` 驗證（Veryl 0.23+）：

```sh
./scripts/check_examples.sh
```

## 3. 黃金模型與精化定理

寫一個純函數規格，證明 IR 語義 == 規格（全輸入域）：

```lean
def aluSpec (op : BitVec 2) (a b : BitVec 8) : BitVec 8 :=
  if op = 0#2 then a + b
  else if op = 1#2 then a - b
  else if op = 2#2 then a &&& b
  else a ||| b

theorem alu8_refine (st : State) (op : BitVec 2) (a b : BitVec 8)
    (hop : st "op" = some ⟨2, op⟩) (ha : st "a" = some ⟨8, a⟩) (hb : st "b" = some ⟨8, b⟩) :
    evalExpr st alu8Y = some ⟨8, aluSpec op a b⟩ := by
  by_cases h0 : op = 0#2
  · simp only [alu8Y, muxE, eqE, addE, subE, andE, orE, cst, var]
    simp [evalExpr, asBit, aluSpec, hop, ha, hb, h0]
  · ...  -- 其餘三個 case 同型
```

BitVec 等價性可交給 `bv_decide` 自動判定（見 `LeanEDA.HLS.Param`）。

## 4. 循序模組

暫存器以 `regs` 描述；`stepClock` 為單步語義
（組合階段 → 時鐘邊緣階段，reset 優先）：

```lean
def counter8 : RtlModule where
  -- 見 LeanEDA/HLS/Examples/Counter.lean
```

定理樣板：先證具體等式（`counter8_step_inc_eq`），再取 witness 得存在式。
多步行為以歸納證明（`counter8_run_enabled`）。

## 5. 微架構 / 排程 / FSM / 記憶體

- 握手與管線：`LeanEDA.HLS.MicroArch`（`RegStage` / `Fifo2` / `Pipe3` +
  穩定性 / 背壓 / latency 定理 + 暫存器級 lowering 精化）。
- 排程：`LeanEDA.HLS.Schedule`（DFG + ASAP + 排程精化）。
- FSM：`LeanEDA.HLS.Fsm`（`fsmStep` + 可達性定理 + lowering 精化）。
- 記憶體：`LeanEDA.HLS.Memory`（函數式語義 + 寫後讀一致 + Veryl lowering）。
- 效能：`LeanEDA.HLS.Perf`（穩態吞吐 / 填充 / 資源報告）。

## 6. 共模擬（co-simulation）

```sh
./scripts/cosim.sh
```

以 IR 語義產生期望值向量與 SystemVerilog testbench；
安裝 iverilog 後自動比對（模擬器結果僅為抽查，不構成 Lean 證明的一部分）。

## 7. TCB 提醒

Lean 定理涵蓋「符合 RTL IR 語義的設計」的邏輯功能與週期行為；
時序收斂、功耗、佈局由 EDA 流程涵蓋（spec §10）。
