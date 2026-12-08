# LeanEDA HLS — API 表面與穩定性承諾（v1.0）

本文件定義 v1.0 凍結的公開 API、語義版本政策與 TCB 清單。
設計規格見 [spec.md](spec.md)，TCB 劃分見 spec §10。

---

## 1. 公開 API 表面（v1.0 凍結）

### 1.1 核心 IR 與語義（`LeanEDA.HLS.Basic` / `Semantic`）

| 宣告 | 類別 | 穩定性 |
|------|------|:---:|
| `SigId` / `State` | 型別別名 | 凍結 |
| `PortDir` / `PortDecl` | 結構 | 凍結 |
| `BinOp`（add/sub/and/or/xor/eq/ult） | 歸納型 | 凍結（新增運算走 minor 版本） |
| `CombExpr` | 歸納型 | 凍結 |
| `RegDecl` / `CombAssign` / `ModuleInst` / `RtlModule` | 結構 | 凍結（新增帶預設值欄位走 minor） |
| `setSig` + `setSig_self` / `setSig_other` | 函數 / 引理 | 凍結 |
| `evalExpr` / `evalCombList` / `nextRegVal` / `updateRegs` / `stepClock` / `runCycles` | 語義 | 凍結 |

### 1.2 良構檢查與層級（`WF` / `Hierarchy`）

| 宣告 | 類別 | 穩定性 |
|------|------|:---:|
| `WFError` / `checkModule` / `sigsRead` / `muxFree` / `muxPositionOk` | 檢查 | 凍結（新增錯誤建構子走 minor） |
| `ModuleInst` / `connLookup` / `renameSig` / `prefixExpr` / `addInst` | 層級 | 凍結 |
| `flattenModule` / `stepClockH` | 語義 | 凍結（v0.2 單層限制保留至 v1.1） |

### 1.3 DSL 與位寬（`DSL` / `Width`）

| 宣告 | 類別 | 穩定性 |
|------|------|:---:|
| `cst` / `var` / `muxE` / `addE` / `subE` / `andE` / `orE` / `xorE` / `eqE` / `ultE` / `zextE` / `truncE` | 建構器 | 凍結 |
| `trunc_sem` / `zext_sem` | 位寬語義定理 | 凍結 |
| `WidthEnv` / `inferWidth` / `buildWidthEnv` | 位寬推導 | 凍結 |

### 1.4 後端（`Printer`）

| 宣告 | 類別 | 穩定性 |
|------|------|:---:|
| `emitVeryl : RtlModule → Option String` | 後端進入點 | 凍結（行為合約：良構輸入必產出通過 `veryl check` 的 Veryl） |
| `binOpToVeryl` / `exprToVeryl` / `lowerAssign` / `fmtLogic` / `fmtPortType` / `render*` | 內部 | 內部（可在 patch 版調整，輸出行為合約不變） |

### 1.5 上層 IR（`MicroArch` / `Schedule` / `Fsm` / `Memory` / `Param` / `Perf`）

| 宣告 | 類別 | 穩定性 |
|------|------|:---:|
| `RegStage` / `regStageStep` / `Fifo2` / `fifo2Step` / `Pipe3` / `pipe3Step` / `pipe3Fold` | 微架構 | 凍結（v1.0） |
| `regStageRTL` / `regStageRTL_refine` | lowering | 凍結 |
| `DfgNode` / `Dataflow` / `asap` / `asapAux` | 排程 | 實驗（minor 版可能調整） |
| `FsmDecl` / `fsmStep` / `fsmPick` / `fsmStep_bound` / `toggleRTL` / `toggleRTL_refine` | FSM | 凍結（v1.0） |
| `MemContents` / `memWrite` / `memRead` / `emitMemSP` | 記憶體 | 凍結（v1.0） |
| `counterOf` / `counterOf_reset_eq` / `counterOf_step_inc_eq` | 參數化 | 凍結 |
| `pipeNStep` / `pipeNFold` / `pipeN_idle` / `pipeN_steady` / `pipeNStep_full` | 參數化管線 | 凍結 |
| `resourceReport` | 資源報告 | 凍結（欄位新增走 minor） |
| `aluMux` / `aluMux_eq_spec` / `alu8_refine_bv` | 自動化 | 凍結 |
| `hls_simp` | tactic | 實驗（無參版本凍結） |

### 1.6 CLI（`leaneda` 執行檔）

| 命令 | 行為 | 穩定性 |
|------|------|:---:|
| `leaneda emit` | 全部內建範例輸出 Veryl 至 `build/veryl/` | 凍結 |
| `leaneda check` | 良構檢查（全過 exit 0） | 凍結 |
| `leaneda report` | 資源報告表格 | 凍結（欄位新增走 minor） |
| `leaneda vectors` | counter8 共模擬向量 + testbench | 凍結 |

---

## 2. 語義版本政策

- **patch（1.0.x）**：錯誤修復、證明強化、內部 printer 調整（輸出行為合約不變）。
- **minor（1.x.0）**：新增 IR 節點 / 建構子 / 錯誤種類 / 函數（帶預設值的欄位新增）、
  實驗 API 升級為凍結。破壞性變更不得出現。
- **major（2.0.0）**：凍結 API 的破壞性變更；必須附遷移指南與
  「破壞點 → 受影響定理清單」（依 I4 流程）。

不變式（roadmap §0 I1–I5）於所有版本持續有效：
`lake build` 全綠零 sorry、定理只增不減、輸出通過 `veryl check`、
IR 變更同步更新 spec、新增 pass 必附精化或等價性證據。

---

## 3. TCB 清單（v1.0 定稿）

| 元件 | 信任層級 |
|------|----------|
| Lean 4 核心邏輯與公理（v4.36.0，`lean-toolchain` 釘選） | 信任根 |
| `Basic` / `Semantic` / `WF` / `Width` 的定義與良構檢查 | 核心 TCB |
| 所有已證定理（零 sorry，CI 驗證） | 核心 TCB |
| DSL combinator / `hls_simp` | 不在 TCB（只產生 IR，bug ⇒ 編譯失敗） |
| `Printer.lean`（emitVeryl） | 邊界：精簡、無狀態、無最佳化；CI `veryl check` 釘選 Veryl 0.23 |
| Veryl → SystemVerilog transpile | Veryl 工具鏈保證 |
| EDA 綜合 / STA / P&R | 明確不在保證範圍（spec §10） |
| 共模擬比對（`scripts/cosim.sh`） | 僅抽查，不構成證明的一部分 |

---

## 4. 可重現建置

- Lean toolchain：`lean-toolchain` 釘選 `leanprover/lean4:v4.36.0`。
- Veryl：0.23.x（`scripts/check_examples.sh` 於 CI 執行）。
- 無外部 Lean 依賴（僅 core + Std）。
