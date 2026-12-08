# LeanEDA HLS — 版本路線圖（v0.1 → v1.0）

版本：0.1
狀態：已完成至 v1.0.0（後續見 roadmap1.x.md）
對應規格：[spec.md](spec.md)（§13 里程碑 M1–M4 已完成）

---

## 0. 總覽

```
v0.1 ──── RTL IR 核心與語義（已完成）
  │
v0.2 ──── 良構檢查、模組層級、測試基建
  │
v0.3 ──── HLS 前端 combinator DSL + 黃金模型精化
  │
v0.4 ──── 微架構 IR：valid/ready 握手、FIFO、管線暫存器
  │
v0.5 ──── 排程 IR：資料流圖 → cycle 排程 → 排程正確性定理
  │
v0.6 ──── 控制流：FSM IR、記憶體模型（RAM / load-store）
  │
v0.7 ──── 證明自動化：bv_decide / grind 整合、參數化生成器
  │
v0.8 ──── 效能證明：latency / throughput 定理、EDA 回饋迴路
  │
v0.9 ──── 工具鏈整合：CLI、共模擬（co-simulation）、LEC、文件
  │
v1.0 ──── API 穩定版：完整端到端旗艦案例 + release engineering
```

### 跨版本不變式（每個版本都必須維持）

| # | 不變式 |
|---|--------|
| I1 | `lake build` 全綠、**零 `sorry`**、零錯誤 |
| I2 | 既有定理不可刪除或弱化；只能新增或強化 |
| I3 | `emitVeryl` 輸出通過 `veryl check`（以 CI 自動驗證） |
| I4 | IR 破壞性變更必須同步更新 spec.md 對應章節與所有下游證明 |
| I5 | 新增 IR pass 一律附「精化定理或等價性測試」，禁止未證明的最佳化 |

---

## 1. v0.1 — RTL IR 核心（✅ 已完成，現行版本）

對應 spec §13 M1–M4。

- ✅ RTL IR（`CombExpr` / `RegDecl` / `RtlModule`）與 cycle 語義（`stepClock` / `runCycles`）
- ✅ 位寬推導（`inferWidth` / `buildWidthEnv`）
- ✅ Veryl 後端 printer（Veryl 0.23 實測：`veryl check` + transpile 通過）
- ✅ `counter8` 範例：reset / 單步遞增 / n 週期歸納定理

---

## 2. v0.2 — 良構檢查、模組層級、測試基建（✅）

**主題：讓 IR 「拒絕錯的」並「組得起來」。**

### 2.1 靜態良構檢查（spec §6.2）✅

- [x] `checkModule : RtlModule → Option WFError`：
  組合迴圈偵測（拓撲序檢查）、雙重驅動、位寬一致（`nextExpr` / `enable` vs `reg.width`）、
  訊號名稱衝突（埠 vs 暫存器 vs wire）。
- [x] `emitVeryl` 強制先通過 `checkModule`（良構是輸出的前置條件）。
- [x] 良構檢查以 kernel 求值（`rfl`）測試：正向 2 例、負向 5 例。

### 2.2 模組層級（hierarchy）✅（v0.2 限制：單層扁平化）

- [x] `ModuleInst` 宣告（模組庫查表 + 連線表），支援子模組實例化與埠連線。
- [x] 層級模組的語義：`stepClockH` = 扁平化後 `stepClock`；
  扁平化結構相等定理 + 語義傳遞定理。
- [x] printer 輸出多檔 / 多模組（`scripts/EmitExamples.lean`）。
- [ ] （延後至 v0.3+）巢狀層級自動遞迴扁平化。

### 2.3 測試與 CI 基建 ✅

- [x] CI：`lake build` + `veryl check`（產出物逐例驗證）自動化。
- [x] 標準測試模組集：計數器、移位暫存器（各附定理）。
- [ ] （延後）簡單 FSM 測試模組（v0.6 FSM IR 後補）。
- [ ] （延後）IR 構建 helper（併入 v0.3 DSL combinator）。

### 驗收標準 ✅

- 含組合迴圈 / 雙重驅動 / 位寬錯誤的模組被 `checkModule` 拒絕（有測試）。
- 兩層層級模組（counter + top wrapper）通過語義與 printer 測試。

---

## 3. v0.3 — HLS 前端 DSL + 黃金模型精化（✅）

**主題：使用者第一次能用「像演算法」的寫法描述硬體，並證明它對。**

### 3.1 純函數黃金模型慣例 ✅

- [x] golden model 慣例：`spec : input → output`（純函數，型別即位寬）。
- [x] 精化定理樣板：組合模組 `evalExpr == spec`（對任意輸入成立）。

### 3.2 Combinator DSL（Lean 內嵌，非 macro）✅

- [x] `HLS.DSL`：`cst` / `var` / `muxE` / `addE` / `subE` / `andE` / `orE` /
  `xorE` / `eqE` / `ultE` / `zextE` / `truncE`，直接產生 `CombExpr`。
- [x] DSL 只產生 IR，TCB 原則 B（spec §3）自動滿足。

### 3.3 第一個精化定理族 ✅

- [x] 8-bit ALU（add/sub/and/or）：`alu8_refine` 對全輸入域成立
  （對 `op` 四值 case 分析 + simp）。
- [x] 位寬語義定理：`trunc_sem`（截斷 == mod 2^nw）、`zext_sem`（零擴充不改變數值）。

### printer 強化 ✅

- [x] mux lowering：Veryl 0.23 的 `if` 是敘述而非運算式，
  `lowerAssign` 把 RHS 頂層 mux 鏈展開為巢狀 if-else；
  新增 WF 規則 `nestedMux`（禁止 mux 出現在 bin / zext / trunc 運算元內）。
- [x] 輸出埠驅動統一進 `always_comb`（Veryl 實測允許對 output port 賦值）。

### 驗收標準 ✅

- 用 DSL 寫 8-bit ALU（add/sub/and/or），附全輸入域精化定理。
- DSL 產生的模組通過 `checkModule` + `veryl check` + transpile。

---

## 4. v0.4 — 微架構 IR：握手與管線（spec §11 起步）（✅）

**主題：引進時序正確性——不只「值對」，還要「每個 cycle 的介面行為對」。**

### 4.1 微架構 IR（MicroArchIR）✅

- [x] `RegStage` 暫存器級、`Fifo2` 深度 2 FIFO、`Pipe3` 三級管線——
  皆為 total 純函數 step 語義。
- [ ] （v0.5+）skid buffer、任意組合函數段、參數化深度（v0.7）。

### 4.2 證明目標 ✅

- [x] 暫存器級：`regStage_stable`（停頓時狀態不變）、`regStage_backpressure`。
- [x] FIFO：`fifo2_stable`、`fifo2_no_accept`（未 ready 時狀態完全不變）、
  `fifo2_backpressure`。
- [x] 管線：`pipe3_latency`（3-cycle latency，第 3 拍 s3 輸出 (true, d)）、
  `pipe3_idle_stay`（空管線維持全空，歸納證明）。
- [ ] （v0.5+）串流式 N 級延遲定理（依賴排程 IR 的介面）。

### 4.3 Lowering ✅

- [x] `regStageRTL`：暫存器級 → RTL IR（mux 鏈實現握手），
  `regStageRTL_refine`：RTL 單步行為 == `regStageStep`，對 8 種輸入組合
  （v / in_valid / out_ready）全 case 分析，任意輸入成立。
- [x] 輸出通過 `veryl check`。
- [ ] （v0.5+）FIFO / 管線的 RTL lowering。

### 驗收標準 ✅

- valid/ready FIFO（深度 2）與 3 級管線：握手定理通過；
  暫存器級 lowering 精化定理通過，輸出 Veryl 通過 `veryl check`。

---

## 5. v0.5 — 排程 IR：資料流 → cycle 排程（✅ 核心）

**主題：HLS 的心臟——排程本身成為被證明的物件。**

### 5.1 排程 IR（ScheduledIR）✅

- [x] 資料流圖表示：`DfgNode`（二元運算 + 依賴）+ `Dataflow`（拓撲序節點串列）。
- [x] 排程結果表示：節點 → cycle 指派（`asap`）。
- [ ] （v0.6+）資源綁定（binding）；（v0.6）定界迴圈表示。

### 5.2 排程正確性 ✅（核心）

- [x] `asapAux_all_ge1`：所有節點排程 cycle ≥ 1（一般性引理，歸納證明）。
- [x] 具體設計依賴序性質：y（cycle 2）> t1（cycle 1）（decide 驗證）。
- [x] **排程精化定理** `adderTree_refine`：排程後（含管線暫存器）模組
  在常數輸入下兩拍輸出 == 資料流語義 `(a + b) + c`，且 cycle 1 節點值落暫存器。
- [ ] （v0.6+）一般化 dep-cycle < node-cycle 引理（需拓撲序唯一性檢查配合）、
  任意 DFG 的自動 lowering。

### 驗收標準 ✅

- 加法樹 DFG → ASAP 排程 → lowering → Veryl（`veryl check` 通過），
  含排程精化定理。FIR 需要乘法運算（BinOp 擴充後，見 v0.7）。

---

## 6. v0.6 — 控制流：FSM 與記憶體（✅ 核心）

**主題：離開純資料流，涵蓋控制密集與狀態密集設計。**

### 6.1 FSM IR ✅

- [x] `FsmDecl`：狀態以 Nat 編號、每狀態轉移表（依序嘗試，首個成立者生效）。
- [x] `fsmStep` 單步語義 + `fsmStep_bound` 可達性定理
  （合法狀態出發永遠停在合法狀態）。
- [x] `toggleFsm` 兩狀態範例 + `toggleRTL` lowering +
  `toggleRTL_refine` 精化定理（8 種狀態 / 輸入組合，全輸入域）。
- [ ] （v0.7+）Moore/Mealy 輸出與握手介面整合；死結 / 不可達靜態檢查。

### 6.2 記憶體模型 ✅（語義核心）

- [x] `MemContents`：函數式記憶體（位址 → 資料）。
- [x] `memWrite` / `memRead` 同步讀寫語義 +
  `memWrite_read`（寫後讀一致）、`memWrite_ne`（不影響其他位址）定理。
- [x] `emitMemSP`：單埠同步記憶體 Veryl lowering（`always_ff (clk)` 無 reset，
  `veryl check` + transpile 通過）。
- [ ] （v0.7+）記憶體讀寫併入 `CombExpr` 運算式語言；雙埠；讀寫衝突編碼。

### 6.3 迴圈控制

- [ ] （v0.7+）迴圈狀態機生成（trip counter + 完成訊號）+ 精化定理。

### 驗收標準 ✅（核心）

- FSM：語義 + 有界定理 + lowering 精化定理 + 輸出 veryl check 通過。
- 記憶體：函數語義 + 一致性定理 + 單埠 Veryl lowering 通過 veryl check。

---

## 7. v0.7 — 證明自動化與參數化（✅ 核心）

**主題：讓證明成本隨設計規模成長得夠慢。**

### 7.1 證明自動化 ✅

- [x] `bv_decide` 整合：`aluMux_eq_spec`（ALU 等價性自動判定，取代手工 case 分析）、
  `alu8_refine_bv`（全鏈路：IR 語義 == BitVec 直接實現）。
- [x] `hls_simp`：模組級證明的標準 simp 套件 tactic（無參版本；
  帶參數版因 tactic quasiquote 的 simpArgs splice 限制延後至 v0.8）。
- [ ] （v0.8）效能基準追蹤。

### 7.2 參數化生成器 ✅

- [x] 位寬參數化：`counterOf w`（對 w = 8/16/32 良構檢查 + 任意 w 的
  reset / 遞增參數化定理）。
- [x] 級數參數化：`pipeNStep` / `pipeNFold` 任意級數管線 +
  `pipeN_idle` 空閒保持定理（雙重歸納：步數 × 級數）。
- [ ] （v0.8+）FIFO 深度參數化（`FIFO.ofDepth n` 握手定理）。

### 驗收標準 ✅

- ALU 精化改由 `bv_decide` 自動化。
- 參數化計數器 / 管線定理對任意參數成立。

---

## 8. v0.8 — 效能證明與 EDA 回饋（✅ 核心）

**主題：把 PPA 迴路接起來——正確性可證、效能可述。**

### 8.1 效能性質定理 ✅

- [x] Latency：`pipe3_full`（3 拍填滿）+ `pipe3_latency`（v0.4，精確輸出時點）。
- [x] Throughput：`pipeN_steady`（穩態吞吐 1 data/cycle，對任意級數成立）+
  `pipeNStep_full` 單步保持引理。
- [ ] （v0.9+）參數化 N 級填充定理（輸入串流形式）；FIR 案例附效能定理
  （需乘法運算，見 v0.7 BinOp 擴充待辦）。

### 8.2 EDA 回饋迴路 ✅（IR 層）

- [x] `resourceReport`：IR 層資源報告（暫存器位元數 / 組合賦值數 / 埠數），
  唯讀、不入 TCB；參數化資源成長定理（counterOf w 的 regBits = w）。
- [x] 回饋驅動調整：參數化生成器（counterOf / pipeN）改參數重新 elaborate 後，
  所有正確性定理為全稱命題、自動重新通過。
- [ ] （v0.9）解析綜合報告（外部工具 JSON）的介面。

### 驗收標準 ✅

- 管線吞吐 / 填充 / latency 定理通過；資源報告隨參數線性成長有定理保證。

---

## 9. v0.9 — 工具鏈整合（✅ 核心）

**主題：從「函式庫」變成「工具」。**

### 9.1 CLI 與專案工作流 ✅

- [x] `leaneda` 執行檔（`lean_exe`）：`emit`（Veryl）、`check`（良構）、
  `report`（資源報告）、`vectors`（共模擬向量）。
- [x] 範例註冊表 `LeanEDA.HLS.Examples.Registry`（CLI 與腳本共用）。
- [ ] （v1.0+）專案描述檔與多模組專案支援；`proof` 子命令。

### 9.2 驗證工具整合 ✅（向量與 harness）

- [x] 共模擬 harness：IR 語義產生期望值向量 + SystemVerilog testbench
  （`leaneda vectors` + `scripts/cosim.sh`，iverilog 可用時自動比對）。
- [ ] （v1.0+）LEC 抽查管線；SVA 產生（握手 / reset 斷言）。

### 9.3 文件與生態 ✅

- [x] 使用者指南：`doc/hls/tutorial.md`。
- [x] 範例庫：計數器、移位暫存器、層級 wrapper、ALU、暫存器級、
  排程加法樹、toggle FSM、單埠記憶體（8 個，全部有 veryl check 驗證）。
- [ ] （v1.0+）API 參考自動產生；FIR 範例（需乘法運算）。

### 驗收標準 ✅

- CLI 全流程 demo：`leaneda check/emit/report/vectors` 單一執行檔完成。

---

## 10. v1.0 — API 穩定版（✅）

**主題：承諾穩定性，交出一個完整的端到端故事。**

### 10.1 旗艦案例 ✅

- [x] `LeanEDA.HLS.Examples.LeanCipher`：Feistel 加密輪（F = R + k，
  (L,R) ↦ (R, L XOR F(R,k))）：
  - 數學規格 + 可逆性定理 `decrypt2_encrypt2`（兩輪、全輸入域、bv_decide 自動判定）
  - RTL 精化 `feistelRTL_refine`（IR 單步語義 == 規格）
  - 輸出通過 `veryl check` + transpile
  - 定理鏈：數學規格 ←（bv_decide）← BitVec 實現 ←（精化）← IR 語義 ←（lowering 精化）← RTL

### 10.2 穩定性承諾 ✅

- [x] API 表面凍結 + 語義版本政策：`doc/hls/API.md`。
- [x] 語義文件：spec.md（§5–§9）+ 各模組 docstring + tutorial.md。
- [x] TCB 清單定稿：`doc/hls/API.md` §3。

### 10.3 Release engineering ✅

- [x] 語義版本政策 + CHANGELOG（`doc/hls/CHANGELOG.md`，v0.1 起完整記錄）。
- [x] 可重現建置：`lean-toolchain` 釘選 Lean 4.36.0、Veryl 0.23.x、無外部 Lean 依賴。
- [ ] （持續）效能回歸追蹤自動化（目前以 CI 編譯時間觀察）。

### 驗收標準 ✅

1. 旗艦案例定理鏈全綠、零 sorry，覆蓋全輸入域（bv_decide）。
2. CI 全綠：Lean build + veryl check（9 個範例輸出）。
3. 文件完整度：spec + roadmap + tutorial + API + CHANGELOG 齊備。

---

## 11. 風險與對策

| 風險 | 影響版本 | 對策 |
|------|----------|------|
| 證明維護成本隨 IR 演進爆炸 | v0.4+ | 每層 IR 精化定理分層維護；IR 變更走 I4 流程 |
| macro / DSL elaboration bug 靜默破壞語義 | v0.3+ | DSL 只產生 IR；IR 檢查 + 定理為唯一信任來源（TCB 原則 B） |
| 大型模組 simp / bv_decide 編譯時間失控 | v0.7 | 效能基準 + 效能回歸追蹤；證明拆小步 |
| 記憶體 / 握手語義設計錯誤導致大規模重做 | v0.4, v0.6 | 先在小案例上證明語義自洽，再擴充元件庫 |
| Veryl 語法演進（如 0.23 的 port 語法變更） | 全部 | printer 白名單 + CI `veryl check` 釘選版本；語法變更只改 printer 一層 |
| 與 EDA 工具的語義落差被誤當成 Lean 保證 | v0.8+ | TCB 邊界文件化（spec §10）；LEC / 共模擬僅為抽查 |

---

## 12. 版本對應 spec 里程碑

| Roadmap | Spec §13 里程碑 |
|---------|-----------------|
| v0.1 | M1–M4 ✅ |
| v0.4 | M5（微架構 IR） |
| v0.5+ | 超出原 M 編號，擴充中 |
