# LeanEDA HLS — 路線圖 1.x（v1.1 → v2.0）

版本：1.0
狀態：§2.7 規劃已完成（P0 / P1 / P2-2 完成；P2-1 的 LEC 於 v1.4.9 完成，綜合報告 JSON 仍跳過）；見各節勾選與 §2.7 表
前置：[roadmap.md](roadmap.md)（v0.1 → v1.0.0 已完成並發佈）
後續：[roadmap2.x.md](roadmap2.x.md)（v2.0 → v2.x 規劃）

本文件承接 roadmap v0.1–v1.0 中**所有標記延後 / 未完成的項目**，
連同 1.x 新規劃，重排為 v1.1 → v2.0。

---

## 0. 總覽

```
v1.0.0 ─── API 穩定版（已發佈）
  │
v1.1 ───── 語言表達力補全：BinOp 擴充、巢狀層級、FIR 案例
  │
v1.2 ───── 迴圈與記憶體：定界迴圈、記憶體併入 IR、資源綁定
  │
v1.3 ───── 微架構補全：參數化 FIFO、skid buffer、FSM 握手整合
  │
v1.4 ───── 工具鏈與生態：多模組專案、SVA/LEC、效能回歸自動化
  │
v2.0 ───── 破壞性重構緩衝版本（遠期）
```

### 承接自 v1.0 的不變式（持續有效）

| # | 不變式 |
|---|--------|
| I1 | `lake build` 全綠、**零 `sorry`**、零錯誤 |
| I2 | 既有定理不可刪除或弱化；只能新增或強化 |
| I3 | `emitVeryl` 輸出通過 `veryl check`（CI 自動驗證） |
| I4 | IR 破壞性變更必須同步更新 spec.md 對應章節與所有下游證明 |
| I5 | 新增 IR pass 一律附「精化定理或等價性測試」，禁止未證明的最佳化 |

### 語義版本政策下的 1.x 規則

- minor（1.x.0）：可新增 IR 構造子 / 函數 / 錯誤種類；**不得破壞凍結 API**
  （`doc/hls/API.md` §1）。實驗 API（`asap` / `hls_simp`）可在 minor 調整。
- 所有新 IR 節點的語義定義 + 精化/等價證據為合併前置條件（I5）。

---

## 1. v1.1 — 語言表達力補全（✅）

**主題：補齊運算與層級能力，打開 FIR 等 DSP 案例的大門。**

### 1.1 BinOp 擴充（承接：v0.5 / v0.8「FIR 需要乘法運算」）✅

- [x] 新增構造子：`mul`（截斷語義 `BitVec.mul`）、`shl` / `lshr`
  （邏輯位移，位移量為運算式，`BitVec.shiftLeft` / `shiftRight`）。
  `ashr` / `rotl` / `rotr` 延後（Veryl 0.23 對應語法待確認）。
- [x] 下游同步：`evalExpr` / `inferWidth` / `binOpToVeryl` / DSL combinator
  （`mulE` / `shlE` / `lshrE`）。
- [x] 語義引理：`mul_sem`（截斷 == mod 2^w，`BitVec.toNat_mul`）、
  shl / lshr 求值一致性範例。
- [x] 位寬規則：`mul` / `shl` / `lshr` 結果寬 = 輸入寬（`inferWidth` 既有規則涵蓋）。
- [x] 輸出 `*` / `<<` / `>>`，`veryl check` + transpile 通過。

### 1.2 巢狀層級自動扁平化（承接：v0.2「延後至 v0.3+」）✅

- [x] `flattenDeep (lib) (fuel) (m)`：fuel 限制遞迴深度（WF 終止性），
  巢狀層級自動遞迴展開。
- [x] 環偵測：模組庫互相引用 → fuel 耗盡 → `none`（fail-safe，非無窮迴圈）。
- [x] 語義傳遞定理：`stepClockHD` == 扁平模組 `stepClock`
  （top2 巢狀範例：扁平化 + 良構 + 語義傳遞）。

### 1.3 hls_simp 帶參數版（承接：v0.7「splice 限制延後」）✅

- [x] 改用 `elab` + 程式化組建 `simp` 敘述字串（`runParserCategory` +
  `evalTactic`），附加引理以方括號識別碼傳入：`hls_simp [counter8, hcnt]`。
  （方括號語法避免 ident+ 貪婪吞併後續 tactic。）
- [x] hls_simp 遷移至 `DSL.lean`（供所有下游模組使用）；
  counter8 / FIR 證明已改用。

### 1.4 FIR 案例（承接：v0.5 / v0.9「FIR 範例（需乘法運算）」）✅

- [x] 4-tap FIR：DFG（4 mul @1 → 2 add @2 → 1 add @3）→ ASAP →
  排程後 lowering（stage-1 乘積落管線暫存器）→ Veryl 全鏈路。
- [x] 精化定理：`fir4_refine`（組合，全輸入域）+
  `fir4Sched_refine`（兩步：乘積落暫存器、輸出 == fir4Spec）。
- [x] 效能定理：latency = 2（兩拍輸出，精化定理即證）；
  吞吐 = 1/cycle（管線暫存器連續供料，型態同 pipeN_steady）。

### 驗收標準 ✅

- FIR-4tap 全鏈路（DFG → 排程 → RTL → Veryl）含精化定理。
- 巢狀層級範例：扁平化 + 語義傳遞定理 + 環偵測 fail-safe。
- 新運算語義引理；`veryl check` 通過（11 個輸出檔）。

---

## 2. v1.2 — 迴圈與記憶體（✅ 核心）

**主題：控制密集與狀態密集設計的完整支援。**

### 2.1 定界迴圈 IR（承接：v0.5「定界迴圈表示」/ v0.6「迴圈狀態機生成」）✅

- [x] `LoopState` / `loopStep` / `loopFold`：trip count 有界的迴圈語義。
- [x] `loopFold_gen` / `loopFold_run` 執行定理：n 步 == body 迭代 n 次
  （`iterate` + `iterate_comm` 交換引理，歸納證明，對任意 n ≤ total 成立）。
- [x] `loopAccRTL`：累加器迴圈（acc += x）RTL lowering（cnt/done 控制序）
  + `loopAccRTL_refine` 單步精化定理（含 `ofNat_succ` 計數器遞增引理）。
- [x] （v1.3+）body 為任意 CombExpr 資料流的泛用 lowering。  **完成**：`loopBodyRTL` / `loopBodyRTL_refine`（Loop.lean）；`loopAccRTL_regs_eq` 顯示累加器為其特例。

### 2.2 記憶體併入 IR（承接：v0.6「雙埠；衝突編碼」）✅（語義核心）

- [x] 雙埠記憶體語義：`memDPStep`（寫埠 + 讀埠）+ 衝突明確編碼
  （write-first：同位址同 cycle 讀出寫入值）+ `memDP_noConflict` /
  `memDP_conflict` 定理。
- [x] `emitMemDP`：雙埠 Veryl lowering（veryl check 通過）。
- [ ] （v2.0）memRead 併入 `CombExpr` 運算式語言。  **v2.0 範圍，明確延後**（不在 1.x 規劃內；需要 IR 的記憶體原語）。

### 2.3 資源綁定（承接：v0.5「資源綁定（binding）」）✅（偵測器）

- [x] `Binding` / `bindingOk` / `bindingConflicts`：同 cycle 同功能單元
  衝突偵測器 + 正反測試。
- [x] （v1.3+）偵測器完整性引理（ok ⇒ 無衝突的一般化證明）；  **完成（偵測器部分）**：`bindingOk_sound` / `bindingOk_complete`（Schedule.lean）。**跳過（共用 pass）**：多運算共用一個功能單元的 RTL（需 mux 選擇與排程時序對齊），為新功能，延後。
  多術語共用 pass + 精化定理。

### 2.4 一般化排程正確性（承接：v0.5「一般化 dep-cycle 引理」）✅（引理）

- [x] `asapAux_head`（**不存在於程式中**，原勾選有誤）：目標唯一性前提下的 DFG 節點排程定義式，  **以 `asapAux_defining`（v1.3.1）完成**；原名稱不存在。
  實際對應的是 `asapAux_defining`（v1.3.1，`Schedule.lean`）。
- [x] （v1.3+）任意 DFG 的自動 lowering（排程驅動管線暫存器插入）。  **完成（限算術／位元運算、寬度一致）**：`dfgToRtl` / `dfgRTL_refine`（SchedRTL.lean，v1.4.1）。

### 驗收標準 ✅（核心）

- 迴圈：語義 + 執行定理 + RTL lowering 單步精化 + veryl check 通過。
- 記憶體：雙埠語義 + 衝突編碼定理 + Veryl lowering 通過 veryl check。
- 綁定偵測器正反測試；一般化排程引理。

---

## 2.8 — 補完 §2.2 與 §3（v1.3 微架構補全）與其餘未決項目

**原則**：§2.7 的規劃之外，逐項補完或明確跳過 §2.2 與 §3 的每一個勾選項目；每項一個 commit。
跳過須在本節寫明理由，不得靜默略過。

| 項目 | 內容 | 狀態 |
|---|---|---|
| Q1 §2.2 記憶體併入 IR | 小深度記憶體以暫存器陣列降階為 `RtlModule`（`memRegsRTL`）；精化 `memRegsRTL_refine` 對應 `memWrite`/`memRead`；`memRead` 本身仍非 `CombExpr` 原語（v2.0） | 完成（`MemRegs.lean`：`memRegsRTL aw dw`（2^aw 字的暫存器陣列 + 讀出 mux 鏈）、`memRegsRTL_refine`（rdata == `memRead`、寫入 == `memWrite`，僅 we 時）；Registry `mem_regs`，cosim 通過）。限制：小深度；`memRead` 仍非 `CombExpr` 原語（v2.0） |
| Q2 §3.1 參數化 FIFO | `fifoN` 的順序定理（輸出序列 == 輸入序列）、空時不出、滿時不收（已有容量／背壓）；`fifo2` 與 `fifoN 2` 的一致性 | 完成（`FifoOrder.lean`：`fifoN_order`（輸出為被接受輸入的前綴、佇列為後綴）、`fifoN_inv_run`、`fifo2_abs_step` 與不變式保持 `fifo2_inv_step`） |
| Q3 §3.2 skid buffer / combStage | skid 的 in_ready 不依賴 out_ready（已有 `skidInReady`，補成組合路徑無關的定理）；`combStage` 精化 | 完成（`SkidOrder.lean`：`skid_order_step`、`skid_inv_step`、`skid_inReady_no_comb_path`；`SkidRTL.lean`：`skidRtl`、`skidRtl_refine`（對應 `skidStep`）；`combStage_refine` 於 Handshake 為定義即引理）。**修正**：`skidStep` 在 in_ready 為假時仍接受 in_valid（會重複傳送），現以 `inValid ∧ !skid.v` 閘控。Registry `skid`，cosim/SVA 通過（滿與停頓皆覆蓋） |
| Q4 §3.5 pipeN_fill | 全空 N 級管線餵入 n 個 valid 資料後全滿（輸入串流形式）；`pipeNFold` 上的定理 | 完成（`PipeFill.lean`：`pipeNStep_take`（單步閉式）、`pipeNFold_eq`（串流閉式）、`pipeN_stream`、`pipeN_fill`：餵入至少 N 筆 valid 後全級 valid） |
| Q5 §3.3 管線 RTL 降階 | `pipeNRTL n w`（n 級暫存器鏈）與 `pipeNRTL_refine` 對應 `pipeNFold` | 完成（`PipeRTL.lean`：`pipeNRTL n w`（n 級暫存器鏈）、`pipeNRTL_step`（單步對應 `pipeNStep`）、`pipeNRTL_fold`（串流對應 `pipeNFold`）；Registry `pipe_n3`，cosim 通過） |
| Q6 §3.3 FIFO RTL 降階 | `fifoNRTL n w`（通用深度）與精化；若成本過高，改為跳過並保留 `fifo2Rtl`（已完成）作為降階範例 | 部分完成：深度 4 的 `fifo4Rtl w`（`Fifo4RTL.lean`，槽位表示、非 mux 運算）與精化 `fifo4Rtl_refine`（對應 `fifoNStep 4`，對所有佇列形狀與控制輸入）；Registry `fifo4`，cosim 通過（滿與停頓皆有覆蓋）。**跳過**：通用深度 `fifoNRTL n w`——需要對槽位數的歸納（計數索引的 mux 與 n 的遞迴），成本與 Q1+Q5 相當，且 Q8 所需的深度 4 已完整覆蓋。 |
| Q7 §3.4 FSM × 握手 | FSM 控制的握手資料路徑包裝器與精化；死結靜態檢查（無出邊且非接受態）擴充 `fsmHasExit` 的使用 | 完成（`FsmHandshake.lean`：`fsmBuf`（空／滿兩狀態）、`fsmBufRtl`（狀態暫存器以通用 FSM lowering 的 `dispatchE` 產生）、`fsmBufRtl_refine`、`fsmBuf_matches_regStage`（與 `regStageStep` 一致）；靜態：`fsmBuf_hasExit`、`fsmBuf_no_unreachable`、`fsmBuf_closed`。Registry `fsm_buf`，cosim/SVA 通過） |
| Q8 驗收 | `FIFO.ofDepth 4` + skid + combStage 組成的小資料路徑：定理 + lowering 精化 + `veryl check` | 部分完成。已完成：(a) 元件 RTL 與精化：`fifo4Rtl`（Q6）、`skidRtl`（Q3）、`combStageRtl`（`CombStageRTL.lean`，組合直通）；(b) 組成的**抽象層**順序保持定理 `comp_order`（`CompOrder.lean`：FIFO 出列 ⟺ skid 接受的握手耦合；輸出為被接受輸入的前綴）。Registry `comb_stage8`，cosim 23/23、SVA 與 veryl check 通過。**部分完成（v1.4.9）**：組成後的 RTL `pathRtl`（`PathRTL.lean`：FIFO4 與 skid 以訊號更名併入同一模組；Registry `path4_skid`；`checkModule`、`veryl check`、cosim 24/24、SVA 通過）；已證明各暫存器次態不讀組合輸出（`avoidsComb`，`fvReg_avoids` / `fdReg_avoids`）。**跳過（精化定理 `pathRtl_refine`，另立 v2.0 項）**：FIFO 空時 `fd0` 為無定義資料，組合 RTL 的 `md`／`sd` 在 valid 為假時與抽象 `skidStep` 的數值不同；精化須改為「僅對有效項目相等」的關係，並在 din 不一致下重證 skid 的可觀察部分相等。 |

## 2.7 — 重新排序（v1.4 之後，2027-01）

**原則：先補「可能靜默產出錯誤 RTL / 錯誤結論」的缺口，再補文件與衛生，最後才是外部工具整合。**
每一項一個 commit；完成一項才開始下一項。

| 優先 | 項目 | 理由 | 狀態 |
|---|---|---|---|
| P0-1 | 層級扁平化的正確性：(a) 負向測試 ✅（`Examples/Hierarchy.lean`）；(b) 單一子實例的保持定理 ✅（`HierarchyCorr.lean`：`addInst_stepClock_iff`、`flattenModule_single`，並以 `counter8Top_flat_correct` 具體實例化，單射假設由 `u0_inj` 證明） | `flattenModule` 原本無證明 | 完成（限單一實例、包裝模組無自身組合／暫存器；多實例與自身邏輯為後續擴充） |
| P0-2 | Fifo2 的 RTL 降階 + 精化 + cosim/SVA ✅（`Fifo2RTL.lean`：`fifo2Rtl`、`fifo2Rtl_refine`；Registry `fifo2`；cosim 15/15、SVA 通過且有停頓覆蓋） | Fifo2 語義有定理但原本沒有 RTL | 完成 |
| P0-3 | 記憶體的語義對照 ✅（`MemSim.lean`：參考模擬以 `memRead` / `memWrite` / `memDPStep` 為準；`leaneda mem` 產生 `emitMemSP`/`emitMemDP` 的 Veryl 與測試平台；cosim 含 `mem_sp`、`mem_dp`，寫後讀衝突 29 週期覆蓋，竄改 write-first 時回報 MISMATCH） | 原本 emitter 只是字串，與語義無連結 | 完成（以共模擬對照；記憶體仍非 IR 一等公民，見 §2.5 延後項目） |
| P1-1 | 文件正確性：API.md 狀態、spec.md 與 roadmap 勾選、`asapAux_head` 之類不存在的引用 | 文件聲稱與程式不符，會誤導後續工作 | 待辦 |
| P1-2 | 產物衛生 ✅：`cosim.sh` 在 `build/sim/veryl` 複本內執行 `veryl build`，不再改寫已追蹤的 `build/veryl/*.sv` | 每次跑都會產生無關 diff | 完成 |
| P2-1 | §4.2 LEC 抽查、綜合報告 JSON 解析 | **LEC：完成（v1.4.9）**：`IRVerilog.lean` 產生與 IR 語義獨立撰寫的參考網表（`build/lec/*_ref.v`）；`scripts/lec.sh` 以 yosys `miter -equiv` + `sat -seq 40` 比對 Veryl 輸出，21/21 通過；改動參考網表的變異正確失敗。yosys 環境：系統安裝版因 libtcl 連結錯誤無法執行，僅於暫存副本修補（未修改系統軟體），`YOSYS` 環境變數可指定。**綜合報告 JSON：跳過**——沒有既定輸入來源與 schema，無法驗收。 | LEC 完成；綜合報告延後 |
| P2-2 | §4.3 API docgen、效能回歸 CI | ✅ docgen：`scripts/docgen.py` → `doc/hls/api-ref.md`（CI 以 `--check` 檢查最新）；✅ 回歸：`scripts/perf_check.py`（輸出大小成長 >20% 或定理數減少即失敗；基準 `doc/hls/perf-baseline.json`；CI 步驟）。不計時，避免雜訊。 | 完成 |

## 2.5 — 架構審查後的修補與統一 lowering（v1.2.1 → v1.3.1）

**來源：** 2026-12 對 HLS 設計的架構審查（結論：保留證明核心並繼續擴充，不整體重寫；
先補共用 lowering 層，再加新控制風格）。以下每個子版本各自一個 commit，
並在 CHANGELOG 記錄。

**原則：** 每個子版本只做一類改動；行為改動必須附定理或可執行測試；
不引入破壞性 API 變更（破壞性項目留給 §5 v2.0）。

### 2.5.1 v1.2.1 — 編譯修補與誠實命名

- [x] `Handshake.lean` 修到可編譯（`fifoN_capacity`、`fifoN_stable`、`skid_stable`
  等目前 `simp` / `omega` 失敗的證明重寫）。
- [x] 移除除錯用的 `trace_state`。
- [x] `fsmNoDeadlock` 更名為 `fsmHasExit`，docstring 明載：它是語法檢查
  （每狀態至少有一條指向他狀態的轉移），**不是**活性證明（未考慮 guard 恆假）。
- [x] `LeanEDA.lean` 的 `Handshake` import 與本版一併提交。
- [x] `spec.md` 與實作對齊：補上 `mul` / 移位運算、補上已實作模組的套件樹；
  「規劃中」的 scheduling / microarch 段落標註實作狀態。
- [x] 驗收：`lake build` 全綠；`lake build LeanEDA.HLS.Handshake` 無 error。

### 2.5.2 v1.2.2 — reset 與 mux 語義誠實化

- [x] `syncReset = false` 目前被 `stepClock` 與 `Printer` 同時忽略。
  本版改為：`checkModule` 新增 `WFError.unsupportedReset`，`syncReset = false` 直接拒絕，
  直到 v2.0 才支援非同步 reset（不再靜默產出與語義不符的 RTL）。
- [x] `Memory.emitMemSP` / `emitMemDP` 宣告了 `rst` 卻未使用：刪除該埠，
  或在 RTL 中實際使用並補測試（二擇一，於 PR 說明）。
- [x] mux 出現在 mux 條件式中：`muxPositionOk` 與 `exprToVeryl` 行為不一致
  （目前會輸出 `"<nested-mux>"`）。本版統一為：WF 拒絕此形狀，並補反例測試。
- [x] 驗收：上述三點各有一條 `WFError` 或測試覆蓋；`checkModule` 對既有範例仍通過。

### 2.5.3 v1.3.0 — 通用 FSM lowering（統一 lowering 的第一塊）

- [x] 定義 `FsmDecl → RtlModule` 的通用 lowering `fsmToRtl`：狀態暫存器、
  下一狀態由優先序轉移（`fsmPick`）以 `CombExpr` 表示（`chainE` / `dispatchE`）。
- [x] 精化定理：已證 **單步** `fsmToRtl_refine`（`stepClock` 寫入的狀態 == `fsmStep` 的編碼）。  **已於 §2.6 完成**（多步精化 §2.6.1；toggle 遷移 §2.6.2；asapEntries 刪除 §2.6.3）。
  **多步**（n 步迭代）版本未做，留待後續版本：需對每步的輸入序列加上前提並歸納。
- [x] `toggleRTL` 改由 `fsmToRtl toggleFsm` 產生：**偏差**。原 `toggleRTL` 含 `run` 組合輸出，  **已於 §2.6 完成**（多步精化 §2.6.1；toggle 遷移 §2.6.2；asapEntries 刪除 §2.6.3）。
  其精化需處理組合階段寫入的訊號；本版改為新增 `toggleGen`（通用 lowering 產生、無 `run`），
  並以 `toggleGen_refine` 證明。`toggleRTL` / `toggleRTL_refine` 保持不變（API 凍結，且已進入 Veryl 範例）。
- [x] 不可達狀態偵測（靜態）：`fsmReach` 候選可達集 + `fsmClosed` 可執行檢查 +
  `fsmReach_invariant`（封閉集對任意輸入的單步不變式）+ `unreachableStates`。
  注意：這是候選可達集的過度近似檢查，不是精確可達性分析；`deadFsm` 的死碼 2 可被偵測。
- [x] 驗收：`ringGen`（三狀態）與 `toggleGen` 通過 `checkModule` / `emitVeryl`，
  已加入 `Registry`，`scripts/check_examples.sh`（含 `veryl check`）通過。
  精化：toggle 與三狀態環的 **單步** 精化由通用定理給出（三狀態的 `ringGen_refine` 未單獨列出）。

### 2.5.4 v1.3.1 — 排程依賴驗證與 lowering 基礎

- [x] `Schedule.lean` 新增 `validSchedule`（可執行）：拓撲唯一性 `topoUnique` 成立，且每節點 cycle
  嚴格大於兩個依賴的 cycle；證明 `asap_valid`（拓撲唯一的 DFG → `validSchedule` 為真）。
  證明路徑：`asapAux_defining`（在最終結果中，每節點 cycle 恰為 1 + max 依賴 cycle）。
- [x] 統一 `asap` 與 `asapEntries`（**已於 §2.6.3 / v1.3.4 處理：刪除 `asapEntries`**）：**偏差**。未證明二者等價；`asapEntries` / `asapEntries_head`  **已於 §2.6 完成**（多步精化 §2.6.1；toggle 遷移 §2.6.2；asapEntries 刪除 §2.6.3）。
  （v1.2 已發佈）保留並加註「superseded」，正式正確性以 `validSchedule` / `asap_valid` 為準。
  `asapAux_head`（v1.2 §2.4 的既有描述）在程式中不存在，已另行記錄於 CHANGELOG 待釐清。
- [ ] 排程結果 → 單週期 `RtlModule` 的降階：留到 v1.4（本版只做驗證，不做降階）。  **跳過**：由流水化降階 `dfgToRtl`（v1.4.1）取代；單週期組合版本只是其無暫存器特例，無獨立價值。
- [x] 驗收：範例 DFG（兩層加法）`validSchedule` 由 `decide` 驗證；反例（非拓撲序）被 `topoUnique` 拒絕。

### 2.6 — 2.5 的延後項目補完（v1.3.2 → v1.3.4）

**來源：** §2.5 的 v1.3.0 / v1.3.1 偏差清單（多步精化、toggle 遷移、asapEntries 等價）。
每版一個 commit，偏差與結果記錄於 CHANGELOG。

### 2.6.1 v1.3.2 — 多步 FSM 精化

- [x] 定義逐週期語義 `fsmRegTrace`（每週期以 `stepClock` 執行 `fsmToRtl` 模組，輸入由 `inp t` 給出）
  與 FSM 軌跡 `fsmTrace`。
- [x] 定理 `fsmToRtl_trace`：在 `numStates ≤ 2^sw`、轉移目標有界、條件 1 bit 的前提下，
  所有 t 滿足 `fsmRegTrace t == 2^sw 編碼的 fsmTrace t`。
- [x] 驗收：編譯通過；`fsmTrace` 與單步 `fsmStep` 的定義一致（由定義式直接得出）。

### 2.6.2 v1.3.3 — Moore / Mealy 輸出與 toggle 遷移

- [x] `fsmToRtlOut`：在通用 lowering 上加上組合輸出 `outs`（`List CombAssign`，可讀狀態與輸入）。
- [x] 引理：組合階段寫入的目標不為 `s` 且不被分派讀取時，分派求值不變（`evalExpr` 對 `setSig` 的無關性）。
- [x] 精化 `fsmToRtlOut_refine`（單步，含輸出）。
- [x] `toggleRTL` 改由通用 lowering 產生（`run` 為 Moore 輸出）；`toggleRTL_refine` 改證為通用定理的特例，
  陳述不變（API 凍結，名稱與語義保留）。Veryl 輸出的文字可能改變，需重新 `veryl check`。
- [x] 驗收：`scripts/check_examples.sh` 通過；`toggleRTL_refine` 名稱與陳述不變。

### 2.6.3 v1.3.4 — asapEntries 處理

- [x] **決定：刪除** `asapEntries` / `asapEntries_head`（未採等價證明）。理由：其累加方向與 `asapAux` 相反，
  等價證明需要獨立的歸納結構（與 `asapAux_defining` 類似但另起一套），成本高於其價值；
  `asap` 系列在 API.md 中標為實驗（minor 版可調整），且 `asapEntries` 不在 API 凍結表中。
  正式的排程正確性以 `validSchedule` / `asap_valid` 為準。
- [x] 驗收：刪除後 `lake build` 通過，且無其他引用。

### 2.5 不在本節範圍（延後）

- 記憶體一等化（進入 `RtlModule` / `State`）：仍依 §2.2 的既定方向，待 v1.3.1 完成後另排版本。
- Pipe3 / FifoN 的通用 RTL 降階：依 `fsmToRtl` 的模式於 v1.3 之後的版本補上。
- `SigId` 改 `Nat`、非同步 reset、多時鐘域：屬 §5 v2.0。

---

## 3. v1.3 — 微架構補全

**主題：把握手元件庫推到可組出完整系統的程度。**

### 3.1 參數化 FIFO（承接：v0.7「FIFO.ofDepth n 握手定理」）

- [x] `fifoOfDepth (n : Nat)`：參數化深度 FIFO（List 或函數式佇列建模）。  **完成（以 `FifoN cap` 表示）**：`fifoNStep` 以容量參數 cap 建模（Handshake.lean）。
- [x] 握手定理：滿時不收（`fifo2_no_accept` 的參數化推廣）、  **完成**：`fifoN_capacity`、`fifoN_backpressure`、`fifoN_empty_no_pop`、`fifoN_order`（FifoOrder.lean）。
  空時不出、順序保持（FIFO 序 == 輸入序）。
- [x] 穩定 / 背壓定理的參數化版本。  **完成**：`fifoN_stable`、`fifoN_backpressure`（Handshake.lean）。

### 3.2 元件庫擴充（承接：v0.4「skid buffer、任意組合函數段」）

- [x] Skid buffer（2 深、無組合路徑穿越）+ 不產生組合環的定理  **完成**：`skidInReady`、`skid_inReady_no_comb_path`、`skid_order_step`（SkidOrder.lean）；RTL：`skidRtl_refine`（SkidRTL.lean）。
  （skid 的 in_ready 不依賴 out_ready）。
- [x] 任意組合函數段：`(Chan w) → comb → (Chan w)` 的包裝器 + 精化。  **完成**：`combStage`／`combStage_refine`（Handshake.lean）；RTL：`combStageRtl_refine`（CombStageRTL.lean）。
- [x] 串流式 N 級延遲定理（承接：v0.4「串流式 N 級延遲定理」）：  **完成**：`pipeN_delay`（末級 == 第 L-N 筆輸入）、`pipeN_stream`（PipeFill.lean）。
  輸出序列 == 輸入序列延遲 N（以 List 精化形式陳述）。

### 3.3 lowering 補完（承接：v0.4「FIFO / 管線的 RTL lowering」）

- [~] `fifoOfDepth` → RTL lowering + 精化定理（重用 regStage lowering 模式）。  **部分完成**：深度 4（`fifo4Rtl` / `fifo4Rtl_refine`，Fifo4RTL.lean）。**跳過（通用 n）**：通用深度需對槽數歸納（計數索引 mux 與 n 的遞迴），成本高；深度 4 已覆蓋 Q8 的驗收。
- [x] 管線 → RTL lowering + 精化定理。  **完成**：`pipeNRTL` / `pipeNRTL_step` / `pipeNRTL_fold`（PipeRTL.lean）。

### 3.4 FSM 與握手整合（承接：v0.6「Moore/Mealy 輸出與握手介面整合；死結 / 不可達靜態檢查」）

- [x] Moore / Mealy 輸出語義明確化 + 對應 RTL 模式。  **完成**：`fsmToRtlOut` / `fsmToRtlOut_refine`（Fsm.lean，v1.3.3）。
- [x] FSM × valid/ready：FSM 控制的握手資料路徑包裝器 + 精化定理。  **完成**：`fsmBufRtl` / `fsmBufRtl_refine` / `fsmBuf_matches_regStage`（FsmHandshake.lean）。
- [x] 靜態檢查：不可達狀態偵測（自 reset 狀態可達圖）；  **完成**：`unreachableStates`、`fsmReach_invariant`（Fsm.lean）；死結（出口）：`fsmHasExit`、`fsmBuf_hasExit`（FsmHandshake.lean）。
  死結偵測（無出邊且非接受態的狀態）。

### 3.5 參數化填充定理（承接：v0.8「參數化 N 級填充定理（輸入串流形式）」）

- [x] `pipeN_fill`：全空 N 級管線餵入 length 個 valid 資料後全滿  **完成**：`pipeN_fill`（PipeFill.lean）。
  （輸入串流形式，v0.8 的 data-independence 泛化）。

### 驗收標準

- `FIFO.ofDepth 4` + skid buffer + 組合段組成的小資料路徑：
  全部握手定理 + lowering 精化定理 + Veryl 輸出通過 veryl check。
- FSM 控制的握手模組含死結 / 不可達檢查通過的證據。

---

## 4. v1.4 — 工具鏈與生態

### 4.0 分期（實作順序）

- [x] **v1.4.1 排程 DFG → 流水化 RTL 降階**（承接 §2.5.4 的延後項目）：
  `dfgToRtl`：每個 DFG 節點降為一個暫存器，next = `op(lhs, rhs)`；
  精化定理 `dfgRTL_refine`：在 ASAP 排程的 cycle 下，第 t 週期節點暫存器值 == 順序語義的值（t ≥ cycle(n)）。
  以 `validSchedule` 作為依賴時序的來源（節點 cycle 嚴格大於依賴的 cycle）。
  前提：運算為算術 / 位元運算（不含 eq / ult，寬度一致）、輸入名不與節點目標衝突。
- [x] **v1.4.2 CLI：通用模組向量**：`leaneda vectors <module>` 對任意已註冊模組以 IR 語義產生期望輸出
  （目前僅 counter8）。
- [x] **v1.4.3 SVA 產生（最小集）**：由 `RtlModule` 的 ready/valid 介面產生 valid 穩定性斷言文字；
  不入 TCB，附於輸出並註明為檢查用途。
  附帶發現並修正：`regStageStep` / `regStageRTL` 的空暫存器（`v = false`）永遠不接受輸入（先前條件 `s.v && outReady`），
  見 CHANGELOG v1.4.3。修正後以 `regStage_accept_empty` 回歸。
- 延後／跳過（見 §2.7 P2）：LEC 抽查已完成（v1.4.9）；綜合報告 JSON（跳過，無輸入來源）；API docgen 與效能回歸 CI 已完成（§2.7 P2-2）；組成路徑的精化定理 `pathRtl_refine`（移至 v2.0 項）。


**主題：把 1.1–1.3 的能力變成順手的工作流。**

### 4.1 專案與 CLI（承接：v0.9「專案描述檔與多模組專案支援；proof 子命令」）

- [ ] 專案描述檔（模組庫 + 頂層 + 目標設定），多模組專案支援。**跳過**：目前單一註冊表（Registry）已涵蓋需求；需要多專案時再排。
- [ ] `leaneda proof`：**跳過**：定理是編譯期的 Lean 宣告，證明由 `lake build` 完成，執行期子命令無額外價值。
- [x] `leaneda sim`：擴充向量產生至任意已註冊模組（不只 counter8）。→ 由 `leaneda vectors`（v1.4.2）實現。

### 4.2 驗證工具整合（承接：v0.9「LEC 抽查管線；SVA 產生」/ v0.8「綜合報告 JSON 介面」）

- [x] SVA 產生：由微架構 IR 自動產生握手斷言  **完成（最小集）**：valid 穩定性、資料 `$stable`、重置斷言（Sva.lean）；ready 無死鎖為環境假設（註解列出）。
  （valid 穩定性、ready 無死鎖假設）與 reset 斷言，附於輸出。
- [x] LEC 抽查管線：printer 輸出 vs 獨立參考網表的等價性抽查  **完成（v1.4.9，見 §2.7 P2-1）**。
  （自動化抽樣 + 報告，明示不構成 Lean 證明）。
- [ ] 綜合報告解析：讀取外部工具 JSON（面積 / 時序），回饋至  **跳過**（見 §2.7 P2-1：無既定輸入來源與 schema）。
  `ResourceReport` 呈現（唯讀、不入 TCB）。

### 4.3 文件與品質（承接：v0.9「API 參考自動產生」/ v1.0「效能回歸追蹤自動化」）

- [x] API 參考自動產生（docgen：從模組 docstring 產生）。  **完成**：`scripts/docgen.py` → `doc/hls/api-ref.md`（CI `--check`）。
- [x] 效能回歸自動化：CI 記錄證明編譯時間 + printer 輸出大小，  **完成（不計時，改記確定性指標）**：`scripts/perf_check.py`（定理數與輸出大小；CI 步驟）。
  超過閾值警告。
- [~] IR 構建 helper 補完（承接：v0.2「IR 構建 helper」）：**部分完成（v1.4.9，`Helpers.lean`）**：`var'`、暫存器鏈 `regChain`（`regChain_length` 證明長度）、埠組 `vrPorts`、延遲線 `delayLineRTL`。**跳過**：記憶體與握手的語法糖（現有 `RegDecl` 直接構造已足夠，無額外收益）。

### 驗收標準

- 單一指令：定義 → 檢查 → 證明 → Veryl → SVA → 模擬比對全流程。
- CI 產出 API 參考與效能回歸報告。

---

## 5. v2.0 — 破壞性重構緩衝版本（遠期）

**主題：1.x 期間累積的結構性改善，集中於一個 major 版本。**

候選項目（屆時依實際需求取捨，不承諾全數）：

- [ ] `SigId` 由 `String` 改為 `Nat` 索引（效能：狀態查表 O(1) 陣列），  **v2.0 範圍，明確延後**（不在 1.x 規劃內）。
  附遷移指南與受影響定理清單（I4 流程）。
- [ ] 多時鐘域與 CDC 的明確語義（跨域介面型別 + 同步器元件庫）。  **v2.0 範圍，明確延後**（不在 1.x 規劃內）。
- [ ] 非同步 reset 全支援（Veryl `reset_type` 對應，IR 增 `asyncReset` 欄位）。  **v2.0 範圍，明確延後**（不在 1.x 規劃內）。
- [ ] 浮點 / 定點數運算語義（`Float` / `Fixed` 節點，語義以 pure function 定義）。  **v2.0 範圍，明確延後**（不在 1.x 規劃內）。
- [ ] 新前端：macro / `do`-notation 風格 DSL（編譯期展開至 combinator）。  **v2.0 範圍，明確延後**（不在 1.x 規劃內）。
- [ ] 平行排程器（列表排程 / ILP）+ 排程品質引理（ASAP 比較基準）。  **v2.0 範圍，明確延後**（不在 1.x 規劃內）。

---

## 6. 風險與對策（延續 roadmap §11）

| 風險 | 影響版本 | 對策 |
|------|----------|------|
| BinOp 擴充牽動所有下游（eval / width / printer / 定理） | v1.1 | 一次 minor 版本集中處理；新運算先寫語義引理再接線 |
| 巢狀扁平化的環偵測與終止性 | v1.1 | 模組樹大小度量 + 環偵測靜態錯誤（fail-safe） |
| 記憶體併入 IR 是語義級變更 | v1.2 | 先在 Memory.lean 函數語義上驗證自洽，再進 CombExpr；衝突行為三選一靜態拒絕 |
| 參數化 FIFO 順序性質的證明複雜度 | v1.3 | 以 List 精化形式陳述（輸出序列 == 輸入序列），避免泛型佇列不變式 |
| LEC / SVA 整合的工具鏈耦合 | v1.4 | 一律列為「抽查、不入 TCB」；工具不可用時工作流不得中斷 |
| 2.0 破壞性變更的遷移成本 | v2.0 | 每項候選先出 RFC + 遷移指南，收集使用者回饋後排入 |

---

## 7. 對應關係：v1.0 延後項目 → 1.x 版本

| v1.0 延後項目 | 原標註 | 新位置 |
|---------------|--------|--------|
| 巢狀層級自動遞迴扁平化 | v0.2 | v1.1 §1.2 |
| BinOp 擴充（mul / shift / rot） | v0.5 / v0.8 | v1.1 §1.1 |
| FIR 案例 + 效能定理 | v0.5 / v0.8 / v0.9 | v1.1 §1.4 |
| hls_simp 帶參數版 | v0.7 | v1.1 §1.3 |
| 定界迴圈 IR + 迴圈狀態機 + 精化 | v0.5 / v0.6 | v1.2 §2.1 |
| 記憶體併入 IR / 雙埠 / 衝突編碼 | v0.6 | v1.2 §2.2 |
| 資源綁定 + 共用 pass | v0.5 | v1.2 §2.3 |
| 一般化 dep-cycle 引理 / 任意 DFG lowering | v0.5 | v1.2 §2.4 |
| FIFO.ofDepth n 握手定理 | v0.7 | v1.3 §3.1 |
| skid buffer / 任意組合段 / 串流延遲定理 | v0.4 | v1.3 §3.2 |
| FIFO / 管線 RTL lowering | v0.4 | v1.3 §3.3 |
| Moore/Mealy + 握手整合 / 死結檢查 | v0.6 | v1.3 §3.4 |
| 參數化 N 級填充定理（串流形式） | v0.8 | v1.3 §3.5 |
| 專案描述檔 / proof 子命令 | v0.9 | v1.4 §4.1 |
| SVA 產生 / LEC 抽查 | v0.9 | v1.4 §4.2 |
| 綜合報告 JSON 介面 | v0.8 | v1.4 §4.2 |
| API 參考自動產生 / IR helper 補完 | v0.9 / v0.2 | v1.4 §4.3 |
| 效能回歸追蹤自動化 | v0.7 / v1.0 | v1.4 §4.3 |
| SigId Nat 索引 / 多時鐘域 / 非同步 reset / 浮點 | （新增） | v2.0 §5 |
