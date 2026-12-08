# LeanEDA HLS — 路線圖 1.x（v1.1 → v2.0）

版本：1.0
狀態：規劃中
前置：[roadmap.md](roadmap.md)（v0.1 → v1.0.0 已完成並發佈）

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

## 2. v1.2 — 迴圈與記憶體

**主題：控制密集與狀態密集設計的完整支援。**

### 2.1 定界迴圈 IR（承接：v0.5「定界迴圈表示」/ v0.6「迴圈狀態機生成」）

- [ ] `LoopDecl`：trip count（常數或輸入訊號 + 上界）、body 資料流、
  展開（unroll）參數。
- [ ] 迴圈狀態機 lowering：trip counter 暫存器 + 完成訊號 + body 控制序
  （重用 v0.6 FSM lowering 基礎）。
- [ ] 精化定理：迴圈 lowering 的行為 == 迴圈語義（展開式規格，
  對任意 trip count ≤ 上界成立，歸納證明）。

### 2.2 記憶體併入 IR（承接：v0.6「記憶體讀寫併入 CombExpr；雙埠；衝突編碼」）

- [ ] `CombExpr` 新增 `memRead` 節點（或獨立敘述層）——
  記憶體埠列為 `RtlModule` 的一等成員（`MemDecl`）。
- [ ] 雙埠記憶體（兩讀一寫 / 讀寫埠）+ 同 cycle 衝突的明確編碼
  （write-first / read-first / undefined 三種擇一，靜態拒絕未宣告衝突）。
- [ ] printer 對應 Veryl 陣列語法；`emitMemSP` 泛化為通用記憶體後端。
- [ ] 讀寫語義定理延伸：衝突行為的等價性測試。

### 2.3 資源綁定（承接：v0.5「資源綁定（binding）」）

- [ ] 排程結果擴充 binding：節點 → 功能單元（硬體運算子實例）指派。
- [ ] 綁定正確性引理：同一功能單元不得在同 cycle 綁定兩節點
  （靜態檢查 + 引理）。
- [ ] 多術語共用（resource sharing）pass + 精化定理
  （共用前後行為等價）。

### 2.4 一般化排程正確性（承接：v0.5「一般化 dep-cycle 引理、任意 DFG 自動 lowering」）

- [ ] 拓撲序唯一性（target 不重複）靜態檢查 + 一般化引理：
  任意 DFG 下 `asap` 結果滿足 dep-cycle < node-cycle。
- [ ] 任意 DFG 的自動 lowering（排程驅動的管線暫存器插入，
  取代 v0.5 的手寫 adderTreeSched）。

### 驗收標準

- Stream FIR：記憶體存放 tap/樣本 + 迴圈累加 + FSM 控制，
  全行為精化定理 + Veryl 輸出通過 veryl check。
- 任意 DFG（≥ 5 節點、含共享）自動排程 + lowering + 精化定理。

---

## 3. v1.3 — 微架構補全

**主題：把握手元件庫推到可組出完整系統的程度。**

### 3.1 參數化 FIFO（承接：v0.7「FIFO.ofDepth n 握手定理」）

- [ ] `fifoOfDepth (n : Nat)`：參數化深度 FIFO（List 或函數式佇列建模）。
- [ ] 握手定理：滿時不收（`fifo2_no_accept` 的參數化推廣）、
  空時不出、順序保持（FIFO 序 == 輸入序）。
- [ ] 穩定 / 背壓定理的參數化版本。

### 3.2 元件庫擴充（承接：v0.4「skid buffer、任意組合函數段」）

- [ ] Skid buffer（2 深、無組合路徑穿越）+ 不產生組合環的定理
  （skid 的 in_ready 不依賴 out_ready）。
- [ ] 任意組合函數段：`(Chan w) → comb → (Chan w)` 的包裝器 + 精化。
- [ ] 串流式 N 級延遲定理（承接：v0.4「串流式 N 級延遲定理」）：
  輸出序列 == 輸入序列延遲 N（以 List 精化形式陳述）。

### 3.3 lowering 補完（承接：v0.4「FIFO / 管線的 RTL lowering」）

- [ ] `fifoOfDepth` → RTL lowering + 精化定理（重用 regStage lowering 模式）。
- [ ] 管線 → RTL lowering + 精化定理。

### 3.4 FSM 與握手整合（承接：v0.6「Moore/Mealy 輸出與握手介面整合；死結 / 不可達靜態檢查」）

- [ ] Moore / Mealy 輸出語義明確化 + 對應 RTL 模式。
- [ ] FSM × valid/ready：FSM 控制的握手資料路徑包裝器 + 精化定理。
- [ ] 靜態檢查：不可達狀態偵測（自 reset 狀態可達圖）；
  死結偵測（無出邊且非接受態的狀態）。

### 3.5 參數化填充定理（承接：v0.8「參數化 N 級填充定理（輸入串流形式）」）

- [ ] `pipeN_fill`：全空 N 級管線餵入 length 個 valid 資料後全滿
  （輸入串流形式，v0.8 的 data-independence 泛化）。

### 驗收標準

- `FIFO.ofDepth 4` + skid buffer + 組合段組成的小資料路徑：
  全部握手定理 + lowering 精化定理 + Veryl 輸出通過 veryl check。
- FSM 控制的握手模組含死結 / 不可達檢查通過的證據。

---

## 4. v1.4 — 工具鏈與生態

**主題：把 1.1–1.3 的能力變成順手的工作流。**

### 4.1 專案與 CLI（承接：v0.9「專案描述檔與多模組專案支援；proof 子命令」）

- [ ] 專案描述檔（模組庫 + 頂層 + 目標設定），多模組專案支援。
- [ ] `leaneda proof`：跑指定模組的定理套件（test-driven 證明入口）。
- [ ] `leaneda sim`：擴充向量產生至任意已註冊模組（不只 counter8）。

### 4.2 驗證工具整合（承接：v0.9「LEC 抽查管線；SVA 產生」/ v0.8「綜合報告 JSON 介面」）

- [ ] SVA 產生：由微架構 IR 自動產生握手斷言
  （valid 穩定性、ready 無死鎖假設）與 reset 斷言，附於輸出。
- [ ] LEC 抽查管線：printer 輸出 vs IR 語義的獨立等價性抽查
  （自動化抽樣 + 報告，明示不構成 Lean 證明）。
- [ ] 綜合報告解析：讀取外部工具 JSON（面積 / 時序），回饋至
  `ResourceReport` 呈現（唯讀、不入 TCB）。

### 4.3 文件與品質（承接：v0.9「API 參考自動產生」/ v1.0「效能回歸追蹤自動化」）

- [ ] API 參考自動產生（docgen：從模組 docstring 產生）。
- [ ] 效能回歸自動化：CI 記錄證明編譯時間 + printer 輸出大小，
  超過閾值警告。
- [ ] IR 構建 helper 補完（承接：v0.2「IR 構建 helper」）：
  暫存器鏈、記憶體、握手表白語法糖。

### 驗收標準

- 單一指令：定義 → 檢查 → 證明 → Veryl → SVA → 模擬比對全流程。
- CI 產出 API 參考與效能回歸報告。

---

## 5. v2.0 — 破壞性重構緩衝版本（遠期）

**主題：1.x 期間累積的結構性改善，集中於一個 major 版本。**

候選項目（屆時依實際需求取捨，不承諾全數）：

- [ ] `SigId` 由 `String` 改為 `Nat` 索引（效能：狀態查表 O(1) 陣列），
  附遷移指南與受影響定理清單（I4 流程）。
- [ ] 多時鐘域與 CDC 的明確語義（跨域介面型別 + 同步器元件庫）。
- [ ] 非同步 reset 全支援（Veryl `reset_type` 對應，IR 增 `asyncReset` 欄位）。
- [ ] 浮點 / 定點數運算語義（`Float` / `Fixed` 節點，語義以 pure function 定義）。
- [ ] 新前端：macro / `do`-notation 風格 DSL（編譯期展開至 combinator）。
- [ ] 平行排程器（列表排程 / ILP）+ 排程品質引理（ASAP 比較基準）。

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
