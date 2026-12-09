# LeanEDA HLS — 路線圖 3.x（v3.0 → v3.x）

版本：0.1（草案，待使用者確認）
狀態：進行中（見 [CHANGELOG.md](CHANGELOG.md)）。
前置：[roadmap2.x.md](roadmap2.x.md)（v2.0–v2.7 已完成）與其延後清單。

---

## 0. 主題與原則

**主題：張量程式 → 有證明的硬體。** 以一個小型神經網路推論（矩陣乘、加偏置、ReLU）作為驅動應用，
建立「張量圖 → 純量資料流 → RTL」的編譯路徑，並給出**可組合的端到端精化定理**：
產生的 RTL 的輸出 = 張量圖參考語義的輸出。

這取代 2.x 的「逐個設計證明」：2.x 已有對**任意** `Dataflow` 成立的 `dfgRTL_refine`
（`SchedRTL.lean`），3.x 只需再證明「降階（lowering）保持語義」，兩者組合即得整條路徑的定理。

原則（沿用 2.x §0，另加第 1 條）：

1. **自給自足，不依賴其他專案。** 張量 IR 在本專案內重新撰寫（`LeanEDA/HLS/TensorIR.lean`）；
   不 `require` 任何外部 Lean 套件、不引用其他倉庫的路徑或文件。設計上可參考一般的 SSA 張量圖做法，
   但程式碼為本專案所有，元素型別改為 `BitVec`（硬體與證明都需要），不使用 `Float`。
2. 每版一個 commit，通過 2.x 的驗證閘門（`lake build`、`check_examples`、`cosim`、`sva`、
   `lec`（有 yosys 時）、`docgen --check`、`perf_check`）。
3. 無 `sorry`、無新增 `axiom`；不做的項目明確寫理由。
4. 破壞性變更集中於 v3.0.0；之後只做加法。

## 1. 現有可直接利用的基礎

| 已有 | 位置 | 3.x 用途 |
|---|---|---|
| `Dataflow`／`DfgNode`、`dfgToRtl`、`dfgRTL_refine`（任意 DFG 的 RTL 精化） | `Schedule.lean`、`SchedRTL.lean` | 降階的目標；端到端定理的後半段 |
| `asap`、`listSched` 與其正確性 | `Schedule.lean`、`ListSched.lean` | 資源受限排程 |
| 共用運算單元精化 | `SharedUnit.lean` | 時間多工的 MAC |
| 計數迴圈精化 `loopBodyRTL_refine` | `Loop.lean` | 逐步累加的矩陣乘 |
| 陣列讀取 `memReadE`、`arrRdChain` | `ArrayRead.lean` | 權重 ROM |
| 無號定點加乘 | `FixedPoint.lean` | 量化運算 |

## 2. 版本規劃

### v3.0.0 — 本地張量 IR — **已完成**（`LeanEDA/HLS/TensorIR.lean`；`sumAxis` 縮為全體 `sum`）

- [ ] `Tensor w`：形狀 `List Nat` + row-major 的 `BitVec w` 資料；索引、`map2`、`matmul`、`sum`。
- [ ] `TGraph`：SSA 節點陣列（節點只引用較早節點，天然無環）：
  `input name shape`、`const data shape`、`bin op a b`（`add`/`sub`/`mul`）、`matmul a b`、`relu a`（v3.2 才降階）、`sumAxis a k`。
- [ ] 形狀推導 `inferShapes` 與 `TGraph.validate`；參考求值 `TGraph.eval`（語義的唯一來源）。
- [ ] 範例：`relu(x·W + b)` 的 2×2、4×4 版本；`#eval` 測試與 `decide` 等式。
- 驗收：`eval` 對範例的結果以 `decide`／`rfl` 驗證；形狀錯誤的圖被 `validate` 拒絕（負面測試）。

### v3.1.0 — 純量化降階與端到端定理（只含 `add`/`sub`/`mul`/`matmul`）— **已完成**（結構前提以 `decide` 逐例檢查；見 CHANGELOG）

- [ ] `lower : TGraph → Dataflow`：固定形狀下完全展開，每個張量元素對應一組 `SigId`
  （命名規則 `t{node}_{flatIdx}`），`matmul` 展開為乘加鏈。
- [ ] `lower_correct`：`dfgRun` 在降階結果上的值 = `TGraph.eval` 對應元素。
- [ ] `tensorRTL_refine`：組合 `lower_correct` 與 `dfgRTL_refine`，得到「RTL 經 `latency` 拍後的輸出 = `eval`」。
- [ ] 加入 Registry：`tmm2`（2×2 矩陣乘）、`tlin4`（4×4 線性層，無 ReLU）；cosim、LEC。
- 風險：展開後節點數為 O(m·n·k)；4×4×4 = 64 個乘法尚可，更大形狀留給 v3.3。

### v3.2.0 — 有號運算與 ReLU — **已完成，範圍調整**（ReLU 以遮罩恆等式降階、新增常數綁定；`BinOp` 不變；有號定點延後，見 CHANGELOG）

- [ ] `BinOp` 增加 `slt`（有號比較）與 `ashr`（算術右移）；`Printer`、`IRVerilog`、`evalExpr` 同步。
  （新增建構子屬加法；既有對 `BinOp` 的 `match` 需補分支，於 CHANGELOG 標示。）
- [ ] `DfgNode` 支援選擇運算（`mux`），使 `relu x = mux (slt x 0) 0 x` 可降階；`lower_correct` 擴充。
- [ ] 有號定點（2.x v2.6 延後項）：`sfixMulE`、飽和截斷 `satTruncE`，與其 `Int` 語義定理。
- 驗收：`relu(x·W + b)` 的端到端定理；負值輸入的 cosim 向量。

### v3.3.0 — 時間多工的矩陣乘（真正的 HLS）— **已完成**（一般 m、k、n 的精化；權重以多工器鏈常數取代 ROM；見 CHANGELOG）

完全展開不可擴展，改為「一個 MAC 單元 + 計數迴圈 + 權重 ROM」：

- [ ] `matmulSeqRtl m n k w`：單一乘加器、`i/j/l` 三層計數器、權重以 `memReadE` 讀取，
  輸出以 valid 訊號逐一送出（或寫入輸出暫存器陣列）。
- [ ] `matmulSeq_refine`：在 `m·n·k` 拍（加上固定延遲）後，輸出等於 `eval (matmul A B)`；
  重用 `loopBodyRTL_refine` 與 `shared_step_refine` 的證明模式。
- [ ] 以 `listSched` 在「k 個 MAC」的資源限制下排程，比較延遲與面積（記錄於 CHANGELOG）。
- 跳過候選：若三層迴圈的不變量證明過重，先做 `m = 1`（向量 × 矩陣）版本。

### v3.4.0 — 量化 MLP 推論示範 — **已完成**（合成資料；三方比對 90/90；見 CHANGELOG）

- [ ] 一個小型兩層 MLP（例如 16→8→4），權重為量化後的定點常數，存放於 `LeanEDA/Tensor/Examples/`。
- [ ] 權重來源：本專案自帶的小型訓練腳本（`scripts/train_mlp.py`，僅用 numpy）或固定隨機權重；
  資料集為本專案自行產生的合成資料（不下載外部資料集）。
- [ ] 端到端：Lean `eval` → RTL cosim（iverilog）三方結果一致；記錄量化前後準確率。
- 決定點：是否改用真實資料集（例如 MNIST 縮小版）需使用者確認（涉及下載）。

### v3.5.0 — 驗證擴展性 — **已完成**（以 yosys equiv 歸納取代 SVA 不變量；37/39 無界證明；見 CHANGELOG）

承接 2.x 的已知瓶頸（`fifo_n6`、`path4_skid`、`path4g_skid` 的 LEC 只過 12 拍有界檢查，歸納證明未收斂）：

- [ ] 由 Lean 精化證明中的不變量自動產生 SVA `assume`／`assert`，讓 yosys `sat -tempinduct` 收斂。
- [ ] 重新評估 RFC-0001（`SigId` 改 `Nat`）：v3.1 的展開設計訊號數大增，若 cosim 向量產生時間超過閾值則重開 RFC。
- [ ] Printer 的任意位寬轉型（目前只支援 u8/16/32/64）：改以位元串接或中間 `logic<N>` 變數輸出。

## 3. 延後與跳過的預設立場

| 項目 | 預設立場 | 重新評估條件 |
|---|---|---|
| 浮點張量 | 跳過（證明與硬體成本過高） | 有明確浮點需求時 |
| sigmoid／tanh／exp | 延後；需查表或分段線性近似與誤差規格 | v3.4 示範需要時 |
| 卷積（im2col） | 延後；可由 matmul 降階組合 | v3.3 完成後 |
| 輸出 CIRCT／Calyx 格式 | 延後 | 需要外部工具鏈的後端最佳化時 |
| 自動微分／訓練硬體 | 跳過 | — |

## 4. 風險與對策

| 風險 | 版本 | 對策 |
|---|---|---|
| 展開後 DFG 過大，`decide`／`simp` 變慢 | v3.1 | 定理對一般形狀陳述（歸納於索引），範例只用小形狀 |
| `BinOp` 新增建構子影響既有證明 | v3.2 | 集中一版處理；既有定理多為 `cases` 列舉，逐一補分支 |
| 三層迴圈不變量證明量大 | v3.3 | 先 `m = 1`；重用 `Loop.lean` 的 `iterate` 引理 |
| 位元寬度溢位使量化結果與數學結果不同 | v3.2–v3.4 | 語義以 `BitVec` 模運算為準；另證「無溢位條件下」等於 `Int` 結果 |

## 5. 建議的下一步

1. 使用者確認本草案（特別是 §0 第 1 條的自給自足原則與 v3.4 的資料來源）。
2. 開始 v3.0.0：在 `LeanEDA/Tensor/` 建立 `Tensor`、`TGraph`、`eval` 與範例。
