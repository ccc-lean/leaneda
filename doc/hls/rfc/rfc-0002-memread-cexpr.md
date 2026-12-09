# RFC-0002：記憶體讀取併入 `CombExpr`

- 狀態：**已決定：方案 B（糖衣，以 `memReadE` 實作）**；方案 A 列為 v2.x 候選（見 §7）
- 對應路線圖：[roadmap2.x.md](../roadmap2.x.md) §2 v2.0.0 的 RFC-2（對應 roadmap1.x §2.2 的 v2.0 延後註記）
- 破壞性：是（`CombExpr` 新增建構子；若採方案 A，`State` 與 `RtlModule` 結構也改變）

## 1. 動機

目前記憶體不是 IR 的一部分：

- `LeanEDA/HLS/Memory.lean`：`MemContents aw dw := BitVec aw → BitVec dw`，`memWrite`、`memRead`、`memDPStep` 是**純函數**，不在 `State` 中。
- `LeanEDA/HLS/MemRegs.lean`：小深度記憶體以暫存器陣列降階（`memRegsRTL`），讀出為 mux 鏈，精化 `memRegsRTL_refine` 陳述 `rdata == memRead`、寫入 == `memWrite`。
- `emitMemSP` / `emitMemDP` 直接輸出 Veryl 字串，記憶體陣列不經 IR 語義。
- 因此 `memRead` **不能**出現在 `CombExpr` 中，任何使用記憶體的 RTL 目前都要先展開為暫存器陣列。

動機：(i) 讓 `CombExpr` 的讀取能指向真正的記憶體（而非展開的暫存器陣列）；(ii) 使 `memRegsRTL` 的降階成為定理而非定義；(iii) 為非暫存器記憶體（SRAM 巨集）保留語義位置。

## 2. 方案

### 方案 A：完整 IR 記憶體（State 擴充）

- 新增 `MemDecl`：名稱、位址寬 `aw`、資料寬 `dw`、深度、讀寫埠列表。
- `RtlModule` 增加 `mems : List MemDecl` 與 `memWrites : List MemWrite`（時脈同步的寫入語句，條件為運算式）。
- `CombExpr` 增加 `memRead (mem : MemId) (addr : CombExpr)`。
- `State` 擴充為 `(Regs × Mems)` 或 `Regs` 內含記憶體；`evalExpr` 讀取 `Mems`；`stepClock` 在暫存器更新後套用 `memWrites`（寫後讀 write-first 與 `memDPStep` 一致）。
- Printer 輸出 `logic<dw> mem[depth]` 與對應的 `always_ff`／`always_comb`。

優點：語義完整；`memRead` 是真正的 IR 原語；SRAM 與暫存器陣列可以用同一介面。
缺點：`State` 與 `stepClock` 結構改變，所有暫存器相關定理需要重證（雖然多數是機械性的）；`WF`、`Hierarchy`（記憶體的實例化與埠重新命名）、`Vectors`（記憶體模擬）全部要擴充；約為 v1.2 的記憶體工作量的 2–3 倍。

### 方案 B：糖衣（不改語義）

- 新增 `CombExpr.memRead` 僅作為語法糖：`memRead r addr`（`r` 為一組具名暫存器）在 `evalExpr` 前由展開函數 `expandMemRead` 轉為 mux 鏈，等同 `memRegsRTL` 的讀出。
- 精化：`evalExpr st (memRead r a) = memRead (contentsOf st r) (evalAddr st a)`（以 `contentsOf` 把暫存器組讀成函數）。
- 不引入 `MemDecl`，不改 `State` 與 `stepClock`。

優點：改動小（約 1 個建構子、1 個展開函數、1 個精化引理）；`memRegsRTL_refine` 可直接改寫為新運算式的陳述。
缺點：無法表示大深度或非暫存器記憶體；「記憶體」在 IR 中仍只是暫存器陣列的別名。

### 方案 C：延後至 v2.x

- v2.0.0 只做 RFC-1，不動記憶體；記憶體留待有 SRAM 需求時再做。

## 3. 建議

**建議 v2.0.0 採方案 B**，並把方案 A 明確記為 v2.x 候選（觸發條件：需要深度超過暫存器可接受範圍的記憶體，或需要 SRAM 巨集的語義）。理由：

- 路線圖 C3 的實際需求是「`memRead` 能出現在 `CombExpr`」，方案 B 已滿足；
- 方案 A 的 `State` 改動與 RFC-1 的 `State` 改動會重疊，若同版本進行，審查與回歸的風險會疊加；
- 目前所有記憶體範例（`mem_sp`、`mem_dp`、`mem_regs`）的深度都很小，沒有需要方案 A 能力的範例。

注意：方案 B 的 `memRead` **不是**真正的記憶體原語，文件與 API 必須明說，避免讀者以為 SRAM 語義已被證明。

## 4. 與 RFC-0001 的關係

- 方案 A 的 `State` 擴充與 RFC-0001 的方案 A（陣列狀態）會互相影響；若兩者都選 A，應合併為一次 `State` 重構，不得分兩次破壞相容性。
- 方案 B 與 RFC-0001 的任何方案相容。

## 5. 驗證計畫

- 方案 B：`memRegsRTL_refine` 改寫後仍通過；新增 `memRead` 運算式的範例（讀取兩個暫存器陣列的組合）；`veryl check`；cosim 的 `mem_regs` 向量不變。
- 方案 A（若採用）：新增 `mem_sp_ir`（以 IR 記憶體描述的同一介面），與既有 `mem_sp` 的 cosim 向量逐拍相同；SVA 增加讀寫衝突斷言；LEC 比對 `mem_sp` 與 `mem_sp_ir` 的輸出（yosys 可用時）。

## 6. 待決定

1. 採用 A、B、C 哪一個？（建議：B）
2. 若採 B：是否接受「`memRead` 為暫存器陣列糖衣」的命名（在 API 中以 `regArrayRead` 之類名稱呈現，避免 `memRead` 的誤解）？
3. 若採 A：是否與 RFC-0001 的方案 A 同版本進行？（建議：否，分開排程）

## 7. 決定與實作（v2.0.0）

採方案 B，實作於 `LeanEDA/HLS/ArrayRead.lean`：

- `arrRdChain aw dw ad k`：以任意位址運算式 `ad` 的 mux 鏈（與既有 `memRdChain` 同構，位址不再固定為 `addr`）。
- `memReadE aw dw ad`：2^aw 字的完整讀出；**不是** `CombExpr` 的新建構子，`IR` 語義未改動，因此沒有破壞性變更。
- 定理：`memRdChain_eq_arr`（既有讀出鏈是特例）、`arrRdChain_eval`、`memReadE_eval`（位址運算式的值為 a 時讀出字 a）。
- 範例 `arr_read`（Registry）：4 字暫存器檔，讀出位址為 `raddr xor 1`，覆蓋「位址非直接訊號」的情況；cosim 通過。

名稱：沿用 `memReadE`（E 表示運算式），文件明示它是糖衣、不是記憶體原語，避免讀者誤以為 SRAM 語義已被證明。
方案 A（IR 記憶體的狀態與寫入語句）仍是 v2.x 候選，觸發條件同 §3。
