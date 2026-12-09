# LeanEDA HLS — 路線圖 2.x（v2.0 → v2.x）

版本：1.0（規劃稿）
狀態：v2.x 各版已依序完成（v2.0.0 → v2.7.0，每版一個 commit；見 [CHANGELOG.md](CHANGELOG.md)）。
多數版本採**範圍縮減**（見各版「範圍縮減」段）：通用的共用 pass、ILP、IR 內建時鐘域、多域交錯語義、有號／飽和定點、浮點、巨集前端等延後為 v2.x.x 候選。
驗證閘門（全部通過）：`lake build`、`check_examples`、cosim 35/35、SVA 9/9、docgen、perf；LEC 為部分執行（見 CHANGELOG 各版）。
前置：roadmap1.x §5（v2.0 候選）與 §2.8 / §2.7 的延後項目。

---

## 0. 原則

1. **破壞性變更集中在 v2.0.0**：所有會改變公開 API 或 IR 結構的項目先歸入 v2.0.0 一次釋出，之後的 2.x 只做加法（新定理、新模組、新欄位有預設值）。
2. **每個破壞性項目先出 RFC 與遷移指南**（`doc/hls/migration-2.0.md`），列出受影響的定理名稱與範例；遷移指南未定稿前不合併實作。
3. **每版仍以一個 commit 為單位**，並通過 1.x 既定的驗證閘門：`lake build`、`scripts/check_examples.sh`、`scripts/cosim.sh`、`scripts/sva.sh`、`scripts/lec.sh`（有 yosys 時）、`scripts/docgen.py --check`、`scripts/perf_check.py`。
4. **不做的項目明確跳過並寫理由**，不得靜默略過（沿用 1.x 的規則）。
5. 驗證工具（iverilog、verilator、yosys、veryl）仍是「抽查、不入 TCB」；TCB 內只有 Lean 定理與 IR 語義。

## 1. 承接自 1.x 的延後項目（已確認要做的）

| 代號 | 項目 | 來源 | 版本 |
|---|---|---|---|
| C1 | `pathRtl_refine`：組成路徑（FIFO4 + skid）的 RTL 精化定理 | §2.8 Q8 | v2.2 |
| C2 | 通用深度 FIFO `fifoNRTL n w` 與精化 `fifoNRTL_refine` | §3.3 / §2.8 Q6 | v2.2 |
| C3 | `memRead` 併入 `CombExpr` 運算式語言 | §2.2 | v2.0.0 |
| C4 | 綜合報告 JSON 解析（外部工具輸出 → 面積／時序回饋） | §4.2 | 待定（需先定 schema） |
| C5 | 資源綁定的共用 pass 與精化（多運算共用功能單元） | §2.3 | v2.3 |

RFC 草案位於 [doc/hls/rfc/](rfc/)：[RFC-0001](rfc/rfc-0001-sigid-nat.md)（SigId）、[RFC-0002](rfc/rfc-0002-memread-cexpr.md)（memRead）。

## 2. 版本規劃

### v2.0.0 — 破壞性變更包（SigId 與記憶體原語）— **已完成，範圍縮減**

決定（見 CHANGELOG [v2.0.0]）：RFC-1 採方案 C（維持 `String`，量測見 RFC-0001 §7）；RFC-2 採方案 B（`memReadE` 糖衣，無破壞性變更）。以下為原始規劃，保留作為紀錄。


**目標**：修正兩個會被所有後續工作依賴的基礎：狀態查表效能與記憶體讀取的語法位置。

- [ ] **RFC-1 `SigId` 由 `String` 改為 `Nat` 索引**：`State` 改為陣列語義（`Array`／`Fin` 索引）；名稱表 `SigTable` 負責 `String ↔ Nat` 映射，供 printer 與向量輸出使用。
  - 驗收：所有既有定理以 `SigTable` 的雙射引理轉寫，不得以 `sorry` 或 `axiom` 代替；`Printer` 輸出與 1.x 逐字相同（golden 比對）。
  - 效能：`perf-baseline.json` 的編譯時間不得增加超過 20%（`perf_check.py` 既有閾值）。
- [ ] **RFC-2 `memRead` 併入 `CombExpr`**：新增 `CombExpr.memRead (mem : MemId) (addr : CombExpr)`；`evalExpr` 增加記憶體狀態參數，`State` 擴充為 `(Regs × Mems)`。
  - 驗收：`memRegsRTL_refine` 改寫為 `memRead` 以運算式形式陳述；`memRead` 既有引理保留為推論。
  - 寫入仍為 `MemWrite` 語句（不併入運算式），寫後讀衝突仍以 write-first 規則定義。
- [ ] 遷移指南 `doc/hls/migration-2.0.md`：列出每個改名的定理與範例；`CHANGELOG` 標示 BREAKING。
- 跳過候選（若 RFC 審查不通過）：`SigId` 改動 → 保留 `String` 並以 `HashMap` 快取（效能收益降為次要）。

### v2.1.0 — 非同步 reset — **已完成**（見 CHANGELOG [v2.1.0]；輸出分兩個 Veryl 專案，原規劃的 printer 單一專案設計已修正）

**目標**：Veryl `reset_type` 的非同步模式有對應語義，不再靜默產出與 IR 不符的 RTL（承接 1.x §2.5.2 的誠實化規則）。

- [ ] IR 增加 `RegDecl.asyncReset : Bool`（預設 `false`，既有模組行為不變）。
- [ ] `stepClock` 對非同步 reset 的語義：reset 為高時暫存器立即寫入 reset 值（以 reset 為條件的前置 `stepReset` 定理）。
- [ ] Printer 依 `asyncReset` 輸出 `always_ff (clk, reset_async_high)`；`WF` 檢查同一模組不得混用兩種 reset（或以 `unsupportedReset` 擴充）。
- [ ] 驗收：SVA 增加非同步 reset 斷言（reset 不需時脈即生效）；cosim 以非同步 reset 的 testbench 覆蓋。
- 跳過候選：若 Veryl 目標版本不支援 `reset_async_high` 語法，僅在語義層保留，printer 拒絕輸出並回報（與 1.x 的 `unsupportedReset` 同策略）。

### v2.2.0 — 組成與通用深度的精化 — **已完成**：C2（`GenFifoRTL.lean`）與 C1（`PathRefine.lean`，對象為 `pathRtlG`；見 CHANGELOG）

**目標**：補完 1.x 留下的兩個精化缺口（C1、C2）。

**C1 `pathRtl_refine` 的設計決定（先於實作寫入 RFC）**：
- 問題：FIFO 空時 `fd0` 無定義；`pathRtl` 的 `md`／`sd` 在 valid 為假時取自 `fd0`，與抽象 `skidStep` 取自 `headD din` 的數值不同。
- 方案 A（採用）：精化關係改為**可觀察關係**——`mv` 相等，且 `mv → md` 相等；`sv` 相等，且 `sv → sd` 相等；佇列內容相等。證明時須重證 `skidRtl_refine` 在 `din` 不一致時的可觀察部分相等（新引理 `skidStep_observable_din_irrel`）。
- 方案 B（否決）：強制 FIFO 空時 `fd0 = din`——需要改變 FIFO 的資料路徑，增加面積，且無功能收益。
- 步驟：(1) `skidStep_observable_din_irrel`；(2) 以 `fifo4Rtl_refine` 與 `skidRtl_refine` 在更名後狀態上的實例化組成；(3) `nextRegVal_rename`、`avoidsComb`（已完成於 v1.4.9）保證更名不改變次態；(4) 組合階段的 `in_ready` 與 `rdy_f` 一致引理。
- 驗收：`pathRtl_refine` 無 `sorry`；cosim 與 SVA 維持通過；`comp_order` 的抽象定理與 RTL 的對應以 `pathRtl_refine` 串接。

**C2 通用深度 FIFO `fifoNRTL n w`**：
- 設計：槽位表示與 `fifo4Rtl` 相同（`fv_i`、`fd_i`），每槽的次態只依賴 `i-1`、`i`、`i+1` 三槽與 `in_valid`、`out_ready`；以 `n` 參數化的 `List.range n` 生成暫存器與運算式。
- 精化：對 `FRel n` 定義與 `fifoNStep n` 的單步一致，歸納不使用計數索引的 mux 鏈（以 `bvE`／`pushE` 的局部性引理）。
- 驗收：`fifoNRTL_refine` 對任意 `n ≥ 1`（不只 4）；Registry 增加 `fifo_n3`、`fifo_n6`；cosim 覆蓋滿與空。
- 若 `n` 的歸納成本超出預估，改以「`n ∈ {2,4,8}` 各自精化」的有限集合版本交付，並在 CHANGELOG 明示。

### v2.3.0 — 資源綁定的共用 pass（C5） — **已完成（範圍縮減）**：兩運算一加法器的具體實例與單拍精化（`SharedUnit.lean`）；通用 `shareUnits` 延後為 v2.3.x

**目標**：多運算共用一個功能單元，產生控制計數器與選擇 mux，並證明綁定後的行為與未共用的排程相同。

- [ ] 共用 pass `shareUnits : Schedule → Binding → RtlModule`：同一功能單元的運算以時間多工排程，控制計數器由 `validSchedule` 的週期表產生。
- [ ] 精化 `shareUnits_refine`：共用版本在每個完成週期的輸出與未共用版本相同（以 `bindingOk_sound` 作為前提）。
- [ ] 驗收：`dfgToRtl` 的 `addTree4` 範例增加共用變體 `add_tree4_shared`；cosim 與 LEC（與未共用版本互相等價）。
- 風險：時序對齊的歸納最容易出錯；先以單一功能單元（加法器）為範圍，乘法與多單元留 v2.3.x。

### v2.4.0 — 平行排程器與排程品質引理 — **已完成**（`ListSched.lean`：依賴與資源正確性、ASAP 下界、無約束等價；ILP 跳過；見 CHANGELOG）

- [ ] 列表排程（list scheduling，優先權 = 關鍵路徑長度）`listSched : Dataflow → Resources → Schedule`，`listSched_valid` 證明結果滿足 `validSchedule`。
- [ ] 品質引理：`listSched` 的週期數不超過 `asap` 的週期數加上資源衝突上界（ASAP 比較基準）。
- [ ] ILP 版本列為跳過候選：除非 1.x 的驗收案例需要最佳解，否則不引入外部求解器（TCB 與依賴成本）。
- 驗收：`Examples/Scheduled.lean` 的既有排程以列表排程重新產生，週期數不差於手寫版本。

### v2.5.0 — 多時鐘域與 CDC（範圍縮減）— **已完成**：靜態 CDC 規則與兩級同步器延遲定理（`CDC.lean`）；IR 時鐘域型別與多域交錯語義延後（見 CHANGELOG）

**目標**：跨時鐘域的介面有明確型別，未同步的跨域連線在 WF 階段被拒絕。

- [ ] IR 增加時鐘域標記 `ClockDomain`；`PortDecl` 與 `RegDecl` 帶域標籤。
- [ ] `WF` 規則：跨域的組合直連為錯誤；跨域只能經由同步器元件（2-FF 同步器、握手 CDC、async FIFO 的骨架）。
- [ ] `stepClock` 改為對單一域的步進，多域系統以交錯語義（interleaving）定義；定理：各域的不變式在任意交錯下保持。
- 驗收：Veryl 輸出的多時鐘模組通過 `veryl check`；iverilog 的多時鐘 testbench 通過。
- 跳過候選：完整的 async FIFO 形式證明列為 v2.5.x；v2.5.0 只保證 WF 與同步器的 2-FF 語義。

### v2.6.0 — 浮點與定點數運算語義（範圍縮減）— **已完成**：無號定點加法與乘法（`FixedPoint.lean`）；有號、飽和、浮點延後（見 CHANGELOG）

- [ ] `CombExpr` 增加定點節點 `Fixed (iw fw)`，語義以 `BitVec` 上的定義（pure function）給出，溢位行為明確（飽和或捲繞二選一，預設捲繞）。
- [ ] 浮點：只定義到 IEEE-754 的**規格**層（`Float` 的 pure function 與舍入模式列舉），不做 RTL 降階；降階列為跳過候選（工具鏈與驗證成本過高）。
- 驗收：定點加乘的 RTL 降階與 `Fixed` 語義的精化（與 `bin .mul` 的既有引理互通）。

### v2.7.0 — 新前端 DSL（範圍縮減）— **已完成**：Lean 運算子記號（`DSLOps.lean`，定義相等證明）；巨集／do-notation 前端延後（見 CHANGELOG）

- [ ] macro／`do`-notation 風格的 DSL：編譯期展開為 combinator（`CombExpr` 與 `RtlModule` 建構子），不引入執行期解譯。
- [ ] 展開正確性：DSL 展開結果與直接以 IR 構造的結果相等（以 `decide` 或 `rfl` 對範例）。
- 理由排在最後：DSL 依賴穩定的 IR；v2.0–v2.6 的 IR 變動若在 DSL 之前完成，可避免 DSL 的二次遷移。

## 3. 跳過與延後的預設立場

| 項目 | 預設立場 | 重新評估條件 |
|---|---|---|
| 綜合報告 JSON（C4） | 延後；先定義 schema（面積、時序欄位與來源工具版本） | 有實際的綜合流程輸出可作為輸入樣本時 |
| ILP 排程器 | 跳過 | 1.x 驗收案例需要證明最佳性時 |
| 浮點 RTL 降階 | 跳過 | 有明確的浮點硬體需求與驗證預算時 |
| SigId 改為 `Nat` | 納入 v2.0.0；若 RFC 不通過則保留 `String` | RFC-1 審查結果 |

## 4. 風險與對策

| 風險 | 版本 | 對策 |
|---|---|---|
| 破壞性變更的遷移成本高 | v2.0 | RFC + 遷移指南先行；所有破壞性項目集中於 v2.0.0 |
| `pathRtl_refine` 的可觀察關係證明量大 | v2.2 | 先證 `skidStep_observable_din_irrel`，失敗時退回「僅 FIFO 非空時」的限制版本 |
| 通用 n 的歸納不易 | v2.2 | 備援：有限集合 `n ∈ {2,4,8}` |
| 共用 pass 的時序對齊錯誤 | v2.3 | 單一功能單元範圍；cosim + LEC 雙重檢查 |
| 多時鐘域的交錯語義複雜 | v2.5 | 先只保證 WF 與 2-FF 同步器，不做完整 CDC 證明 |
| 工具鏈不可用（yosys 連結錯誤） | 全部 | 沿用 1.x：僅暫存副本修補，不改系統軟體；`YOSYS` 環境變數指定 |

## 5. 驗收標準（每版共通）

- `lake build` 無錯誤、無 `sorry`、無新增 `axiom`。
- `scripts/check_examples.sh`、`scripts/cosim.sh`、`scripts/sva.sh` 全數通過；`scripts/lec.sh` 在 yosys 可用時通過。
- `scripts/docgen.py --check` 與 `scripts/perf_check.py` 通過（若有刻意的基準變更，於 CHANGELOG 說明並更新 `perf-baseline.json`）。
- 每版一個 commit，CHANGELOG 條目與本文件的勾選同步更新。
- 破壞性變更須在 CHANGELOG 標示 BREAKING，並附遷移指南連結。

## 6. 建議的下一步

1. 先寫 RFC-1（`SigId` → `Nat`）與 RFC-2（`memRead` 併入 `CombExpr`），各一份，交由使用者確認後再開始 v2.0.0 實作。
2. 在 RFC 確認前，v2.2 的 `skidStep_observable_din_irrel` 可以獨立進行（不依賴 v2.0 的 IR 變更），若要提前可開為獨立分支。
