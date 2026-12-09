# Changelog — LeanEDA HLS

格式參考 Keep a Changelog；語義版本政策見 doc/hls/API.md §2。

## [v1.4.5] — 記憶體語義對照與 cosim 衛生（§2.7 P0-3 / P1-2）

### 新增
- `LeanEDA/HLS/MemSim.lean`：記憶體埠描述（`memSPPorts` / `memDPPorts`）與參考模擬（`simSP` / `simDP`，以 `memRead` / `memWrite` / `memDPStep` 為準）。
- `leaneda mem`：產生 `emitMemSP` / `emitMemDP` 的 Veryl 原始檔、向量與 SystemVerilog 測試平台；cosim 納入 `mem_sp`、`mem_dp`。
  寫後讀衝突（write-first）覆蓋 29 週期；竄改 write-first 的 mutant 會回報 MISMATCH。
- `renderTb` 新增 `withRst`（無 reset 的 DUT）與 `warm`（略過前幾週期的比對，記憶體寫入階段的 X）。

### 變更
- `scripts/cosim.sh`：在 `build/sim/veryl` 複本內執行 `veryl build`，不再改寫已追蹤的 `build/veryl/*.sv`（P1-2）。
- `.gitignore`：忽略 `build/sim/veryl/`。

## [v1.4.6] — API 參考與效能回歸追蹤（§2.7 P2-2）

### 新增
- `scripts/docgen.py` → `doc/hls/api-ref.md`：從 docstring 自動產生 API 參考（CI：`--check`）。
- `scripts/perf_check.py` 與 `doc/hls/perf-baseline.json`：證明面積（定理數、行數）與 Veryl 輸出大小的回歸追蹤；
  輸出大小成長 >20% 或定理數減少即失敗。CI 步驟已加入（`.github/workflows/ci.yml`）。

### 跳過
- §4.2 LEC 抽查：需要與 IR 獨立的第二 netlist，IR 本身不是 netlist；以 cosim（v1.4.2）的抽樣等價檢查代替。
- §4.2 綜合報告 JSON：沒有既定輸入來源與 schema，無法驗收。

## [v1.4.7] — FIFO 順序、skid 修正與記憶體／管線補完（§2.8）

### 修正（行為變更）
- `skidStep`：in_ready（= !skid.v）為假時仍接受 in_valid，轉移發生於 ready=0 的拍，producer 重送會造成重複。
  現以 `inValid ∧ !skid.v` 閘控（與 regStage 的 v1.4.3 修正同類）。反例以 `#eval` 驗證（修正前 `[2,3]`，修正後 `[2]`）。

### 新增
- `LeanEDA/HLS/FifoOrder.lean`：`fifoN_order`（輸出為被接受輸入序列的前綴、佇列為後綴）、`fifoN_inv_run`、
  `fifoN_no_pop_when_empty`、`fifo2_abs_step`（fifo2 與 fifoN 2 一致；前提 r1v → r0v）、`fifo2_inv_step`。
- `LeanEDA/HLS/MemRegs.lean`：小深度記憶體併入 IR（`memRegsRTL`，2^aw 字暫存器陣列）與精化 `memRegsRTL_refine`（對應 `memRead` / `memWrite`）；Registry `mem_regs`。
- `LeanEDA/HLS/PipeRTL.lean`：`pipeNRTL n w`（n 級暫存器鏈）與 `pipeNRTL_step` / `pipeNRTL_fold`（對應 `pipeNStep` / `pipeNFold`）；Registry `pipe_n3`。
- `LeanEDA/HLS/Fifo4RTL.lean`：深度 4 FIFO 的 RTL（`fifo4Rtl`，槽位有效位表示）與精化 `fifo4Rtl_refine`（對應 `fifoNStep 4`，所有佇列形狀與控制輸入）；Registry `fifo4`。
- `LeanEDA/HLS/PipeFill.lean`：`pipeNFold_eq`（串流閉式）、`pipeN_stream`（內容為最近 N 筆輸入）、`pipeN_fill`（N 筆 valid 後全級 valid）。
- `LeanEDA/HLS/SkidRTL.lean`：skid buffer 的 RTL（`skidRtl`，主槽／側槽四個暫存器）與精化 `skidRtl_refine`（對應 `skidStep`）；Registry `skid`。
- `LeanEDA/HLS/FsmHandshake.lean`：FSM 控制的握手資料路徑（`fsmBufRtl`，狀態由通用 FSM lowering 產生）、`fsmBufRtl_refine`、`fsmBuf_matches_regStage`；靜態死結／可達性檢查 `fsmBuf_hasExit` / `fsmBuf_no_unreachable` / `fsmBuf_closed`；Registry `fsm_buf`。
- `LeanEDA/HLS/CombStageRTL.lean`：組合函數段的 RTL（`combStageRtl`）與 `combStageRtl_refine`（對應 `combStage` 的組合語義）；Registry `comb_stage8`。
- `LeanEDA/HLS/CompOrder.lean`：組成資料路徑（FIFO4 → skid，握手耦合）的抽象順序保持定理 `comp_order`。RTL 層的組成未完成（見 roadmap §2.8 Q8）。
- `LeanEDA/HLS/SkidOrder.lean`：`skid_order_step`（抽象佇列的單步順序）、`skid_inv_step`、`skid_inReady_no_comb_path`。

## [v1.4.8] — 1.x 路線圖的收尾（逐項對帳）

### 新增
- `Loop.lean`：`loopBodyRTL`（body 為任意 CombExpr）與 `loopBodyRTL_refine`；`loopAccRTL_regs_eq`（累加器為其特例）。
- `Schedule.lean`：`bindingOk_sound`（ok ⇒ 無衝突）、`bindingOk_complete`（衝突 ⇒ 偵測）。
- `PipeFill.lean`：`pipeN_delay`（串流式 N 級延遲）。
- `Sva.lean`：重置斷言 `rst |=> !valid`。

### 跳過（明確延後，理由見 roadmap1.x）
- 綁定的共用 pass（多運算共用一個功能單元的 RTL）；通用深度 FIFO 的 RTL；排程→單週期 RtlModule（由流水化降階取代）；
  組成資料路徑的 RTL（多實例層級保持未證）；LEC 抽查與綜合報告 JSON；IR 構建語法糖。
- v2.0 範圍（不在 1.x）：memRead 併入 CombExpr、SigId 改 Nat、多時鐘域／CDC、非同步 reset、浮點/定點、新前端 DSL、平行排程器。

### 文件
- roadmap1.x.md：所有未勾選項目皆已標明「完成」「部分完成（含跳過範圍）」或「跳過／v2.0 延後」與理由。

## [v1.4.4] — 層級扁平化正確性與 Fifo2 RTL（§2.7 P0-1 / P0-2）

### 新增
- `LeanEDA/HLS/HierarchyCorr.lean`：單一子實例的扁平化保持單步語義（`addInst_stepClock_iff`，雙向），
  `flattenModule_single` 銜接 `flattenModule`；`Examples/Hierarchy.lean` 以 `counter8Top_flat_correct` 具體實例化，單射性由 `u0_inj` 證明。
  負向測試：未連線埠（`regWidthMismatch`）、名稱碰撞（`nameConflict`）。
- `LeanEDA/HLS/Fifo2RTL.lean`：`fifo2Rtl w`（`fifo2Step` 的 RTL）與 `fifo2Rtl_refine`（16 個控制組合，全部成立）；
  Registry 新增 `fifo2`，cosim 與 SVA（`out_valid && !out_ready |=> out_valid`、`$stable(out_d)`）通過。

### 限制
- 扁平化保持定理目前限於「包裝模組無自身組合與暫存器、單一實例、重新命名單射（以參數 `hinj` 給出）」。
- 非同步 reset、多實例與多層巢狀的保持定理留待後續。

## [v1.4.3] — 握手斷言（最小集）與 regStage 接受條件修正

### 修正（行為變更）
- `regStageStep`：接受條件由 `s.v && outReady` 改為 `!s.v || outReady`（即 `in_ready`）。先前空暫存器永遠不接受輸入，
  導致 `reg_stage` 的 `out_valid` 恆為 0。`regStageRTL` 的 next 同步修正：`r_v' = r_v ? (out_ready ? in_valid : 1) : in_valid`，
  資料暫存器同理。
- 回歸：`regStage_accept_empty`（空暫存器接受輸入）；`regStageRTL_refine` 與 `regStage_hold` 仍成立。
- 注意：先前的共模擬（v1.4.2）以相同（有缺陷的）IR 為期望值，無法發現此問題——這是規格層級的錯誤，需由語義性質檢查發現。
  FIFO2（`fifo2Step`）與三級管線（`pipe3Step`）經檢視無相同問題。

### 新增（`LeanEDA/HLS/Sva.lean`）
- `svaChecker`：對輸出側 `X_valid`（輸出）+ `X_ready`（輸入）通道產生 `assert property`：
  `X_valid && !X_ready |=> X_valid`；有資料埠 `X_d` 時加 `|=> $stable(X_d)`。輸入側通道的環境義務僅列為註解。
- `regStage_hold`：Lean 端證明 regStageRTL 在 `r_v = 1, out_ready = 0` 時單步保持 valid 與資料。
- `leaneda sva [name ...]` 與 `scripts/sva.sh`：產生斷言模組與測試平台，以 Verilator `--binary --timing --assert` 執行。
  reg_stage：通過；竄改斷言（`|=> !out_valid`）時回報 `Assertion failed`。

### 變更
- 向量激勵：1-bit 控制訊號依相位切換佔空比（25/50/75%），使佇列達到滿與停頓（先前 fifo4 從未滿）；預設 256 週期。
- 向量激勵改為 64 位元乘法混合（`stimVal`）：舊雜湊的低位元幾乎恆為 0，導致記憶體位址只覆蓋 0。
- 向量激勵改為雜湊式（每通道獨立），預設 64 週期；先前 `in_valid` 與 `out_ready` 的奇偶相關使停頓情境無法覆蓋。
- `scripts/cosim.sh` 排除 `*_sva_tb.sv`，14 個範例全部 PASS。

## [v1.4.2] — CLI 通用模組向量與共模擬

### 新增（`LeanEDA/HLS/Vectors.lean`）
- `simVectors`：對任意 `RtlModule` 以 IR 語義逐週期模擬（確定性激勵、第 0 週期 reset），輸出 rst、輸入、輸出（邊緣前取樣）。
- `renderVectors` / `renderTb`：渲染 `<name>.vectors` 與 SystemVerilog 測試平台（`<name>_tb.sv`，比對輸出並印出 `VECTORS PASS/FAIL`）。

### 變更
- `leaneda vectors [name ...]`：對全部範例（或指定名稱）產生向量與測試平台（取代僅限 counter8 的舊流程）。
- `scripts/cosim.sh`：`leaneda emit` → `veryl build` → iverilog 逐一共模擬，14 個範例全部 PASS。
- `.gitignore`：忽略 `build/sim/tb_*` 編譯產物。

### 驗證
- 反例：竄改期望值後 testbench 回報 `MISMATCH` 與 `VECTORS FAIL`。
- 注意：取樣規則假設 Veryl 產生的 SV 與 IR 語義一致；此為共模擬抽查，不構成 Lean 證明（與 §4.2 LEC 同性質）。

## [v1.4.1] — 排程 DFG → 流水化 RTL 降階

### 新增（`LeanEDA/HLS/SchedRTL.lean`）
- `dfgToRtl df outNode W`：每個 DFG 節點降為一個暫存器（next = `op(lhs, rhs)`，reset 0）；輸出埠為 `outNode` 的組合別名（延遲一拍）。
- 順序語義 `dfgRun` 與不動點引理 `dfgRun_fixed`、良好性 `dfgRun_good`、算術寬度保持 `arith_eval`。
- 單步 `dfg_step`、單步保持 `step_ok`。
- 精化定理 `dfgRTL_refine`：節點暫存器在 cycle(n) 週期後 == 順序語義值；輸出埠在 cycle(outNode) 後一拍 == 輸出值。
  排程來源為 `asap`，依賴時序由 `asap_valid`（v1.3.1）提供。
- 範例 `addTree4`（四輸入加法樹）：拓撲、排程、`validSchedule`、`checkModule`、`emitVeryl` 皆以 `decide` / `rfl` 驗證；
  Registry 新增 `add_tree4_pipe`，`veryl check` 通過。

### 前提（明列於定理）
- 拓撲唯一（`topoUnique`）、運算為算術 / 位元（`arithOp`，不含 eq / ult）、寬度一致、輸入與節點目標不衝突、輸出名不與目標衝突且不被節點讀取。

## [v1.3.4] — 排程視圖清理

### 移除（實驗性 API）
- `asapEntries` / `asapEntries_head`（v1.2.0 新增）：累加方向與 `asapAux` 相反，未證明等價，予以刪除。
  依 API.md，`asap` 系列為實驗 API，minor 版可調整；`asapEntries` 不在凍結表中。
  正式排程正確性以 `validSchedule` / `asap_valid`（v1.3.1）為準。

## [v1.3.3] — Moore / Mealy 輸出與 toggle 遷移

### 新增
- `fsmToRtlOut`：通用 lowering 加上組合輸出（`CombAssign` 串列）。
- 引理：`evalExpr_congr`、`evalCombList_other`、`fsmPick_congr`；精化 `fsmToRtlOut_refine`（單步、含輸出）。

### 變更
- `toggleRTL` 改由通用 lowering 產生（`run` 為 Moore 輸出）；`toggleRTL_refine` 改證為通用定理的推論，陳述不變。
- `toggle_fsm.veryl` 因此改變文字（語義等價，`veryl check` 通過）。

## [v1.3.2] — 多步 FSM 精化

### 新增
- `fsmTrace`（FSM 軌跡）、`fsmRegTrace`（以 `stepClock` 逐週期執行 `fsmToRtl` 的暫存器值）。
- `fsmToRtl_trace`：多步精化定理（前提：`0 < numStates`、`numStates ≤ 2^sw`、轉移目標有界、條件 1 bit），
  對所有週期 t，RTL 暫存器值 == `fsmTrace t` 的 sw bit 編碼，且狀態合法。

## [v1.3.1] — 排程依賴驗證

### 新增
- `Schedule.lean`：`targetsOf` / `topoUnique`（拓撲序與目標唯一性）、`validSchedule`（可執行依賴檢查）。
- 定理：`lookup_asapAux_of_not_target`、`asapAux_defining`（最終結果的定義式）、`asap_valid`（`asap` 產出的排程滿足依賴）。
- 範例 `exDfg` 的 `validSchedule` 驗證與非拓撲序反例。

### 偏差 / 註記
- `asapEntries` 與 `asapAux` 未證明等價，`asapEntries` 加註 superseded（保留以維持已發佈引理）。
- 排程結果降階為 RTL 留待 v1.4。
- 文件 `roadmap1.x.md` §2.4（v1.2）提及的 `asapAux_head` 在程式中不存在，待釐清（非本版引入）。

## [v1.3.0] — 通用 FSM lowering

### 新增
- `fsmToRtl`：通用 FSM → RtlModule lowering（`chainE` / `dispatchE`，狀態暫存器 `s`，sw bit 編碼）。
- `fsmToRtl_refine`：單步精化定理（前提：`numStates ≤ 2^sw`、轉移條件為 1 bit）。
- `toggleGen`（通用 lowering 產生的 toggle）與 `toggleGen_refine`；`ringGen`（三狀態環）。
- 可達性靜態檢查：`fsmSucc` / `fsmClosed` / `fsmReach` / `unreachableStates`，
  不變式 `fsmReach_invariant`；範例 `deadFsm` 偵測死碼。
- `Registry` 新增 `toggle_gen`、`ring_gen`；`veryl check` 通過。

### 偏差
- 未將既有 `toggleRTL` 改由通用 lowering 產生（含 `run` 組合輸出，精化需另行處理），`toggleRTL` 保持不變。
- 精化僅為單步；多步（n 步）版本未完成。

## [v1.2.2] — reset 與 mux 語義誠實化

### 新增
- `WFError.unsupportedReset`：`syncReset = false` 由 `checkModule` 拒絕（非同步 reset 待 v2.0）。
- 負向測試：`badMuxCond`（mux 條件含 mux → `nestedMux`）、`badAsyncReset`。

### 修正
- `muxPositionOk`：mux 條件式必須不含 mux（先前漏檢，printer 會輸出 `<nested-mux>`）。
- `Memory.emitMemSP` / `emitMemDP`：移除未使用的 `rst` 埠（**輸出行為變更**；全 repo 無呼叫點）。

## [v1.2.1] — 編譯修補與誠實命名

### 新增
- `Handshake.lean` 納入根模組（`LeanEDA.lean` import）；FIFO 容量 / 穩定定理重寫並通過編譯。

### 修正
- 移除除錯用 `trace_state`。
- `fsmNoDeadlock` 更名為 `fsmHasExit`，docstring 明載為語法出口檢查、非活性證明。
- `spec.md`：補 `mul` / `shl` / `lshr`，套件樹改為實際模組，M5 狀態更新，新增 M6 / M7 規劃列。

## [v1.2.0] — 迴圈與記憶體

### 新增
- `LeanEDA.HLS.Loop`：
  - `LoopState` / `loopStep` / `loopFold` 定界迴圈語義
  - `loopFold_gen` / `loopFold_run` 執行定理（iterate + iterate_comm，歸納證明）
  - `loopAccRTL` 累加器迴圈 RTL lowering + `loopAccRTL_refine` 單步精化
  - `ofNat_succ` 計數器遞增引理
- `LeanEDA.HLS.Memory` 擴充：雙埠記憶體 `memDPStep`（write-first 衝突語義）
  + `memDP_noConflict` / `memDP_conflict` / `memDP_write_read` 定理 + `emitMemDP`。
- `LeanEDA.HLS.Schedule` 擴充：`Binding` / `bindingOk` 綁定衝突偵測器（正反測試）、
  `asapEntries` 排程項目視圖 + `asapEntries_head` 一般化引理
  （頭節點 cycle == 1 + max 依賴 cycle）。

### 修正
- Printer：暫存器賦值 lowering 升級為 value × enable 雙 mux 展開
  （`lowerAssignFull`，致能 mux 鏈正確展開為巢狀 if-else）。
- Printer：`ult` 輸出更正為 Veryl 的 `<:` 運算子（`<` 為泛型符號）。

## [v1.1.0] — 語言表達力補全

### 新增
- `BinOp` 新增 `mul` / `shl` / `lshr`（截斷與邏輯位移語義）；
  DSL 新增 `mulE` / `shlE` / `lshrE`；`mul_sem` 語義引理。
- `Hierarchy.flattenDeep`：巢狀層級深度扁平化（fuel 遞迴 + 環偵測 fail-safe）、
  `stepClockHD` 深度層級語義。
- `hls_simp` 帶參數版（`elab` 程式化 simp；方括號語法），遷移至 `DSL.lean`。
- FIR-4tap 案例：`fir4`（組合精化）、`fir4DFG` + ASAP 排程、
  `fir4Sched` + `fir4Sched_refine`（兩步排程精化）。

## [v1.0.0] — API 穩定版

## [v1.0.0] — API 穩定版

### 旗艦案例（§10.1）
- `LeanEDA.HLS.Examples.LeanCipher`：Feistel 加密輪完整定理鏈——
  數學規格（`roundP` / `invRoundP`）+ 可逆性定理（`decrypt2_encrypt2`，
  兩輪全輸入域，bv_decide 自動判定）+ `feistelRTL_refine`（RTL == 規格）+
  輸出通過 veryl check。

### 穩定性承諾（§10.2–10.3）
- `doc/hls/API.md`：公開 API 表面凍結、語義版本政策、TCB 清單定稿。
- 可重現建置：lean-toolchain 釘選 Lean 4.36.0、Veryl 0.23.x。
- lakefile 版本升至 1.0.0。

## [v0.9] — 工具鏈整合

### 新增
- `leaneda` CLI（lake `lean_exe`）：`emit` / `check` / `report` / `vectors`。
- `LeanEDA.HLS.Examples.Registry`：內建範例註冊表（8 個範例，
  良構檢查 + 資源報告 + Veryl 輸出共用）。
- 共模擬 harness：IR 語義期望值向量 + counter8 SystemVerilog testbench
  （`scripts/cosim.sh`，iverilog 可用時自動 diff）。
- 使用者指南 `doc/hls/tutorial.md`。

## [v0.8] — 效能證明與資源報告

### 新增
- `LeanEDA.HLS.Perf`：
  - `pipeN_steady` 穩態吞吐定理（1 data/cycle，任意級數）+ `pipeNStep_full`
  - `pipe3_full` 填充定理（latency = 3，搭配 v0.4 精確 latency）
  - `resourceReport` 資源報告 + 參數化資源成長定理（counterOf w regBits = w）

## [v0.7] — 證明自動化與參數化

### 新增
- `LeanEDA.HLS.Param`：
  - `hls_simp` tactic（標準 simp 套件）
  - `bv_decide` 整合：`aluMux_eq_spec` + `alu8_refine_bv` 全鏈路定理
  - `counterOf w` 任意位寬計數器 + 參數化 reset / 遞增定理
  - `pipeNStep` / `pipeN_idle` 任意級數管線 + 空閒保持定理（雙重歸納）

## [v0.6] — FSM IR 與記憶體模型

### 新增
- `LeanEDA.HLS.Fsm`：`FsmDecl` / `fsmStep`（fsmPick 遞迴語義）、
  `fsmStep_bound` 可達性定理、`toggleFsm` 範例 + `toggleRTL` lowering +
  `toggleRTL_refine` 精化定理（全輸入域）。
- `LeanEDA.HLS.Memory`：`MemContents` 函數式記憶體、`memWrite` / `memRead`、
  `memWrite_read` / `memWrite_ne` 一致性定理、`emitMemSP` 單埠同步記憶體
  Veryl lowering（veryl check + transpile 通過）。
- 範例輸出新增 `toggle_fsm`、`mem_sp`。

## [v0.5] — 排程 IR：DFG 與 ASAP

### 新增
- `LeanEDA.HLS.Schedule`：`DfgNode` / `Dataflow` 資料流圖表示、
  `asap` ASAP 排程器、`asapAux_all_ge1` 一般性引理（所有節點 cycle ≥ 1）。
- `adderTree2` 範例：DFG → ASAP（t1@1, y@2）→ 排程後 lowering
  （cycle 1 節點落管線暫存器）→ `adderTree_refine` 排程精化定理
  （常數輸入兩拍輸出 == 資料流語義）。
- 範例輸出新增 `adder_tree_sched`（veryl check 通過）。

## [v0.4] — 微架構 IR：握手、FIFO、管線

### 新增
- `LeanEDA.HLS.MicroArch`：
  - `RegStage` 暫存器級 + `regStage_stable` / `regStage_backpressure`
  - `Fifo2` 深度 2 FIFO + `fifo2_stable` / `fifo2_no_accept` / `fifo2_backpressure`
  - `Pipe3` 三級管線 + `pipe3_latency`（3-cycle latency）/ `pipe3_idle_stay`（歸納）
  - `regStageRTL` lowering + `regStageRTL_refine`（RTL == 微架構語義，全輸入域）
- 範例輸出新增 `reg_stage`（通過 veryl check + transpile）。

### 修正
- `pipe3Step` 管線級轉發後清空（資料不重複持有），符合無背壓管線語義。

## [v0.3] — Combinator DSL 與黃金模型精化

### 新增
- `LeanEDA.HLS.DSL`：`cst` / `var` / `muxE` / `addE` / `subE` / `andE` / `orE` /
  `xorE` / `eqE` / `ultE` / `zextE` / `truncE` 建構器。
- `alu8` 範例 + `alu8_refine`：全輸入域精化定理（`evalExpr == aluSpec`）。
- 位寬語義定理：`trunc_sem`（截斷 == mod 2^nw）、`zext_sem`（零擴充不變值）。

### 變更（printer / WF）
- mux lowering：Veryl 0.23 的 `if` 為敘述而非運算式，`lowerAssign` 把 RHS
  頂層 mux 鏈展開為巢狀 if-else；WF 新增 `nestedMux` 規則
  （禁止 mux 出現在 `bin` / `zext` / `trunc` 運算元內）。
- 輸出埠驅動統一進 `always_comb`（Veryl 實測允許對 output port 賦值）。
- 層級前綴分隔符由 `.` 改為 `_`（Veryl 識別碼不允許 `.`）。

## [v0.2] — 良構檢查、模組層級、測試基建

### 新增
- `LeanEDA.HLS.WF`：`checkModule` 良構檢查
  （名稱唯一性 / 雙重驅動 / 組合迴圈 / 未定義訊號 / 位寬一致），
  `emitVeryl` 以其為前置條件。
- `LeanEDA.HLS.Hierarchy`：`ModuleInst` 子模組實例、`flattenModule` 扁平化、
  `stepClockH` 層級語義（v0.2 限制：子模組須為扁平模組）。
- 測試模組集：`shiftreg2`（2 級移位暫存器，含 reset / step 定理）。
- `counter8Top` 層級範例：扁平化結構相等 + 語義傳遞定理 + fail-safe 測試。
- 良構負向測試五例（rfl / kernel 求值）。
- `scripts/EmitExamples.lean` + `scripts/check_examples.sh`：範例輸出 Veryl 驗證。
- CI（GitHub Actions）：`lake build` + `veryl check`。

### 修正
- `updateRegs` 的累加狀態不再被誤用為讀取狀態
  （暫存器 next 值一律讀取進入本步前的 combSt，符合 spec §7.2）。
- `checkModule` 允許「輸出埠由組合邏輯驅動」的合法模式。

## [v0.1] — RTL IR 核心與語義

- RTL IR（`CombExpr` / `RegDecl` / `RtlModule`）與 cycle 語義。
- 位寬推導（`inferWidth` / `buildWidthEnv`）。
- Veryl 0.23 後端 printer（`veryl check` + transpile 實測通過）。
- `counter8` 範例：reset / 單步遞增 / n 週期歸納定理。
- `doc/hls/spec.md` 設計規格書。

## [v1.4.9] — 1.x 收尾：組成路徑 RTL、LEC、IR helper

### 新增
- `PathRTL.lean`：`pathRtl`（深度 4 FIFO 與 skid 以訊號更名併入同一模組，`path4_skid`）；`renameE` 與更名保持求值 `evalExpr_rename`；`avoidsComb`（運算式不讀組合輸出）與 `evalExpr_avoids`；`fvReg_avoids` / `fdReg_avoids`。
- `Helpers.lean`：`var'`、`regChain`（`regChain_length`）、`vrPorts`、`delayLineRTL`。
- `LEC`：`scripts/lec.sh` 與 `leaneda lec`（`IRVerilog.lean` 的參考網表；yosys `miter -equiv` + `sat -seq 40`）；21/21 通過，改動參考網表的變異正確失敗。
- Registry：`path4_skid`；cosim 24/24、SVA 通過、`veryl check` 通過。

### 跳過／延後
- `pathRtl_refine`（組成路徑的精化定理）：FIFO 空時 `fd0` 無定義，`md`／`sd` 在 valid 為假時與抽象不同；需改為僅對有效項目的關係，移至 v2.0。
- 綜合報告 JSON（無既定輸入來源與 schema）；通用深度 FIFO RTL；綁定的共用 pass（維持 1.x 既定跳過理由）。

### 環境注意
- 系統的 yosys 因 libtcl 連結錯誤無法執行；僅於暫存副本修補，未修改系統軟體。`YOSYS` 環境變數可指定可用的 yosys。

## [v2.0.0] — 2.x 第一版：陣列讀出糖衣；SigId 決定保留 String

### 新增
- `LeanEDA/HLS/ArrayRead.lean`：`memReadE aw dw ad`（以任意位址運算式讀取 2^aw 字，RFC-0002 方案 B）、`arrRdChain`、`memRdChain_eq_arr`、`arrRdChain_eval`、`memReadE_eval`。
- Registry `arr_read`（4 字暫存器檔，讀出位址為 `raddr xor 1`）；cosim 通過。

### 決定（RFC）
- RFC-0001（`SigId` → `Nat`）：**維持 `String`**，移出 v2.0.0。量測：狀態操作合成基準約 9 倍加速，但端到端未量測，依 RFC 門檻退回方案 C（見 `doc/hls/rfc/rfc-0001-sigid-nat.md` §7）。
- RFC-0002（`memRead`）：採方案 B（糖衣）。`CombExpr` 未新增建構子，IR 語義未改，因此本版**無破壞性變更**；真正的記憶體原語（方案 A）列為 v2.x 候選。

### 注意
- 本版不含 BREAKING 變更（原計畫的破壞性包已縮減為零）；路線圖 §2 v2.0.0 的條目已對應更新。
- LEC 本版：22/23 通過；`path4_skid` 的 SAT（40 拍）超過一小時未收斂，已中止，**未驗證**（列為待辦，需縮短界限或分段證明）。

## [v2.1.0] — 非同步 reset

### 新增
- `LeanEDA/HLS/AsyncReset.lean`：`asyncView`（reset 為高且模組非同步時，暫存器立即讀出 reset 值）、`resetFold` 與 `resetFold_get`、`async_view_reset`（非同步 reset 立即生效）、`stepClock_reset_regs`（時脈邊緣後暫存器為 reset 值，同步與非同步相同）、範例 `asyncCounterRTL`。
- 輸出分專案：`syncReset = false` 的模組寫入 `build/veryl_async/`（`reset_type = "async_high"`）；同步模組仍在 `build/veryl/`。Veryl 0.23 的 `reset_type` 為專案層級設定，無法逐模組選擇（以 scratch 專案驗證，見 roadmap2.x v2.1）。
- `Vectors.simRows`：輸出以 `asyncView` 計算；非同步模組另於 t ≡ 20 (mod 37) 施加 reset 脈衝。同步模組的向量與既有行為不變。
- cosim：`counter_async` 通過；以移除 `posedge rst` 的突變版本驗證測試可分辨（7 處不符）。

### 變更（BREAKING）
- `WF.checkModule` 不再以 `unsupportedReset` 拒絕 `syncReset = false`；`WFError.unsupportedReset` 已移除。
- `genSva` / `genLec` 僅處理同步模組（非同步模組的參考網表與斷言未實作）。

### 驗證
- `scripts/check_examples.sh`：同步與非同步兩個專案皆 `veryl check` 通過。
- cosim 26/26；SVA 6/6；docgen 與 perf 通過。LEC 本版未重跑（同步範例未變）。

## [v2.2.0] — 通用深度 FIFO 與組成路徑的精化

### 新增
- `LeanEDA/HLS/GenFifoRTL.lean`：`fifoNRtl n w`（任意深度 n；槽位表示與 `fifo4Rtl` 相同；次態只依賴 i-1、i、i+1 三槽）。
- 精化 `gfifo_refine`：狀態對應 `GF`（|q| ≤ n，1 ≤ n）時，單步 RTL 存在，且結果對應 `fifoNStep n`（有效位與資料）。無 `sorry`。
  關鍵引理：出列後佔用 m 滿足 `bv_i ⟺ i < m`（`bool_bv_id`）；`fifo_shape` 給出 `fifoNStep` 的列表形式。
- Registry：`fifo_n3`、`fifo_n6`；`checkModule` / `emitVeryl` 以 `decide` / `rfl` 通過；cosim 與 SVA 通過（滿與空皆有覆蓋：深度 3 與 6 的向量中 in_ready=0 與 out_valid=0 各約 70–90 拍）。
- 模組名稱依深度命名（`fifo_n3`、`fifo_n6`），避免 Veryl 模組重名。

- `LeanEDA/HLS/PathRefine.lean`（C1）：`pathRtlG w`（組成路徑，FIFO 暫存器取自通用 `fvRegG 4`／`fdRegG 4 w`）與 `pathG_refine`（無 `sorry`）。
  精化關係 `RP` 的 skid 部分是**可觀察**的：`md` 只在主槽有效時、`sd` 只在側槽有效時與抽象 `skidStep` 相等（`skid_obs`、`skid_md_nv`、`skid_sd_nv`）。
  理由：FIFO 空時 `fd0` 無定義，抽象以 `headD din` 餵入 skid；兩者只在不可觀察的位置不同。
- Registry `path4g_skid`；cosim 29/29、SVA 9/9、veryl check 通過。

### 未完成／注意
- LEC 本版未對 `fifo_n3`／`fifo_n6`／`path4g_skid` 執行（yosys 的 SAT 時間）。
- 既有的 `pathRtl`（`path4_skid`，v1.4.9）保留不變；其精化未證明，新的精化對象是 `pathRtlG`。

## [v2.3.0] — 資源綁定的共用（範圍縮減版）

### 新增
- `LeanEDA/HLS/SharedUnit.lean`：兩個加法運算綁定到同一個加法器（相位暫存器 `ph` 時間多工）。
  `sharedAddRtl w`（共用）與 `unsharedAddRtl w`（未共用，兩個加法器）。
- 精化：`shared_step_refine`（相位 p 時共用版本寫入的暫存器等於 x_p + y_p，另一個保持）、`unshared_step_spec`、
  `shared_eq_unshared`（同一拍共用與未共用版本的對應次態相等）。皆無 `sorry`。
- Registry `add2_shared`、`add2_unshared`；cosim 31/31、SVA 9/9、veryl check 通過。

### 範圍縮減（相對 roadmap2.x 的規劃）
- 原計畫的通用 `shareUnits : Schedule → Binding → RtlModule` 與其精化**延後為 v2.3.x**：本版只交付「兩個運算、一個加法器」的具體實例。
  理由：通用的時序對齊與多單元綁定需要獨立的設計；具體實例已驗證單拍的正確性（精化定理），並作為通用 pass 的目標範例。
- 精化為單拍；多拍的「輸入穩定」假設（同一埠在兩拍之間的取值）未形式化。
- LEC 本版未對 `add2_shared` 與 `add2_unshared` 之間的等價執行。

## [v2.4.0] — 資源受限的列表排程與品質引理

### 新增
- `LeanEDA/HLS/ListSched.lean`：`listSched k df`（每拍至多 k 個運算；節點依拓撲序，每個節點放在依賴之後且有空位的最早 cycle）。
- 正確性（無 `sorry`）：
  - `listSched_valid`：拓撲唯一時，結果滿足依賴（`validSchedule`）。
  - `listSched_capacity`：每拍運算數至多 k（鴿籠原理 `exists_free` 保證搜尋必找到空位）。
- 品質：
  - `asap_le_listSched`：ASAP 排程是列表排程的逐節點下界（資源只會延後）。
  - `listSched_eq_asap`：節點數小於 k（資源不受限）時，列表排程即 ASAP 排程。
- 範例：`exDfg` 在 k = 1 下通過依賴與資源檢查（`decide`）。

### 範圍說明
- roadmap2.x 規劃中的「ILP 排程」列為跳過（不引入外部求解器）；本版品質比較基準為 ASAP（下界與無約束等價）。
- 未證明列表排程的長度上界（makespan ≤ 常數 × ASAP）；需要時另立項。

## [v2.5.0] — 跨時鐘域（CDC）的靜態規則與兩級同步器（範圍縮減）

### 新增
- `LeanEDA/HLS/CDC.lean`：時鐘域對應 `domOf`；靜態規則 `cdcOk`（組合路徑不得跨域；暫存器跨域只允許單位元直接複製的同步器第一級 `isSyncStage`）。
- 定理（無 `sorry`）：`cdcOk_comb_same_domain`、`cdcOk_reg_cross_is_sync`、`sync2_delay`（兩級同步器延遲兩拍）。
- 範例：`sync2` 通過規則（`decide`）；組合直通跨域的 `badCombCross` 被拒絕。
- Registry `sync2`；cosim 32/32、SVA 9/9、veryl check 通過。

### 範圍縮減（相對 roadmap2.x 規劃）
- **未做**：IR 內建時鐘域型別（會是破壞性變更；本版以外部對應表標示域，不改 IR）。
- **未做**：多時鐘域的交錯（interleaving）語義與跨域的 `stepClock` 組合；非同步 FIFO 的形式證明。
- 規則是**充分條件**的靜態檢查：通過即保證組合路徑同域與暫存器跨域為同步器形式；不涵蓋亞穩態機率等物理性質。

## [v2.6.0] — 無號定點數（範圍縮減）

### 新增
- `LeanEDA/HLS/FixedPoint.lean`：`fixAddE`（同格式加法，捲繞）、`fixMulE`（乘法：精確乘積截去 f 個小數位後截斷為 wo 位，即向下取整）。
  定理（無 `sorry`）：`fixAdd_eval`、`fixMul_eval`（與 Nat 語義 `((x·y)/2^f) mod 2^wo` 逐位元相等）。
- 範例：`fix_mul`（Q4.4 乘法）、`fix_add`（Q4.4 加法）；`checkModule` / `emitVeryl` 通過；cosim 34/34；LEC `fix_mul` 通過（yosys）。

### 修正（本版發現的既有錯誤）
- `Printer`：位寬轉換原本輸出 `as logic<N>`，Veryl 0.23 不接受。現以 `castVeryl` 輸出 `as uN`（N ∈ {8,16,32,64}），其他寬度仍輸出舊形式並由 `veryl check` 拒絕。
- `IRVerilog`：零擴充的 Verilog 複製拼接少了一層大括號（`{8{1'b0}, x}` 應為 `{{8{1'b0}}, x}`），造成參考網表無法被 yosys 讀入。

### 範圍縮減（相對 roadmap2.x 規劃）
- 有號、飽和、四捨五入：未做（列為 v2.6.x）。
- 浮點（IEEE-754 規格層與 RTL）：未做（roadmap2.x 已列為跳過候選）。
- 定點寬度限制：Veryl 的無號型別僅 8/16/32/64 位元，其他寬度的轉換無法輸出（會被 `veryl check` 拒絕）。

## [v2.7.0] — 運算子前端（範圍縮減）

### 新增
- `LeanEDA/HLS/DSLOps.lean`：以 Lean 標準的運算子型別類別為 `CombExpr` 提供記號：`+`、`-`、`*`、`&&&`、`|||`、`^^^`、`>>>`、`<<<`。
  每個記號以 `*_def`（`rfl`）證明為建構子的縮寫。
- 等價：`opsInc_eq`（以記號撰寫的計數器與建構子版逐欄相等，`rfl`）。
- 範例：`ops_acc`（以記號撰寫的累加器）；`checkModule` / `emitVeryl` 通過；cosim 35/35。

### 範圍縮減（相對 roadmap2.x 規劃）
- 未做 do-notation 或巨集式的前端（`when`、迴圈展開等）。記號層的語法糖已足以避免手寫建構子；巨集前端列為 v2.7.x。
- 文字語法（非 Lean 內的 DSL）未做。


## [v3.0.0] — 本地張量 IR

### 新增
- `LeanEDA/HLS/TensorIR.lean`：張量程式 IR，元素型別為 `BitVec w`（模 2^w），資料為 row-major `List`。
  - `TNode`：`input`、`const`、`bin`（`add`/`sub`/`mul`）、`matmul`、`relu`（有號，`reluBV`）、`sum`（全體加總）。
  - `TGraph.inferShapes` / `TGraph.validate`：引用只指向較早節點、形狀一致、常數長度、matmul 內維 > 0、輸出索引。
  - `TGraph.eval`：參考語義（後續降階與 RTL 的精化對象）；`dotBV`、`matmulData`。
  - 範例：`tLinRelu`（`relu(x·W + b)`）、`tMatmul2`；負面範例 `tBadShape`、`tBadRef`（以 `rfl` / `decide` 驗證）。

### 與 roadmap3.x 規劃的差異
- 檔案位置改為 `LeanEDA/HLS/TensorIR.lean`（原規劃 `LeanEDA/Tensor/`），以沿用 `docgen.py` 的掃描範圍。
- `sumAxis` 縮為 `sum`（全體加總，輸出形狀 `[1]`）；依軸縮減可由 matmul 乘全 1 向量表達，延後。

## [v3.1.0] — 張量圖降階與端到端精化定理

### 新增
- `LeanEDA/HLS/TensorLower.lean`：
  - `lowerDf`：已驗證的 `TGraph` 完全展開為 `Dataflow`。葉節點（`input`/`const`）的元素成為輸入埠 `v_a_i`；
    `bin` 逐元素成為 DFG 節點；`matmul` 每個輸出元素成為乘積鏈加加法鏈（中間訊號 `v_a_idx_l_0|1`）。
  - `dfgToRtlM`、`dfgTraceM`、`dfgRTLM_refine`：多輸出版的 DFG → RTL 與其精化定理（每個輸出埠為節點暫存器的組合別名）。
  - `lower_sem`：**一般性**的降階語義定理。最終狀態若為降階 DFG 的不動點、葉元素值正確，則每個張量元素訊號等於 `TGraph.eval`。
  - `tensorRTL_refine`：端到端定理。`eval` 成功得到 out，且 RTL 在每個輸出元素的排程週期之後一拍，`y_i` 等於 out 的第 i 個元素。
  - `lowerChecks`：結構前提（拓撲序、名稱不重複、輸入／輸出不衝突）的可判定檢查；具體的圖以 `decide` 驗證。
  - 實例：`tmm2_refine`（2×2 矩陣乘）、`tlin2_refine`（線性層 `x·W + b`）。
- Registry：`tmm2`、`tlin2`；check_examples、cosim 37/37、SVA、LEC（兩者皆 PASS，有界 40 拍）。

### 變更
- `TensorIR.lean`：`inferShapesAux`、`TNode.shapeOf`（`bin`）、`TGraph.validate` 改以 `if` 表達檢查（原為 `for`／`unless`），
  語義不變，便於證明。

### 範圍縮減（相對 roadmap3.x 規劃）
- 結構前提（名稱單射、拓撲序）沒有一般性證明，而是對每個具體的圖以 `decide` 檢查 `lowerChecks`。
  語義部分（`lower_sem`）為一般性證明。大圖的 `decide` 成本為 O(n²)，因此大型設計改走 v3.3 的時間多工路徑。
- `const` 節點在 v3.1 仍以輸入埠表示（值由初始狀態綁定）；常數 ROM 留給 v3.3。
- `relu` / `sum` 尚不可降階（`TNode.lowerable`），於 v3.2 加入。

## [v3.2.0] — ReLU、加總與常數綁定

### 新增
- `TensorLower.lean`：
  - `relu` 降階：以遮罩恆等式 `x &&& ((x >>> (w-1)) - 1)` 展開為三個 DFG 節點；`relu_mask`（對**所有**位寬成立）、`lshr_msb`。
  - `sum` 降階：加法鏈，首項以 `x &&& x` 複製；`foldl_take_succ`。
  - `lower_sem` 涵蓋全部六種節點；`TNode.lowerable` 與其前提移除（**BREAKING**：`tensorRTL_refine` 的參數改變）。
  - 常數綁定：`dfgToRtlC`、`constTies`、`dfgTraceC`；`const` 節點的元素與 relu 常數（`k_sh = w-1`、`k_one = 1`）
    改由模組內部的組合常數指定，不再是輸入埠。`stepC_eq`、`traceC_eq`：常數就位時與 `dfgToRtlM` 的軌跡相同。
  - `tensorRTL_refine` 改為對 `dfgTraceC`（即 `tensorRtl` 實際輸出的模組）陳述。
  - 範例：`tlinrelu`（`relu(x·W + b)`）、`tdot4`（`sum(x ⊙ y)`）；`tlinrelu_refine`、`tmm2_refine`。
- `dfgRTLM_refine` 的結論另外輸出「輸入在軌跡中保持不變」。
- Registry：`tlinrelu`、`tdot4`；cosim 39/39、SVA、LEC（`tmm2`、`tlin2`、`tlinrelu`、`tdot4` 皆 PASS）。

### 與 roadmap3.x 規劃的差異
- 未新增 `BinOp.slt` / `ashr` 或 `mux` 節點：ReLU 以既有運算的恆等式表達，免去全 IR 的破壞性變更。
- 有號定點（`sfixMulE`、飽和截斷）仍延後。二補數下 `add`/`sub`/`mul` 的低 w 位元與有號運算一致，
  因此整數量化的推論（v3.4）不需要它；只有層間的定點重新縮放（算術右移）需要，列為 v3.x.x。

## [v3.3.0] — 時間多工的矩陣乘

### 新增
- `LeanEDA/HLS/MatmulSeq.lean`：
  - `matmulSeqRtl cw w m k n W`：只用一個乘加器、T = m·n·k 拍完成 `A · W`。計數器 `mm_c`；
    運算元以「依計數器值選擇」的多工器鏈 `tabChain` 取得（權重直接內嵌為常數）；
    每個輸出元素的第一項重置累加器，最後一項寫入輸出暫存器 `o_idx`。
  - `tabChain_eval` / `tabChain_eval'`：多工器鏈的求值。
  - `SeqInv`、`seq_comb`、`seq_step`、`seq_trace_inv`：每拍的不變量（計數器、部分和、已完成的輸出）與其保持。
  - `matmulSeq_refine`：對**任意** m、k、n（皆 > 0）與計數器寬度（T < 2^cw），第 T 拍之後輸出埠等於 `matmulData`。
  - `mmGraph`、`mmGraph_eval`：單層線性運算的張量圖，其參考語義等於 `matmulData`（任意 m、k、n）。
  - 範例 `mmSeq2`（2×2·2×2）與 `mmSeq2_refine`。
- Registry：`matmul_seq`；cosim 40/40、SVA、LEC PASS。

### 資源比較（2×2·2×2、8 位元）
| 模組 | 暫存器位元 | 乘法器 | 延遲 |
|---|---|---|---|
| `tmm2`（v3.1 完全展開） | 96 | 8 | 2 拍 |
| `matmul_seq`（本版） | 44 | 1 | 8 拍 |

### 與 roadmap3.x 規劃的差異
- 權重不經 `memReadE`（需要暫存器陣列），改為多工器鏈中的常數；A 的選擇同樣用多工器鏈，不需要位址運算。
- 未做「k 個 MAC 的 `listSched` 排程比較」；只記錄單 MAC 與完全展開兩個端點的資源。
- 證明是一般性的（任意 m、k、n），不是只對 `m = 1`（原規劃的備援）。

## [v3.4.0] — 量化 MLP 推論示範

### 新增
- `scripts/train_mlp.py`：自行產生合成資料（三類、四個 0..7 的整數特徵；不下載外部資料集），
  以 numpy 訓練 4 → 6（ReLU）→ 3 的 MLP，權重量化到 [-7, 7]，輸出 `MlpData.lean`。
  腳本會檢查最壞情況的中間值界（9181 < 32767），保證 16 位元模運算不溢位。
- `LeanEDA/HLS/Examples/Mlp.lean`：
  - `mlpGraph`：`relu(x·W1 + b1)·W2 + b2` 的張量圖。
  - `mlp_validate`、`mlp_checks`（`decide`）、`mlp_refine`（`tensorRTL_refine` 的實例）、`mlp_latency`（15 拍）。
  - `mlpReport` / `leaneda mlp`：在 90 筆測試資料上三方比對。
- Registry：`mlp`。

### 結果
- RTL 逐週期模擬的 logits 與參考語義 `eval` 相同：90/90。
- argmax 與 Python 端整數推論相同：90/90。
- 準確率：89/90（浮點模型 0.978，整數模型 0.989）。
- cosim 41/41、SVA OK；LEC 以 `equiv_simple` + `equiv_induct` 證明 2528 個對應點全部等價（0.41 秒）。
  原本 40 拍的有界 `sat -seq 40` 在這個規模上 10 分鐘內跑不完。

### 與 roadmap3.x 規劃的差異
- 資料集是合成的（避免外部下載），不是 MNIST 或 Iris。
- 使用完全展開的 `tensorRtl`，不是 v3.3 的時間多工版本：`matmulSeqRtl` 目前只支援單一 matmul，不支援整個圖。

## [v3.5.0] — 驗證擴展性

### 新增
- **無界 LEC**：`leaneda lec` 為每個案例多產生 `<name>.eq.ys`，內容是 yosys 的
  `equiv_make` → `equiv_simple -seq 2` → `equiv_induct -seq 2` → `equiv_status -assert`。
  這個流程依名稱對應訊號與暫存器，再以歸納證明對所有可達狀態等價，不受拍數限制。
  `scripts/lec.sh` 先跑這個流程（通過時印 `LEC PROVEN`）；失敗才退回原本 40 拍的有界 miter（印 `LEC PASS (bounded 40)`）。
  - 結果：39 個案例中 37 個得到無界證明，包括 2.x 只能做 12 拍有界檢查的 `fifo_n6`、`path4_skid`、`path4g_skid`，
    以及 v3.4 的 `mlp`（2528 個對應點，0.41 秒；原本的 40 拍 SAT 在 10 分鐘內跑不完）。
    `ring_gen`、`toggle_gen` 仍只有有界檢查。
  - 突變檢查：`lec.sh` 會把 `fifo_n6` 參考網表的一個 `&` 改成 `|`，equiv 流程必須回報失敗，以確認它不是空洞地通過。
- **任意位寬轉型**（Printer）：`hoistCasts` / `hoistModule` 把寬度不是 8/16/32/64 的 `zext`／`trunc`
  提升為 `var cast_k: logic<N>; assign cast_k = e;`，SV 指派的零擴充或截斷語義與 IR 一致；巢狀轉型由內而外處理。
  新範例 `cast_odd`（5、7、9、12、13、20 位元）通過 Veryl 建置、cosim 與無界 LEC。
- RFC-0001 重新評估（§8）：最大範例的向量產生 1.42 秒，未達 10 秒門檻，維持不改 `SigId`。

### 與 roadmap3.x 規劃的差異
- 原規劃是「由 Lean 精化證明的不變量產生 SVA，讓 `sat -tempinduct` 收斂」。實作時發現 yosys 的 `equiv_*` 流程以暫存器對應做歸納，
  直接就收斂，因此改用它，不產生 SVA 不變量。代價是這個流程依賴兩邊的暫存器名稱一致
  （本專案的兩個輸出器都從同一個 IR 取名，所以成立）。
