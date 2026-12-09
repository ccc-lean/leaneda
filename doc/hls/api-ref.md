# LeanEDA HLS — API 參考（自動產生）

由 `scripts/docgen.py` 從 `LeanEDA/HLS/*.lean` 的 docstring 產生；請勿手動編輯。
只列出有 docstring 的宣告；穩定性等級見 [API.md](API.md)。

## `LeanEDA.HLS.ArrayRead`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `arrRdChain` | 以位址運算式 `ad` 的讀出鏈（前 k 個字） |
| def | `memReadE` | 完整的 2^aw 字陣列讀出（位址為運算式 `ad`） |
| theorem | `memRdChain_eq_arr` | 既有讀出鏈是位址為 `addr` 訊號的特例 |
| theorem | `arrRdChain_eval` | 讀出鏈的求值：位址運算式的值為 a（< k 個字）時取字 a 的內容 |
| theorem | `memReadE_eval` | 完整讀出的求值：位址運算式的值為 a 時取字 a |
| def | `arrReadRTL` | 範例：4 字暫存器檔，寫入埠 (waddr, wdata, we)，讀出埠位址為運算式 `raddr xor 1`（非直接訊號） |

## `LeanEDA.HLS.AsyncReset`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `resetFold` | 所有暫存器寫入其 reset 值（與 `updateRegs C true` 相同的折疊） |
| def | `asyncView` | 非同步 reset 視圖：reset 為高且模組為非同步時，暫存器取 reset 值 |
| theorem | `resetFold_other` | 折疊不影響未出現於 regs 中的名稱 |
| theorem | `resetFold_get` | 名稱不重複時，折疊後每個暫存器讀出其 reset 值 |
| theorem | `async_view_reset` | 非同步 reset 視圖的正確性：reset 為高時所有暫存器讀出 reset 值 |
| theorem | `stepClock_reset_regs` | 時脈邊緣（reset 為高）後，暫存器全為 reset 值（同步與非同步模組皆然） |
| def | `cntNext` | 計數器次態：en 為真則加一 |
| def | `asyncCounterRTL` | 範例：非同步 reset 的 8 位元計數器（輸出為暫存器的組合讀出） |

## `LeanEDA.HLS.Basic`

| 種類 | 宣告 | 說明 |
|---|---|---|
| abbrev | `SigId` | 訊號識別碼（v0.1 使用字串；未來可改為 Nat 索引） |
| abbrev | `State` | 硬體狀態：訊號查表，未定義訊號為 `none`，使求值 total |
| inductive | `BinOp` | 二元運算 |
| inductive | `CombExpr` | 組合運算式：純函數運算，不碰時鐘邊緣 |
| structure | `RegDecl` | 暫存器宣告：reset 值、下一值運算式、選用致能條件 |
| structure | `CombAssign` | 組合賦值：`target = expr`，串列須為拓撲序（DAG） |
| structure | `ModuleInst` | 子模組實例（roadmap v0.2） |
| def | `setSig` | 狀態更新：`setSig st id v k` 在 `k = id` 時為 `some v`，否則沿用 `st k` |

## `LeanEDA.HLS.CDC`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `domOf` | 訊號的時鐘域（未列出者為 ""） |
| def | `isSyncStage` | 同步器第一級：單位元、次態為單一訊號的直接複製 |
| def | `combCrossOk` | 組合路徑不跨域：每個組合賦值讀取的訊號與目標同域 |
| def | `regCrossOk` | 暫存器跨域讀取只允許同步器第一級（單位元直接複製） |
| def | `cdcOk` | CDC 靜態規則 |
| def | `sync2` | 兩級同步器（單位元）：輸入 din → 暫存器 s1 → 暫存器 s2 → 輸出 dout |
| def | `badCombCross` | 反例：組合直通跨域（din 在 A，組合輸出在 B）被拒絕 |
| theorem | `sync2_delay` | 同步器的延遲：兩個時脈邊緣後，s2 等於第一個邊緣前的 din |

## `LeanEDA.HLS.CombStageRTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `combStageRtl` | 組合函數段的 RTL（無暫存器；`e` 只讀 in_d） |
| theorem | `combStageRtl_refine` | 精化（組合）：若 `e` 在輸入狀態下可求值（且只讀 in_d），則 `combStageRtl` 的組合階段成功， out_valid == in_valid，out_d == `evalExpr st e` |

## `LeanEDA.HLS.CompOrder`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `cStep` | 組成路徑的單步：(佇列, skid) ↦ (佇列', skid')，依握手相連 |
| def | `cOut` | 路徑的輸出（skid 本拍輸出：主槽有效且 out_ready） |
| def | `cAcc` | 路徑被接受的輸入（FIFO 的接受條件，out_ready = skid 的 in_ready） |
| def | `cRunState` | 連續執行 |
| def | `cAccSeq` | 連續執行：被接受輸入的串接 |
| def | `cOutSeq` | 連續執行：輸出的串接 |
| def | `skInv` | 不變式：skid 有效則主槽有效（skid 的良構性） |
| theorem | `comp_alg` | 純列表代數：組成不變式的單步核心 |
| theorem | `skid_decomp` | skid 的抽象佇列 = 本拍輸出 ++ 出列後剩餘 |
| theorem | `accept_eq_take` | 接受條件與佇列前綴一致：skid 接受的項目即佇列的出列前綴 |
| theorem | `comp_inv_step` | 單步的組成不變式：a = o ++ (skid 內容 ++ 佇列內容) |
| def | `skEmpty` | 空的 skid |
| theorem | `comp_inv_run` | 連續執行的組成不變式（對任意控制序列） |
| theorem | `comp_order` | 組成路徑的順序保持（roadmap §2.8 Q8）：從空狀態出發，任意控制序列下， 路徑輸出是被接受輸入序列的前綴，且路徑內容（skid 與 FIFO）是其後綴 |

## `LeanEDA.HLS.DSL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `cst` | 常數（位寬由 `BitVec` 值推導） |
| def | `var` | 具名訊號參考 |
| def | `muxE` | 條件選擇（cond 須為 1 bit 運算式，如 `eqE` / `ultE` 的結果） |
| def | `mulE` | 乘法（截斷語義：低位 w bit，見 `mul_sem`） |
| def | `shlE` | 邏輯左移（位移量為運算式） |
| def | `lshrE` | 邏輯右移（位移量為運算式） |
| def | `eqE` | 相等比較（結果 1 bit，可作為 `muxE` 條件） |
| def | `ultE` | 無號小於比較（結果 1 bit） |
| def | `zextE` | 零擴充至 `nw` bit |
| def | `truncE` | 截斷至 `nw` bit（數學語義：mod 2^nw） |
| theorem | `trunc_sem` | `truncE` 的數學語義：截斷 == mod 2^nw |
| theorem | `zext_sem` | `zextE` 的數學語義：零擴充不改變數值 |

## `LeanEDA.HLS.DSLOps`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `opsInc` | 以記號撰寫的 8 位元計數器（次態 = cnt + 1） |
| def | `ctrInc` | 同一計數器以建構子撰寫 |
| theorem | `opsInc_eq` | 記號版與建構子版逐欄相等（記號即縮寫） |
| def | `opsAcc` | 以記號撰寫的 8 位元累加器（acc ← acc + x，x 為輸入埠） |

## `LeanEDA.HLS.Examples.Alu`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `aluSpec` | ALU 數學規格：op 00=add, 01=sub, 10=and, 11=or |
| def | `alu8Y` | y = mux(op==0, a+b, mux(op==1, a-b, mux(op==2, a&b, a\|b)))，以 combinator 組出 |
| def | `alu8` | ALU 模組（純組合，無暫存器） |

## `LeanEDA.HLS.Examples.Counter`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `counter8` | 8-bit 帶致能遞增計數器 |
| theorem | `counter8_reset_eq` | `stepClock counter8 st true` 的具體結果：cnt 歸零（reset 優先） |
| theorem | `counter8_reset` | Reset 行為（doc/hls/spec.md §13 M1）：rst 一個週期後 cnt 必為 0#8 |
| theorem | `counter8_step_inc_eq` | `stepClock counter8 st false`（en 致能）的具體結果：cnt 遞增 |
| theorem | `counter8_step_inc` | 單步遞增行為（doc/hls/spec.md §13 M1） |
| def | `runEnabled` | 連續致能 n 個週期的執行（不含 reset） |
| theorem | `counter8_run_enabled` | 多步歸納（doc/hls/spec.md §13 M5）：致能 n 週期後 cnt = cur + ofNat 8 n |

## `LeanEDA.HLS.Examples.Fir`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `fir4Spec` | 數學規格：y = c0·x0 + c1·x1 + c2·x2 + c3·x3 |
| theorem | `fir4_refine` | 精化定理：IR 語義 == 數學規格（全輸入域，無需 case 分析） |
| def | `fir4DFG` | FIR 資料流圖：4 乘法（cycle 1）→ 2 加法（cycle 2）→ 1 加法（cycle 3） |
| def | `fir4Sched` | 依排程 lowering：cycle-1 乘積落暫存器，加法樹為組合輸出 |
| theorem | `fir4Sched_refine` | 排程精化定理（兩步，常數輸入）： - 第 1 拍後：stage-1 乘積落暫存器（mᵢ_r = cᵢ·xᵢ），y 為舊暫存器值的組合； - 第 2 拍後：y == 資料流語義 fir4Spec |

## `LeanEDA.HLS.Examples.Hierarchy`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `counter8Flat` | counter8 的扁平化結果（供對照） |
| def | `counter8Top` | counter8Top：wrapper 模組，en / cnt_out 直接連到子模組同名埠 |
| theorem | `counter8Top_sem` | 層級語義 == 扁平模組語義（扁平化結構相等的直接推論） |
| theorem | `top2_sem` | 巢狀層級語義 == 扁平模組語義 |
| def | `counter8TopUnconnected` | 負向 1：子模組輸入 `en` 未連線 → 扁平化後的 `u0_en` 未定義，必須被 checkModule 拒絕（精確錯誤見下） |
| def | `counter8TopCollide` | 負向 2：父層已存在 `u0_cnt`（與子模組內部暫存器前綴化後同名）→ 名稱衝突必須被偵測 |
| def | `u0inst` | counter8Top 的實例連線（與 counter8Top 相同） |
| theorem | `counter8Top_flat_correct` | counter8Top 經 flattenModule 扁平化後，單步語義與子模組 counter8 完全對應 （扁平成功 ⟺ 子模組成功，且結果在重新命名下一致） |

## `LeanEDA.HLS.Examples.LeanCipher`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `F` | 輪函數 F：模加 |
| def | `roundP` | 一輪 Feistel：(L, R) ↦ (R, L XOR F(R, k)) |
| def | `invRoundP` | 反輪：自逆構造 |
| def | `encrypt2` | 兩輪加密：先 k1 後 k2 |
| def | `decrypt2` | 兩輪解密：反序反輪（作用於密文 pair） |
| theorem | `invRound_round` | 可逆性（單輪）：解密 ∘ 加密 = 恆等 |
| theorem | `decrypt2_encrypt2` | 可逆性（兩輪）：decrypt2 ∘ encrypt2 = 恆等，對任意明文與金鑰成立 |
| def | `feistelRound` | 一輪加密的組合資料路徑：nl = r；nr = l XOR (r + k) |
| theorem | `feistelRTL_refine` | RTL 精化（定理鏈第 2 環）：`feistelRound` 的組合語義 == 數學規格 `roundP`， 對任意明文與金鑰成立 |

## `LeanEDA.HLS.Examples.Mlp`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `mlpGraph` | 4 → 6（ReLU）→ 3 的 MLP 張量圖 |
| theorem | `mlp_refine` | MLP 的 RTL 精化（`tensorRTL_refine` 的實例） |
| theorem | `mlp_latency` | 延遲：三個輸出都在第 15 拍排定 |
| def | `argmaxInt` | 有號 argmax（同分時取較小索引） |
| def | `evalLogits` | 參考語義的輸出 logits |
| def | `mlpRtl` | RTL 模組 |
| def | `rtlInit` | RTL 模擬的初始狀態：輸入埠綁定 x，暫存器與常數取 0（常數在第一拍組合階段即被綁定） |
| def | `runN` | 以 `stepClock` 跑 n 拍 |
| def | `rtlLogits` | RTL 在 16 拍後的輸出 logits（排程延遲 15 拍，輸出別名再晚一拍） |
| def | `mlpReport` | 測試集上的比對報告 |

## `LeanEDA.HLS.Examples.MlpData`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `w1` | 第一層權重（4×6，row-major） |
| def | `b1` | 第一層偏置（1×6） |
| def | `w2` | 第二層權重（6×3，row-major） |
| def | `b2` | 第二層偏置（1×3） |
| def | `testX` | 測試集特徵（每列 4 個 0..7 的整數） |
| def | `testY` | 測試集標籤 |
| def | `pyPred` | Python 端整數推論的預測（供交叉比對） |

## `LeanEDA.HLS.Examples.Registry`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `examples` | 內建範例（層級範例以扁平化結果為輸出目標） |
| def | `emitTarget` | 取得可輸出的目標（層級模組先扁平化） |
| def | `emitAllTo` | 同步範例輸出至 `dir`（含 Veryl.toml，reset_type = sync_high）；非同步範例輸出至 `dir ++ "_async"`（reset_type = async_high） |
| def | `checkAll` | 良構檢查全部範例；全過回傳 0，否則回傳 1 並印出錯誤 |
| def | `reportAll` | 印出全部範例的資源報告 |

## `LeanEDA.HLS.Examples.Scheduled`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `adderTreeSched` | 依排程 lowering：cycle 1 節點落暫存器，cycle 2 節點為組合輸出 |
| theorem | `adderTree_refine` | 排程精化（roadmap v0.5 §5.2）：常數輸入 a、b、c 下， - 第 1 拍後：管線暫存器 t1_r = a + b（cycle 1 節點的值）； - 第 2 拍後：輸出 y = (a + b) + c == 資料流語義，t1_r 維持 |

## `LeanEDA.HLS.Examples.WFTests`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `badLoop` | 負向 1：組合迴圈（a 讀取 a） |
| def | `badUndefined` | 負向 2：未定義訊號（讀取不存在的 x） |
| def | `badDouble` | 負向 3：雙重驅動（同一組合目標賦值兩次） |
| def | `badWidth` | 負向 4：暫存器位寬不符（nextExpr 為 4 bit，暫存器為 8 bit） |
| def | `badTarget` | 負向 5：組合目標與輸入埠同名 |
| def | `badMuxCond` | 負向 6（v1.2.2）：mux 條件式含 mux（先前漏檢，會輸出 `<nested-mux>`） |

## `LeanEDA.HLS.Fifo2RTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `bnot` | 1-bit 邏輯非（以 xor 1 實現） |
| def | `band` | 1-bit 邏輯與 |
| def | `bor` | 1-bit 邏輯或 |
| def | `fifo2Rtl` | 深度 2 FIFO 的 RTL 實現（寬度 w） |
| def | `fifo2Rtl8` | 具體 8-bit 實例 |
| def | `fifo2Witness` | 單步後的期望狀態（以 setSig 鏈表示：組合輸出 → 四個暫存器） |
| theorem | `fifo2Rtl_refine` | 精化定理（roadmap §2.7 P0-2）：`fifo2Rtl` 的單步存在，且四個暫存器 == `fifo2Step` 的對應欄位 |

## `LeanEDA.HLS.Fifo4RTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `popE` | 出列條件 |
| def | `bvE` | 第 i 槽出列後的有效位（非 mux：僅 and/or/xor 運算） |
| def | `bdE` | 第 i 槽出列後的資料（mux 僅出現在分支位置） |
| def | `acceptE` | 入列條件：in_valid 且出列後第 3 槽為空 |
| def | `pushE` | 第 i 槽的寫入條件：接受，且出列後第 i 槽為空、第 i-1 槽為滿（或 i = 0） |
| def | `fvReg` | 第 i 槽的有效位暫存器 |
| def | `fdReg` | 第 i 槽的資料暫存器 |
| def | `fifo4Rtl` | 深度 4 FIFO 的 RTL（寬度 w） |
| def | `FRel` | 狀態對應：fv_i ⇔ i < \|q\|；fd_j == q[j]（j < \|q\|）；所有資料槽皆有定義（空槽的值任意） |
| theorem | `step_regs_get` | 單步的暫存器部分：若各暫存器的下一值皆成功，則單步成功，且各暫存器寫入其下一值 |
| theorem | `nextRegVal_width` | 無致能的暫存器：下一值寬度與暫存器一致（寬度檢查通過時） |
| theorem | `comb_fifo4` | 組合階段：輸出只寫 in_ready / out_valid / out_d，其餘訊號保持 |
| theorem | `fifo4_names_nodup` | 暫存器名稱互異 |
| theorem | `fifo4Rtl_refine` | 精化定理（roadmap §2.8 Q6）：狀態對應 `FRel st q`（\|q\| ≤ 4）時，單步 RTL 存在，且結果對應 `fifoNStep 4 .. |

## `LeanEDA.HLS.FifoOrder`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `fifoNOut` | 本拍輸出的元素（至多一個：佇列頭，且非空與 outReady） |
| def | `fifoNAccepted` | 本拍被接受的輸入（與 `fifoNStep` 的條件一致：出列後仍有空間） |
| theorem | `fifoNStep_decomp` | `fifoNStep` 的分解：先出列（drop 輸出長度），再條件入列 |
| theorem | `fifoN_empty_no_pop` | 空佇列不輸出 |
| theorem | `fifoN_inv_step` | 單步不變式：`a = o ++ q` 保持（a：被接受的輸入序列；o：已輸出；q：佇列） |
| def | `fifoNSteps` | 一串控制輸入（inValid, din, outReady）逐拍作用於佇列 |
| def | `fifoNAcc` | 逐拍被接受的輸入（依序串接） |
| def | `fifoNOutSeq` | 逐拍輸出（依序串接） |
| theorem | `fifoN_inv_run` | 組合不變式：被接受序列 == 已輸出 ++ 佇列內容（對任意控制序列成立） |
| theorem | `fifoN_order` | FIFO 順序保持（roadmap §3.1）：任意控制序列下，輸出序列是被接受的輸入序列的前綴， 佇列內容是其後綴 |
| theorem | `fifoN_no_pop_when_empty` | 空佇列在任意控制序列前的首拍不輸出（與 fifoNOut 的定義一致） |
| def | `fifo2Abs` | Fifo2 的抽象（佇列內容） |
| theorem | `fifo2_abs_step` | 單步一致性（前提：不變式 r1v → r0v，即第二槽非空時第一槽必非空） |
| theorem | `fifo2_inv_step` | 不變式保持：r1v → r0v 在單步後仍成立 |

## `LeanEDA.HLS.FixedPoint`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `fixAddE` | 同格式定點加法（捲繞） |
| def | `fixMulE` | 定點乘法：精確乘積截去 f 個小數位後截斷為 wo 位 |
| theorem | `fixAdd_eval` | 加法的求值：兩運算元寬度皆為 w 時，結果為 (a + b) mod 2^w |
| theorem | `fixMul_eval` | 乘法的求值（Nat 語義）：結果 = ((x.toNat · y.toNat) / 2^f) mod 2^wo |
| def | `fixMulRtl` | Q4.4 定點乘法（組合）：out = (a · b) >> 4，截斷為 8 位元 |
| def | `fixAddRtl` | Q4.4 定點加法（組合，捲繞） |

## `LeanEDA.HLS.Fsm`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `condHolds` | 條件成立判定：條件運算式求值為 1#1 |
| structure | `FsmDecl` | FSM 宣告：`trans s` 為狀態 `s` 的轉移表 `(條件, 次狀態)` 串列 |
| def | `fsmPick` | FSM 單步轉移 |
| def | `fsmStep` | FSM 單步轉移 |
| theorem | `fsmPick_bound` | 可達性：若所有轉移目標 < K，且現狀態 < K，則次狀態 < K |
| theorem | `fsmStep_bound` | 可達性：若所有轉移目標 < numStates，則從合法狀態出發永遠停在合法狀態 |
| def | `toggleFsm` | idle(0) --start--> run(1) --stop--> idle(0) |
| def | `chainE` | 轉移鏈：依序 mux，未命中則保持 `cur`（編碼為 sw bit） |
| def | `dispatchE` | 狀態分派：依狀態編號 n-1 … 0 逐一比對狀態暫存器 `s`，命中者取其轉移鏈 |
| def | `fsmToRtl` | 通用 FSM lowering：單一狀態暫存器 `s`（sw bit，reset = 0）， 次狀態 = `dispatchE f sw f.numStates` |
| theorem | `ofNat_beq_iff` | 兩個編碼相等 ⟺ 編號相等（編號 < 2^sw） |
| theorem | `chainE_eval` | 條件鏈求值：命中第一個為真的條件，否則為 `cur`（與 `fsmPick` 一致） |
| theorem | `eqS_eval` | `s` 暫存器與編碼常數的相等比較：求值為 1 bit（相等 1#1、不等 0#1） |
| theorem | `dispatchE_eval` | 分派正確性：狀態 `cur`（< n）命中其轉移鏈，結果等於 `fsmStep f cur st` |
| theorem | `fsmToRtl_refine` | 通用 FSM lowering 精化定理（roadmap v1.3.0）： 單步 `stepClock` 寫入的狀態暫存器 == `fsmStep f cur st` 的 sw bit 編碼 |
| def | `toggleGen` | toggle 經通用 lowering（1-bit 狀態；無 run 輸出，見 roadmap1.x §2.5.3 偏差說明） |
| theorem | `toggle_wf` | toggle 的 wf 前提由輸入為 1 bit 給出 |
| theorem | `toggleGen_refine` | toggle 通用 lowering 的精化：下一狀態 == fsmStep（編碼形式） |
| def | `ringFsm` | 三狀態環 idle→a→b→idle，於 go 為真時前進 |
| def | `fsmSucc` | 一步可達的後繼（含保持自身，因為條件可能皆不成立） |
| def | `fsmClosed` | R 對後繼封閉 |
| def | `fsmExpand` | 擴張一次：R ∪ succ(R)（去重） |
| def | `fsmReach` | 從重置狀態 0 出發，擴張 k 次得到的候選可達集 |
| def | `unreachableStates` | 編號範圍內不在候選可達集中的狀態（死碼候選） |
| theorem | `fsmPick_mem` | 條件鏈的輸出一定是 cur 或某個轉移目標 |
| theorem | `fsmStep_mem_succ` | 單步後繼一定落在 fsmSucc 之中 |
| theorem | `fsmReach_invariant` | 可達性不變式：若 R 封閉且 cur ∈ R，則任一單步後狀態仍在 R 內 |
| def | `deadFsm` | 含死碼的 FSM：狀態 2 無任何入邊 |
| def | `fsmTrace` | FSM 軌跡：第 t 週期開始時的狀態編號；每週期輸入為 `inp t` |
| def | `fsmRegTrace` | RTL 逐週期語義：第 t 週期的 `s` 暫存器值 |
| theorem | `fsmToRtl_trace` | 多步精化（roadmap v1.3.2）：在前提下，RTL 每週期的暫存器值與 FSM 軌跡一致， 且 FSM 狀態始終合法 |
| def | `fsmToRtlOut` | 帶組合輸出的通用 lowering：`outs` 為組合賦值（Moore：只讀 `s`；Mealy：亦可讀輸入） |
| theorem | `evalExpr_congr` | 表達式只依賴於 st1、st2 的讀取訊號；若兩者在這些訊號上一致，求值相同 |
| theorem | `evalCombList_other` | 組合賦值串列執行後，未被任何賦值目標的訊號保持不變 |
| theorem | `fsmPick_congr` | FSM 轉移選取只依賴於條件的求值 |
| theorem | `fsmToRtlOut_refine` | Moore / Mealy 單步精化（roadmap v1.3.3）：組合輸出不寫 `s`，且不影響轉移條件（hdisj）， 則 `fsmToRtlOut` 的單步寫入 `s` == `fsmStep f cur st` |
| def | `toggleRTL` | toggle 的 Veryl 模組（API 名稱與埠保持不變；`run` 為 `s` 的 Moore 輸出） |
| theorem | `ofNat_one_eq_ofBool` | `ofNat 1 x == ofBool (x = 1)`（x < 2） |
| theorem | `toggle_outs_disj` | toggle 的 wf 前提（輸入 start / stop 為 1 bit） |
| theorem | `toggleRTL_refine` | toggleRTL 精化定理（roadmap v0.6，v1.3.3 改由通用定理證明）： 陳述與 v0.6 相同 |

## `LeanEDA.HLS.FsmHandshake`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `fsmBuf` | 兩狀態握手控制器的轉移（空 / 滿） |
| def | `fbSReg` | 狀態暫存器 `s`（通用 FSM lowering 的分派式） |
| def | `fbDatReg` | 資料暫存器 `dat`：in_ready 時載入 in_d |
| def | `fsmBufRtl` | FSM 控制的握手資料路徑 |
| theorem | `fsmBuf_hasExit` | 靜態死結檢查：每個狀態皆有出邊（語法層） |
| theorem | `fsmBuf_no_unreachable` | 靜態可達性：自重置狀態 0 出發，所有狀態皆可達（無死碼） |
| theorem | `fsmBuf_closed` | 不變式：候選可達集封閉 |
| theorem | `comb_fsmBuf` | 組合階段的存在性與保持（輸出只寫 in_ready / out_valid / out_d） |
| theorem | `fbS_next` | 狀態暫存器的下一值（通用 FSM lowering）：== fsmStep |
| theorem | `fbDat_next` | 資料暫存器的下一值：就緒（空，或 out_ready）時載入 in_d，否則保持 |
| theorem | `fsmBufRtl_refine` | FSM 控制的握手資料路徑的精化（roadmap §2.8 Q7）：單步 RTL 的狀態暫存器 == `fsmStep fsmBuf`， 資料暫存器 == 握手語義（就緒時載入 in_d） |
| theorem | `fsmBuf_matches_regStage` | 與 regStageStep 的對應：valid 為「狀態 == 滿」，資料依就緒載入（以語義模型逐條比對） |

## `LeanEDA.HLS.GenFifoRTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `fvAt` | 第 i 槽有效位（i ≥ n 時為常數 0） |
| def | `fdAt` | 第 i 槽資料（i ≥ n 時為常數 0） |
| def | `popG` | 出列 = 頭槽有效 ∧ out_ready |
| def | `bvG` | 出列後第 i 槽有效 |
| def | `bdG` | 出列後第 i 槽資料 |
| def | `accG` | 接受 = in_valid ∧ 出列後末槽空 |
| def | `prevG` | 第 i 槽的前一槽條件（第 0 槽恆真） |
| def | `pushG` | 第 i 槽寫入條件 |
| def | `fifoNRtl` | 深度 n 的 FIFO RTL（寬度 w） |
| def | `GF` | 狀態對應（通用 n）：槽有效位、資料（有效槽）與控制輸入 |
| theorem | `band_one` | 與常數 1 的 and 為恆等 |
| theorem | `bnot1` | 1-bit 反相（xor 1） |
| def | `popB` | 出列條件（與 `fifoNStep` 一致） |
| def | `mOf` | 出列後佔用槽數 m |
| theorem | `bool_bv_id` | 出列後佔用：bv_i ⟺ i < m |
| def | `accS` | 接受條件（出列後仍有空間）的 Bool 形式 |
| def | `prevS` | 第 i 槽寫入條件的 Bool 形式（前一槽條件：第 0 槽恆真） |
| theorem | `fifo_shape` | `fifoNStep` 的列表形式：出列後的尾段，接上被接受的輸入 |
| theorem | `fifo_len` | 長度：`\|q'\| = 佔用槽數 m + 接受位 |
| theorem | `fv_next_eq` | 第 j 槽有效位的次態（Bool 形式）等於 \|q'\| > j |
| theorem | `mux1_val` | 條件為已知 1 位元布林值時，mux 求值等於選定的分支 |
| theorem | `data_val` | 資料槽次態：\|q'\| > j 時等於 q' 的第 j 項 |
| theorem | `nv_eq` | 次態求值（無致能）：求值結果寬度相符時，`nextRegVal` 即為該值 |
| theorem | `len_le` | 佔用長度上界：\|q'\| ≤ n |
| def | `GFS` | 輸出端的狀態對應（與 `GF` 的前三項相同，不含輸入） |
| theorem | `gfifo_refine` | 通用深度 FIFO 的精化（roadmap2.x C2）：狀態對應 `GF`（且 \|q\| ≤ n，1 ≤ n）時， 單步 RTL 存在，且結果對應 `fifoNStep n` 的佇列（有效位與資料） |

## `LeanEDA.HLS.Handshake`

| 種類 | 宣告 | 說明 |
|---|---|---|
| abbrev | `FifoN` | FIFO 佇列語義：List，頭在前 |
| def | `fifoNStep` | 單步：頭部 fire（非空且 outReady）時出列；尾部有空間時入列 |
| def | `fifoNOutValid` | 輸出 valid = 佇列非空 |
| def | `fifoNInReady` | 輸入 ready：尾端有空間，或本週期頭部輸出騰出空間 |
| theorem | `fifoN_capacity` | 容量不變式：佇列長度永不超過 cap |
| theorem | `fifoN_stable` | 穩定性：停頓（非空且 !outReady）時 out_valid 不變 |
| theorem | `fifoN_backpressure` | 滿時背壓：長度達 cap 且不 fire 時 in_ready 為假 |
| structure | `Skid` | Skid buffer 狀態：主暫存器 + 側暫存器 |
| def | `skidInReady` | 輸入 ready：僅取決於 skid 暫存器——**不依賴 out_ready**（無組合路徑穿越） |
| def | `skidStep` | 單步 |
| def | `skidOutValid` | 輸出 valid = 主暫存器 valid |
| theorem | `skid_stable` | 穩定性：停頓時 out_valid 不變 |
| def | `combStage` | 組合函數段：valid 直通、資料經 f（零延遲，無暫存器） |
| theorem | `combStage_refine` | 精化：組合段輸出 == f 輸入（定義即引理） |
| def | `fsmHasExit` | 語法出口檢查：每個狀態至少有一條指向「其他狀態」的轉移 |

## `LeanEDA.HLS.Helpers`

| 種類 | 宣告 | 說明 |
|---|---|---|
| abbrev | `var'` | 訊號參考 |
| def | `regChain` | n 級暫存器鏈：第 0 級取 `src`，第 k 級取第 k-1 級；名稱 `base_k` |
| def | `vrPorts` | 「valid / ready / data」一組埠 |
| def | `delayLineRTL` | 範例：3 級延遲線（輸入 x，輸出 y = x 延遲 3 拍） |
| theorem | `regChain_length` | `regChain` 產生恰 n 個暫存器 |

## `LeanEDA.HLS.Hierarchy`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `connLookup` | 連線查詢：子模組埠名 → 父層訊號名 |
| def | `renameSig` | 訊號重新命名：有連線用父層訊號名，否則加 `instName_` 前綴 |
| def | `prefixExpr` | 以連線表 + 前綴改寫運算式中的訊號參考 |
| def | `addInst` | 把（扁平的）子模組內容併入父模組（子模組邏輯在前，利於拓撲序） |
| def | `findModule` | 依名稱查找模組庫 |
| def | `flattenModule` | 扁平化：依模組庫內聯所有（扁平的）子模組 |
| def | `stepClockH` | 層級模組的單步語義：扁平化後套用 `stepClock` |
| def | `flattenDeep` | 深度扁平化：`fuel` 限制子模組遞迴深度 |
| def | `stepClockHD` | 深度層級語義：深度扁平化後套用 `stepClock` |

## `LeanEDA.HLS.HierarchyCorr`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `cstOf` | 子模組視角的狀態：子訊號 s 取扁平狀態中 renameSig 後的值 |
| def | `Rel` | 扁平狀態 F 與子模組狀態 C 的對應 |
| def | `renA` | 組合賦值的重新命名（與 `addInst` 相同的映射） |
| def | `renReg` | 單一暫存器的重新命名（與 `addInst` 相同的映射） |
| def | `renR` | 暫存器串列的重新命名 |
| theorem | `evalExpr_prefix` | 運算式在對應狀態下求值相同 |
| theorem | `rel_setSig` | 單射下，setSig 保持對應 |
| theorem | `evalCombList_fwd` | 組合賦值串列：扁平端成功 ⟹ 子模組端成功，且結果對應（正向） |
| theorem | `evalCombList_bwd` | 組合賦值串列：子模組端成功 ⟹ 扁平端成功（反向） |
| theorem | `nextRegVal_ren` | 下一值的對應：扁平 nextRegVal == 子模組 nextRegVal |
| theorem | `updateRegs_fwd` | 暫存器更新（正向）：扁平成功 ⟹ 子模組成功，且結果對應 |
| theorem | `updateRegs_bwd` | 暫存器更新（反向）：子模組成功 ⟹ 扁平成功，且結果對應 |
| theorem | `addInst_stepClock_iff` | 扁平化保持單步語義（roadmap §2.7 P0-1b） |
| theorem | `flattenModule_single` | 單一實例的包裝模組經 flattenModule 等於 addInst（子模組為扁平、且父層只含該實例） |

## `LeanEDA.HLS.IRVerilog`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `vDecl` | 寬度標註 |
| def | `vExpr` | 運算式降階：回傳（引用名稱或字面值，下一個節點編號，產生的行） |
| def | `vPort` | 埠宣告（Verilog） |
| def | `refVerilog` | 參考 Verilog：模組名 `m.name ++ "_ref"`，埠順序 clk, rst, 使用者埠 |

## `LeanEDA.HLS.ListSched`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `occ` | 某拍已佔用的運算數 |
| def | `findSlot` | 自 c 起（至多 fuel 次）尋找第一個有空位（occ < k）的 cycle；找不到則回傳最後搜尋的 cycle |
| def | `listSchedAux` | 列表排程（依序放置各節點） |
| def | `listSched` | 資料流圖的列表排程 |
| theorem | `findSlot_spec` | 搜尋的正確性：若搜尋範圍內存在空位，則回傳的 cycle 有空位且不早於起點 |
| theorem | `exists_free` | 鴿籠原理：k ≥ 1 時，自任一起點起、長度 \|placed\|+1 的範圍內必有空位 |
| theorem | `listSchedAux_occ` | 放置不破壞「每拍至多 k 個」：若放置前 occ ≤ k 且所選 cycle 的 occ < k，則放置後仍 ≤ k |
| theorem | `ne_target_of_not_mem` | 不在目標集合中的名稱，對集合中的每個節點都不是其目標 |
| theorem | `listSchedAux_stable` | 後續節點不改寫 x 的排程：x 不是 L 中任何節點的目標時，放置 L 不改變 x 的 cycle |
| theorem | `listSchedAux_good` | 依賴正確性（歸納於節點串列）：拓撲唯一時，每個節點的 cycle 嚴格大於其兩個依賴 |
| theorem | `listSched_valid` | 列表排程的依賴與拓撲正確性：拓撲唯一時，`validSchedule` 成立 |
| theorem | `listSched_capacity` | 資源正確性：每拍的運算數至多為 k |
| theorem | `findSlot_ge` | 搜尋只向後進行：回傳值不小於起點（與空位是否存在無關） |
| theorem | `asapAux_le_listSchedAux` | 列表排程的 cycle 不早於 ASAP 排程（資源只會延後） |
| theorem | `asap_le_listSched` | ASAP 排程是列表排程的下界（逐節點） |
| theorem | `occ_le_length` | 占用數不超過已放置的運算數 |
| theorem | `findSlot_first` | 起點已有空位時，搜尋回傳起點 |
| theorem | `listSchedAux_eq_asapAux` | 資源不受限（k 大於已放置與待放置的總數）時，列表排程與 ASAP 排程的展開相同 |
| theorem | `listSched_eq_asap` | 資源不受限時，列表排程即 ASAP 排程 |

## `LeanEDA.HLS.Loop`

| 種類 | 宣告 | 說明 |
|---|---|---|
| structure | `LoopState` | 迴圈狀態：累積值、計數、完成旗標 |
| def | `loopStep` | 單步：未完成且 cnt < total 時執行 body 並計數；cnt 達標時標記完成 |
| def | `loopFold` | n 步執行 |
| def | `iterate` | body 迭代 n 次 |
| theorem | `iterate_comm` | 迭代交換引理：bodyⁿ(body a) == body(bodyⁿ(a)) |
| theorem | `loopFold_gen` | 執行定理：初值 `a`、計數 `k`（done == decide (k = total)）下， m 步（k + m ≤ total）後 acc == body 迭代 m 次、cnt == k + m、 done == decide (k + m = total) |
| theorem | `loopFold_run` | 執行定理（頂層形式）：初值 `init`、0 < total 下，n 步（n ≤ total）後 acc == body 迭代 n 次、cnt == n、done == decide (n = total) |
| theorem | `ofNat_succ` | 計數器遞增恆等式：ofNat w n + 1 == ofNat w (n + 1) |
| def | `loopAccRTL` | 累加器迴圈（acc += x）的 RTL 實現：`total` 為編譯期常數、 `cw` 為計數器位寬（需 2^cw > total） |
| theorem | `loopAccRTL_refine` | Lowering 單步精化：`loopAccRTL` 的單步行為 == `loopStep`（body = acc + x）， 在「未完成且 cnt < total」的工作狀態下成立（以 BitVec ult 比較表示） |
| def | `loopBodyRTL` | 迴圈 RTL，累積器的下一值為任意組合運算式 `body`（讀 acc_r、x） |
| theorem | `loopAccRTL_regs_eq` | 累加器迴圈是泛用 body 的特例（body = acc_r + x）：暫存器定義式相同 |
| theorem | `loopBodyRTL_refine` | 泛用 body 的單步精化：若 body 只讀 acc_r / x，且其值為語義函數 `f acc x`， 則單步後 acc_r == `f acc x`，cnt 與 done 的行為同 `loopAccRTL_refine` |

## `LeanEDA.HLS.MatmulSeq`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `tabChain` | 依計數器值選擇：計數器（運算式 c）等於 t 時取 `f t`（t < T） |
| def | `aName` | 輸入 A 的元素名稱 |
| def | `oName` | 輸出暫存器名稱 |
| def | `yName` | 輸出埠名稱 |
| def | `aIdx` | 第 t 拍讀取的 A 元素索引：i·k + l |
| def | `wIdx` | 第 t 拍讀取的權重索引：l·n + j |
| def | `mmCReg` | 計數器：0 數到 T 後停止 |
| def | `mmAccReg` | 累加器：計數未滿 T 時每拍寫入 `mm_s` |
| def | `mmOReg` | 輸出暫存器 idx：只在 t = idx·k + k − 1 時寫入 `mm_s` |
| def | `matmulSeqRtl` | 時間多工矩陣乘的 RTL |
| def | `tsel` | 選擇的步：t < T 時為 t，否則為 0（鏈的預設分支） |
| def | `mAt` | A 的第 (idx, l) 項：A[i·k + l]（i = idx / n） |
| def | `wAt` | 權重的第 (idx, l) 項：W[l·n + j]（j = idx % n） |
| def | `partialS` | 輸出元素 idx 的前 r 項部分和 |
| structure | `SeqInv` | 時間多工矩陣乘在第 t 拍開始時的不變量 |
| def | `seqComb7` | 第 t 拍的組合階段（前 7 條指定）結束後的狀態 |
| def | `seqTrace` | 時間多工矩陣乘的逐週期軌跡（無 reset） |
| theorem | `matmulData_getD` | 矩陣乘資料的第 idx 個元素就是部分和走完 k 項 |
| theorem | `matmulSeq_refine` | 時間多工矩陣乘的精化定理（roadmap3.x v3.3.0） |
| def | `mmGraph` | 單層線性運算的張量圖：`x · W`（x 為 m×k 輸入、W 為 k×n 常數） |
| theorem | `mmGraph_eval` | `mmGraph` 的參考語義就是 `matmulData`（任意 m、k、n） |
| def | `mmSeq2` | 2×2 · 2×2（權重 [[1,2],[3,4]]），8 位元資料、4 位元計數器（T = 8） |
| theorem | `mmSeq2_refine` | `mmSeq2` 的精化：第 8 拍之後輸出等於 `x · W` |

## `LeanEDA.HLS.MemRegs`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `mName` | 第 i 字的暫存器名稱 |
| def | `memRdChain` | 讀出鏈：`k` 個字（字 0 … k-1）的 mux；地址 = 字號時取該字，其餘取字 0 |
| theorem | `muxE_eval` | 多工運算式的求值（條件 → 分支） |
| theorem | `beq_ofNat_iff` | 地址位址比對：`a == ofNat k` 當且僅當 `a.toNat = k`（k < 2^aw） |
| theorem | `memRdChain_eval` | 讀出鏈的求值：地址 a（< k 個字）時取字 a 的內容 |
| theorem | `mName_ne_rdata` | 字暫存器名稱不為 `rdata` |
| def | `memRegsRTL` | 小深度記憶體的暫存器陣列 RTL（2^aw 個字，寬度 dw） |
| theorem | `memRegsRTL_refine` | 精化定理（roadmap §2.8 Q1）：狀態對應語義內容 `ms` 時，單步 RTL 的 `rdata` == `memRead ms a`， 且下一狀態的字 i == 寫入後內容（僅在 we 時寫入） |
| def | `memRegs4x8` | 具體實例：4 字 × 8 bit |

## `LeanEDA.HLS.MemSim`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `memSPPorts` | 單埠記憶體的埠（順序同 emitMemSP：addr, wdata, we → rdata） |
| def | `memDPPorts` | 雙埠記憶體的埠（順序同 emitMemDP：waddr, wdata, we, raddr → rdata） |
| def | `spStim` | 單埠刺激：前 2^aw 週期依序寫入位址 t；之後確定性隨機 |
| def | `simSPAux` | 單埠語義模擬：每列 = [addr, wdata, we, rdata]（順序同埠宣告；rdata 為邊緣前讀出） |
| def | `simSP` | 單埠模擬（初始內容全 0） |
| def | `dpStim` | 雙埠刺激：前 2^aw 週期依序寫入位址 t 並讀取 t；之後確定性隨機，約 1/2 週期讀寫同位址（衝突） |
| def | `simDPAux` | 雙埠語義模擬：每列 = [waddr, wdata, we, raddr, rdata]（順序同埠宣告；write-first） |
| def | `simDP` | 雙埠模擬（初始內容全 0） |

## `LeanEDA.HLS.Memory`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `MemContents` | 記憶體內容：位址 → 資料 |
| def | `memWrite` | 同步寫入：指定位址更新為 d，其餘不變 |
| def | `memRead` | 讀取 |
| theorem | `memWrite_read` | 寫後讀一致：寫入後同位址讀出即為寫入值 |
| theorem | `memWrite_ne` | 寫入不影響其他位址 |
| def | `emitMemSP` | 單埠同步記憶體的 Veryl lowering（`always_ff (clk)` 無 reset，記憶體陣列） |
| def | `memDPStep` | 雙埠記憶體一步：寫埠（`we` / `pa` / `pd`）+ 讀埠（`pb`） |
| theorem | `memDP_noConflict` | 無衝突時讀出舊內容 |
| theorem | `memDP_conflict` | 衝突時 write-first：讀出寫入值 |
| theorem | `memDP_write_read` | 寫埠仍具寫後讀一致（讀埠位址 == 寫埠位址） |
| def | `emitMemDP` | 雙埠記憶體 Veryl lowering：寫埠（we/waddr/wdata）+ 讀埠（raddr/rdata）， write-first 衝突語義（讀位址 == 寫位址且 we 時讀出寫入值） |

## `LeanEDA.HLS.MicroArch`

| 種類 | 宣告 | 說明 |
|---|---|---|
| structure | `RegStage` | 暫存器級狀態：持有的 valid 與 payload |
| def | `regStageStep` | 單步轉移：`in_ready = !s.v \|\| outReady` 時載入新值（`v := inValid`，無效則為空）；否則保持 |
| def | `regOutValid` | 輸出 valid |
| def | `regInReady` | 輸入 ready：暫存器空，或本週期即將被取走 |
| theorem | `regStage_stable` | 穩定性：上游無新資料且下游未取走時，狀態完全不變 |
| theorem | `regStage_backpressure` | 背壓：停頓時 in_ready 為假 |
| theorem | `regStage_accept_empty` | 空暫存器接受輸入（v1.4.3 回歸：先前版本此情形不載入） |
| structure | `Fifo2` | FIFO 狀態：頭 / 尾兩個 slot |
| def | `fifo2Step` | 深度 2 FIFO 單步轉移 |
| def | `fifo2OutValid` | FIFO 輸出 valid = 頭 slot 有效 |
| def | `fifo2InReady` | FIFO 輸入 ready：尾 slot 有空位，或本週期頭部輸出騰出空間 |
| theorem | `fifo2_stable` | 穩定性：停頓時 out_valid 不變 |
| theorem | `fifo2_no_accept` | 不溢位：not in_ready 時（無輸出 fire），整個狀態不變（資料不被接受） |
| theorem | `fifo2_backpressure` | 滿時背壓：r1v 佔用且不 fire 時 in_ready 為假 |
| structure | `Pipe3` | 三級管線狀態 |
| def | `initPipe3` | 全空管線 |
| def | `pipe3Step` | 無背壓單步：每級 fire（下游 ready 恆真），一拍內逐級前移； 轉發後該級清空（資料不重複持有） |
| def | `pipe3Fold` | 多步執行（fold） |
| theorem | `pipe3_idle_stay` | 空閒保持：全空管線在任意多拍無效輸入下維持全空 |
| theorem | `pipe3_latency` | 3-cycle latency：空管線餵入一個 valid 資料，經 2 拍無效輸入後， s3 恰好輸出 (true, d)（第 3 拍） |
| def | `regStageRTL` | 暫存器級的 RTL IR 實現（generic 位寬 w） |
| def | `regStage8` | 具體 8-bit 實例，供輸出驗證 |
| theorem | `regStageRTL_refine` | Lowering 精化定理（roadmap v0.4）： `regStageRTL` 的 RTL 單步行為 == 微架構語義 `regStageStep`，對任意輸入成立 |

## `LeanEDA.HLS.Param`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `aluMux` | ALU 的 BitVec 直接實現（與 IR mux 樹同構） |
| theorem | `aluMux_eq_spec` | ALU 等價性由 bv_decide 自動判定，無需手工 case 分析 |
| theorem | `alu8_refine_bv` | 全鏈路：evalExpr（IR 語義）== aluMux（BitVec 直接實現） |
| def | `counterOf` | 位寬 w 的致能計數器（counter8 的參數化版本） |
| theorem | `counterOf_reset_eq` | 參數化 reset 定理：對任意位寬 w，reset 一拍後 cnt = 0#w |
| theorem | `counterOf_step_inc_eq` | 參數化遞增定理：對任意位寬 w，致能時 cnt' = cnt + 1#w |
| def | `pipeNStep` | N 級無背壓管線單步（`List (RegStage w)`，頭級最靠近輸入） |
| def | `pipeNFold` | N 級管線多步執行 |
| theorem | `pipeNStep_idle` | 單步空閒保持（對 din 任意：無效輸入不會讓任何級變 valid） |
| theorem | `pipeN_idle` | 參數化空閒保持定理：全空 N 級管線在任意多拍無效輸入下維持全空 |

## `LeanEDA.HLS.PathRTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `renameE` | 運算式的訊號更名 |
| def | `renameReg` | 單一暫存器（無致能）的更名 |
| def | `σF` | FIFO 的更名：out_ready ↦ rdy_f |
| def | `σS` | skid 的更名：in_valid ↦ v_s、in_d ↦ d_s |
| theorem | `evalExpr_rename` | 更名保持求值：在更名後的狀態上求值 == 在原狀態上以 σ 讀取 |
| def | `pathComb` | 路徑的組合（rdy_f、v_s、d_s 先於使用它們的 in_ready） |
| def | `pathRtl` | 組成路徑的 RTL（寬度 w）：FIFO4 的暫存器（更名）、skid 的暫存器（更名） |
| theorem | `updateRegs_each_some` | 更新成功 ⇒ 每個暫存器的次態皆成功 |
| theorem | `stepClock_regs_value` | 單步成功 ⇒ 各暫存器寫入其組合階段下的次態 |
| theorem | `nextRegVal_congr` | 次態只依賴 nextExpr 讀取的訊號（無致能） |
| theorem | `nextRegVal_rename` | 更名後的暫存器次態 == 在更名後狀態上的次態 |
| def | `isCombName` | 訊號是否為組合輸出（in_ready / out_valid / out_d） |
| def | `avoidsComb` | 運算式不讀取任何組合輸出名稱 |
| theorem | `evalExpr_avoids` | 不讀組合輸出的運算式，在兩個於非組合名稱上一致的狀態上求值相同 |

## `LeanEDA.HLS.PathRefine`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `pathRtlG` | 組成路徑（通用 FIFO 暫存器版） |
| def | `RP` | 可觀察的精化關係（新狀態的 FIFO 與 skid 部分） |
| def | `mdW` | 主槽資料次態的顯式值（與 `mdReg` 的 mux 結構一致） |
| def | `sdW` | 側槽資料次態的顯式值（與 `sdReg` 的 mux 結構一致） |
| theorem | `skid_obs` | 出列輸入的無關性：`in_valid` 為真時資料須相同；否則主槽／側槽的資料只在無效時變化（不可觀察） |
| theorem | `path_comb` | 組成路徑的組合階段：rdy_f、v_s、d_s 的值，以及其餘名稱不變 |
| theorem | `mem_pathG` | 組成路徑暫存器的成員分類 |
| theorem | `pathG_names_nodup` | 組成路徑的暫存器名稱互異 |
| theorem | `pathG_refine` | 組成路徑的精化（roadmap2.x C1）：關係 `RP` 在一步後成立，且結果對應 `cStep` （FIFO 以 `fifoNStep 4` 與 `skidInReady` 接受；skid 以 `skidStep (!isEmpty) (headD din)`） |

## `LeanEDA.HLS.Perf`

| 種類 | 宣告 | 說明 |
|---|---|---|
| theorem | `pipeNStep_full` | 單步：全滿管線 + valid 輸入 → 仍全滿 |
| theorem | `pipeN_steady` | 穩態吞吐定理：全滿 N 級管線持續供應 valid 資料，任意多拍後仍全滿—— 即每拍產出一筆資料（throughput = 1 data/cycle） |
| theorem | `pipe3_full` | 3 級管線填充：全空管線連續 3 拍 valid 輸入後全滿（latency = 3） |
| structure | `ResourceReport` | IR 層資源報告：暫存器位元數、組合賦值數、埠數 |
| def | `resourceReport` | 統計模組資源（不含子模組；層級設計先 flatten） |

## `LeanEDA.HLS.PipeFill`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `stageOf` | 輸入項目轉為級暫存器 |
| theorem | `pipeNStep_take` | 單步閉式：新級 ++ 舊級去掉最末（長度保持） |
| theorem | `pipeNFold_eq` | 串流閉式：餵入 ins 後，管線內容 = 最近的輸入（新者在前）接上舊內容，截為 N 級 |
| theorem | `pipeN_stream` | 串流形式（§3.5）：餵入至少 N 筆後，各級內容恰為最近 N 筆輸入（新者在前） |
| theorem | `pipeN_fill` | 參數化填充定理（§3.5）：全空（或任意）N 級管線，餵入至少 N 筆皆 valid 的輸入後，全部 N 級皆 valid |
| theorem | `pipeN_delay` | 串流式 N 級延遲定理（roadmap §3.2）：餵入 L ≥ N 筆後，末級內容 == 第 L-N 筆輸入（即延遲 N 拍） |

## `LeanEDA.HLS.PipeRTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `pvName` | 第 j 級的 valid / data 暫存器名稱 |
| def | `pvReg` | 第 j 級的 valid 暫存器 |
| def | `pdReg` | 第 j 級的 data 暫存器 |
| def | `pipeNRTL` | n 級無背壓管線的 RTL（n ≥ 1） |
| def | `PipeRel` | 狀態對應：第 j 級的暫存器 == `ss.getD j`（取值以 valid / data 表示） |
| theorem | `pvName_ne_outd` | 最末級輸出名稱不與暫存器衝突（out_d 同理） |
| theorem | `getD_take_cons` | 條件索引：`((x :: ss).take n).getD j` 的閉式（j < n） |
| theorem | `pipeNRTL_step` | 單步精化：RTL 單步後的狀態對應 `pipeNStep`；輸出為最末級（單步前） |
| def | `pipeRun` | 餵入一串輸入（每拍先設定 in_valid / in_d，再單步） |
| theorem | `pipeNRTL_fold` | 串流精化（roadmap §2.8 Q5）：RTL 餵入一串輸入後的狀態對應 `pipeNFold`（與參數化管線的語義一致） |
| def | `pipe3RTL8` | 具體實例：3 級、8 bit |

## `LeanEDA.HLS.Printer`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `castVeryl` | 位寬轉換的 Veryl 形式：Veryl 0.23 的無號型別僅有 u8／u16／u32／u64，故 8、16、32、64 位元 以 `as uN`（對無號運算式為零擴充或截斷）輸出 |
| def | `exprToVeryl` | 運算式列印 |
| def | `stdWidth` | Veryl 有對應無號型別的寬度 |
| structure | `CastAcc` | 提升轉型的累積狀態：下一個編號與 `(名稱, 寬度, 右側運算式)` |
| def | `hoistCasts` | 任意位寬轉型（roadmap3.x v3.5.0）：非標準寬度的 `zext`／`trunc` 改為新訊號 `cast_k`， 並記錄 `var cast_k: logic<N>; assign cast_k = e;` |
| def | `hoistModule` | 對整個模組提升轉型（組合邏輯、暫存器的下一值與致能） |
| def | `fmtPortType` | 埠型別：`clk`/`rst` 用 Veryl 內建 `clock` / `reset` 型別，其餘用 `logic<W>` |
| def | `isOutputPort` | 輸出埠名稱集合（不宣告 `var`、由專屬驅動區處理） |
| def | `lowerAssign` | 賦值 lowering：RHS 頂層的 mux 鏈展開為巢狀 if-else 敘述， 其餘運算式直接賦值 |
| def | `combSize` | 暫存器賦值 lowering（value × enable 雙 mux）： - value 頂層 mux → `if cv { target = tv } else { target = fv }`； - enable 頂層 mux → 巢狀 if-else 傳遞； - enable 葉端 → `if e { 賦值 }`（否則保持）；常數 0 → 保持、非零 → 賦值 |
| def | `emitVeryl` | 將 RTL IR 轉譯為 Veryl（doc/hls/spec.md §9） |

## `LeanEDA.HLS.SchedRTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `arithOp` | 算術 / 位元運算（寬度保持）；比較運算（結果 1 bit）不在本降階範圍 |
| def | `nodeExpr` | 節點的 RTL 運算式 |
| def | `dfgRun` | 順序語義：依節點串列逐一求值並寫入（拓撲序） |
| def | `inputNames` | 輸入埠名稱 |
| def | `regOf` | 節點 n 對應的暫存器（寬度 W，reset 0） |
| def | `dfgToRtl` | DFG → RTL：節點暫存器 + 輸出埠組合別名 |
| theorem | `sigsRead_nodeExpr` | 節點運算式只讀 lhs / rhs |
| theorem | `dfgRun_fixed` | 拓撲唯一 ⇒ 順序語義的不動點：F 的節點值 == 以 F 求值的運算式 |
| theorem | `dfgRun_good` | `dfgRun` 的良好性：若輸入在 I 中皆為寬度 W，且運算元要麼是輸入、要麼由先前節點寫入， 則順序語義成功，且每個節點值寬度為 W |
| theorem | `dfg_step` | 單步：若各節點運算式在 s 中求值為寬度 W，且輸出來源 outNode 有值， 則 `stepClock` 成功；節點暫存器寫入運算式的值，未被寫入的訊號保持不變 |
| def | `initState` | 初始狀態：節點暫存器為 0（reset 值），其餘訊號取自 I（輸入） |
| def | `dfgTrace` | 流水化 RTL 的逐週期軌跡：每週期以 stepClock 前進一拍 |
| theorem | `step_ok` | 單步保持性：輸入與節點暫存器皆為寬度 W 時，單步成功且性質保持 |
| theorem | `dfgRTL_refine` | 流水化 RTL 精化定理（roadmap v1.4.1） |

## `LeanEDA.HLS.Schedule`

| 種類 | 宣告 | 說明 |
|---|---|---|
| structure | `DfgNode` | DFG 節點：二元運算，輸入為外部訊號或前置節點的輸出 |
| structure | `Dataflow` | 資料流圖：節點串列須為拓撲序（節點只依賴先前節點或外部輸入） |
| def | `asapAux` | ASAP 排程：節點 cycle = 1 + max（各依賴的 cycle） |
| def | `asap` | 對資料流圖做 ASAP 排程，回傳 (節點, cycle) 串列 |
| theorem | `asapAux_all_ge1` | 所有節點的排程 cycle ≥ 1 |
| structure | `Binding` | 資源綁定：節點 → 功能單元（硬體運算子實例） |
| def | `cycleOf` | 節點的排程 cycle（未排程視為 0） |
| def | `bindingOk` | 綁定合法性：同一功能單元不得在同 cycle 綁定兩個不同節點 |
| def | `targetsOf` | 節點目標名稱串列 |
| def | `topoUnique` | 拓撲序與目標唯一性檢查：對每個節點 n（位於串列中的位置） - 其依賴 lhs / rhs 不是 n 本身或之後節點的目標（節點只依賴先前節點或外部輸入）； - n 的目標不是之後節點的目標（雙重驅動） |
| def | `validSchedule` | 排程依賴驗證（可執行）：拓撲唯一性成立，且每個節點的 cycle 嚴格大於其兩個依賴的 cycle （外部輸入 cycle = 0，故只讀輸入的節點 cycle ≥ 1） |
| theorem | `lookup_asapAux_of_not_target` | 查表不受「目標不含 x 的節點」之 prepend 影響 |
| theorem | `asapAux_defining` | 定義式（歸納）：在 topoUnique 前提下，排程結果中每個節點的目標 cycle 恰等於 1 + max（其依賴在**最終**結果中的 cycle） |
| theorem | `asap_valid` | ASAP 排程的依賴正確性（roadmap v1.3.1）：拓撲唯一的 DFG 經 `asap` 排程後， `validSchedule` 成立 |
| def | `exDfg` | 範例 DFG：t1 = a + b；t2 = t1 + c（t1 為前置節點） |
| theorem | `bindingOk_sound` | 偵測器正確性（ok ⇒ 無衝突）：`bindingOk = true` 時，同功能單元的不同節點必處於不同 cycle |
| theorem | `bindingOk_complete` | 偵測器完備性（衝突 ⇒ 偵測到）：存在同單元、不同節點、同 cycle 的一對，則 `bindingOk = false` |

## `LeanEDA.HLS.Semantic`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `asBit` | 1 bit 值提取：僅當寬度為 1 時回傳該 BitVec |
| def | `evalExpr` | 組合運算式求值（結構遞迴） |
| def | `evalCombList` | 組合賦值串列依序執行（隱含拓撲序），後寫覆蓋前寫 |
| def | `nextRegVal` | 單一暫存器的下一值：reset 優先；enable 為假時保持原值 |
| def | `updateRegs` | 暫存器更新：各暫存器的 next 值一律由「進入本步前的 combSt」計算 （`acc` 僅累加寫入，不做讀取），即同週期讀寫不會看到其他暫存器的新值 （等同 Veryl 暫存器賦值語義） |
| def | `stepClock` | 單步時鐘轉移（doc/hls/spec.md §7.2）：先組合階段，再時鐘邊緣階段 |
| def | `runCycles` | 多步執行：對 reset 序列逐套用 `stepClock` |

## `LeanEDA.HLS.SharedUnit`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `sharedAddRtl` | 共用版本：一個加法器、相位暫存器 ph、結果暫存器 r0 / r1 |
| def | `unsharedAddRtl` | 未共用版本：兩個加法器、各自的結果暫存器 u0 / u1 |
| theorem | `shared_step_refine` | 共用的單拍精化（v2.3.0）：狀態中相位 ph = p、輸入與結果暫存器有定義時，共用版本單拍存在； - 相位 0：r0 ← x0 + y0，r1 保持，ph 翻為 1；相位 1：r1 ← x1 + y1，r0 保持，ph 翻為 0 |
| theorem | `unshared_step_spec` | 未共用版本的單拍：u0 ← x0 + y0、u1 ← x1 + y1 |
| theorem | `shared_eq_unshared` | 共用等價於未共用（逐拍）：相位 0 時共用版本寫入 r0 的值等於未共用版本 u0 的次態； 相位 1 時寫入 r1 的值等於 u1 的次態（同一拍的輸入） |

## `LeanEDA.HLS.SkidOrder`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `skidAbs` | Skid 的抽象佇列（主槽在前，側槽在後） |
| def | `skidAccept` | 握手上的接受條件：valid 且 in_ready（in_ready = !skid.v，見 skidInReady） |
| def | `skidPop` | 出列後的佇列：去掉本拍輸出（至多一個，即抽象的頭） |
| theorem | `skid_order_step` | 單步順序定理：skid 的抽象佇列 == 出列後 ++ 被接受的輸入（接受 = valid ∧ in_ready） |
| theorem | `skid_inv_step` | 不變式保持：skid 有效則主槽有效 |
| theorem | `skid_inReady_no_comb_path` | 無組合路徑：in_ready 只依賴 skid 暫存器的 valid 位（不依賴 out_ready 或 in_valid） |

## `LeanEDA.HLS.SkidRTL`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `skIvE` | 閘控後的接受 iv = in_valid ∧ ¬sv（非 mux） |
| def | `skFireE` | 出列 fire = mv ∧ out_ready |
| def | `skidRtl` | skid buffer 的 RTL（寬度 w） |
| theorem | `comb_skid` | 組合階段的存在性與保持（輸出只寫 in_ready / out_valid / out_d） |
| theorem | `skidRtl_refine` | 精化定理（roadmap §2.8 Q8 的組成元件）：RTL 單步的四個暫存器 == `skidStep` 的對應欄位 |

## `LeanEDA.HLS.Sva`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `chanBase` | 去掉結尾 "_valid"（6 字元）得到通道名 |
| def | `outChannels` | 輸出側通道（valid, ready, 選用資料埠） |
| def | `inChannels` | 輸入側通道（環境義務，僅註解） |
| def | `svPortDecls` | SystemVerilog 埠宣告（全部為輸入，供斷言模組使用） |
| def | `svaChecker` | 斷言檢查模組（SystemVerilog） |
| theorem | `regStage_hold` | 保持性（對應 SVA `out_valid && !out_ready \|=> out_valid` 與 `$stable(out_d)`）： 若 r_v = 1、out_ready = 0，則 RTL 單步存在，且下一拍 r_v = 1、r_d = 原資料； 輸出 out_valid = 1、out_d = 原資料 |

## `LeanEDA.HLS.TensorIR`

| 種類 | 宣告 | 說明 |
|---|---|---|
| abbrev | `Shape` | 張量形狀（各維長度，row-major） |
| def | `Shape.numel` | 形狀的元素總數 |
| inductive | `TOp` | 逐元素二元運算 |
| def | `TOp.apply` | 逐元素運算的語義（模 2^w） |
| def | `TOp.toBinOp` | 對應的 RTL 二元運算 |
| def | `reluBV` | 有號 ReLU：最高位為 1（負數）時為 0，否則為原值 |
| inductive | `TNode` | 張量圖節點；運算元以較早節點的索引引用 |
| structure | `TGraph` | 張量圖：節點串列與輸出節點索引 |
| def | `TNode.refs` | 節點直接引用的節點索引 |
| def | `TNode.shapeOf` | 單一節點的輸出形狀（`shapes` 為較早節點的形狀） |
| def | `inferShapesAux` | 依序推導所有節點的形狀，並檢查引用只指向較早節點 |
| def | `TGraph.inferShapes` | 整張圖的形狀推導 |
| def | `TGraph.validate` | 靜態檢查：引用、形狀、常數長度、輸出索引皆合法；成功時回傳各節點形狀 |
| def | `dotBV` | 點積：`Σ_{l<k} a(l) · b(l)`，自 0 起左折疊 |
| def | `matmulData` | 矩陣乘的 row-major 資料：A 為 m×k、B 為 k×n |
| def | `TNode.evalWith` | 單一節點的值；`shapes` 為形狀表，`vals` 為較早節點的值，`env i` 為第 i 個 input 節點的資料 |
| def | `evalNodesAux` | 依序求出所有節點的值（`acc` 為已求出的值） |
| def | `TGraph.evalNodes` | 所有節點的值（未驗證；形狀表由呼叫者提供） |
| def | `TGraph.eval` | 參考求值：先驗證，再回傳輸出節點的 row-major 資料 |
| def | `tLinRelu` | `relu(x · W + b)`：x 為 1×2 輸入，W 為 2×2、b 為 1×2 常數（8 bit） |
| def | `tMatmul2` | 2×2 矩陣乘（兩個輸入） |
| def | `tBadShape` | 形狀錯誤的圖（2×3 · 2×2） |
| def | `tBadRef` | 引用較晚節點的圖 |
| def | `tEnvLin` | 範例輸入：x = [5, 6]；矩陣輸入 [[1,2],[3,4]] 與 [[5,6],[7,8]] |

## `LeanEDA.HLS.TensorLower`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `tName` | 由自然數串列產生訊號名稱：`[3, 7]` ↦ `"v_3_7"` |
| def | `TNode.dflt` | 預設節點（`getD` 用） |
| def | `mmAcc` | matmul 第 idx 個輸出元素在加法鏈第 l 步的訊號（l = 0 時為第一個乘積） |
| def | `elName` | 節點 a 的第 i 個元素所在的訊號 |
| def | `kSh` | relu 用的移位量常數訊號（值為 w - 1） |
| def | `kOne` | relu 用的常數 1 訊號 |
| def | `TGraph.hasRelu` | 圖中是否含 relu 節點（決定是否需要 `kSh` / `kOne`） |
| def | `TNode.isLeaf` | 是否為葉節點（`input` / `const`，其元素由外部輸入埠提供） |
| def | `leafVal` | 葉節點的資料：`input` 取自 env，`const` 取自常數 |
| def | `mmChain` | matmul 輸出元素 idx 的乘加鏈節點（A 為 m×k、B 為 k×n） |
| def | `lowerNode` | 單一張量節點降階出的 DFG 節點 |
| def | `leafPorts` | 葉節點 a 的輸入埠 |
| def | `reluPorts` | relu 常數的埠（僅在圖含 relu 時出現） |
| def | `outAliases` | 輸出別名：(輸出埠名稱, 來源訊號) |
| def | `lowerDf` | 張量圖 → DFG（`output` 欄位只是佔位；多輸出見 `outAliases` 與 `dfgToRtlM`） |
| def | `dfgToRtlM` | DFG → RTL（多輸出）：節點暫存器 + 每個輸出埠一條組合別名 |
| def | `dfgToRtlC` | DFG → RTL（多輸出、常數綁定）：`consts` 中的訊號不再是輸入埠，改由組合邏輯指定為常數； 其餘同 `dfgToRtlM` |
| def | `constTies` | 要綁定的常數：`const` 節點的每個元素，以及（含 relu 時）`kSh = w - 1`、`kOne = 1` |
| def | `tensorRtl` | 由已驗證的圖直接產生 RTL（驗證失敗時為空模組） |
| def | `EnvOk` | 輸入資料長度與宣告形狀一致 |
| theorem | `relu_mask` | relu 的遮罩恆等式：`x &&& ((x >>> (w-1)) - 1) = reluBV x`（對所有位寬成立） |
| theorem | `lower_sem` | 降階的語義正確性：最終狀態為降階 DFG 的不動點、葉節點值正確 ⇒ 每個元素訊號等於參考語義 |
| theorem | `combM` | 輸出別名的組合階段：每個輸出埠寫入來源訊號的值，其餘訊號不變 |
| theorem | `stepM_ok` | 多輸出版的單步保持性（對應 `step_ok`） |
| def | `dfgTraceM` | 多輸出 RTL 的逐週期軌跡 |
| theorem | `dfgRTLM_refine` | 多輸出流水化 RTL 精化定理（對應 `dfgRTL_refine`）：節點暫存器在 cycle(n) 之後等於順序語義 F 的值； 每個輸出埠在其來源的 cycle 之後一拍等於 F 的來源值 |
| def | `lowerChecks` | 降階結果的結構前提（皆可判定；對具體的圖以 `decide` 檢查） |
| theorem | `stepC_eq` | 常數已在狀態中就位時，常數綁定版與多輸出版的單步相同 |
| def | `dfgTraceC` | 常數綁定版的逐週期軌跡 |
| theorem | `traceC_eq` | 若多輸出版的軌跡保持輸入不變，且常數都是輸入並在 I 中取正確值，則兩條軌跡相同 |
| theorem | `tensorRTL_refine` | 張量圖 → RTL 的端到端精化定理（roadmap3.x v3.1.0 / v3.2.0） |
| def | `tMatmul2Shapes` | 2×2 矩陣乘的形狀表 |
| def | `tLin2` | 1×2 · 2×2 再逐元素加 1×2（線性層，無 ReLU） |
| theorem | `tmm2_refine` | 2×2 矩陣乘的 RTL 精化（`tensorRTL_refine` 的實例）：每個輸出埠在排程後等於參考語義 |
| def | `tLinReluShapes` | `relu(x·W + b)` 的形狀表 |
| def | `tDot4` | 加總範例：`sum(x ⊙ y)`（兩個長度 4 向量的點積） |
| theorem | `tlinrelu_refine` | `relu(x·W + b)` 的 RTL 精化：W、b 與 relu 常數在模組內部綁定；I 只需綁定輸入 x 與這些常數 |

## `LeanEDA.HLS.Vectors`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `enumL` | 帶索引的串列（List.enum 於此版本不可用） |
| def | `stimRaw` | 第 t 週期、第 i 個輸入的確定性激勵值（寬度 w） |
| def | `stimVal` | 第 t 週期、第 i 個輸入的確定性激勵值（寬度 w） |
| def | `hexStr` | 十六進位字串（無前綴） |
| def | `valOf` | 訊號值（無定義視為 0） |
| def | `initSimState` | 初始狀態：輸入為 0，暫存器為 reset 值 |
| def | `simRows` | 逐週期模擬：每列 = rst :: 輸入值 ++ 輸出值（取樣於邊緣前） |
| def | `simVectors` | 模擬 `cycles` 週期，回傳各列（rst、輸入、輸出） |
| def | `renderVectors` | 向量檔內容 |
| def | `renderTb` | 測試平台（SystemVerilog）：檔案基底名 `base`（向量檔 `base.vectors`、模組 `base_tb`），DUT 模組名 `dutName` |

## `LeanEDA.HLS.WF`

| 種類 | 宣告 | 說明 |
|---|---|---|
| def | `muxFree` | 運算式內完全不含 mux |
| def | `muxPositionOk` | mux 位置規則：mux 只能出現在「賦值 RHS 頂層」位置—— 允許 mux 巢狀於 mux 分支（printer 以 if-else 敘述遞迴展開）， 但禁止出現在 `bin` / `zext` / `trunc` 的運算元內（運算式位置） |
| def | `sigsRead` | 收集運算式中讀取的所有訊號 |
| def | `combTargets` | 組合賦值目標串列 |
| def | `isDefinedBy` | 訊號是否由埠、暫存器或既定組合目標定義 |
| def | `checkTopo` | 組合邏輯拓撲序檢查：每個賦值讀取的訊號必須由埠、暫存器或**先前的**組合目標定義 |
| def | `firstDup` | 找出串列中第一個重複的元素 |
| def | `regWidthOk` | 暫存器位寬一致性：nextExpr 寬度 == 暫存器寬度；enable 為 1 bit |
| def | `checkModule` | 模組良構檢查（doc/hls/spec.md §6.2；roadmap v0.2）：  1 |

## `LeanEDA.HLS.Width`

| 種類 | 宣告 | 說明 |
|---|---|---|
| abbrev | `WidthEnv` | 位寬環境：訊號 → 位寬 |
| def | `inferWidth` | 組合運算式位寬推導（doc/hls/spec.md §8） |
| def | `buildWidthEnv` | 由模組依序建構位寬環境：埠 → 暫存器 → 組合賦值 |

