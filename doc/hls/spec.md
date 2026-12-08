# LeanEDA HLS — 高階合成語言設計規格書

版本：0.1（草案）
狀態：M1–M4 已實作並驗證（見 §13）
目標讀者：LeanEDA 開發者、硬體形式化驗證研究者

---

## 1. 概述

LeanEDA HLS 是一套**內嵌於 Lean 4 的高階合成（High-Level Synthesis）語言**，
目標是讓「演算法規格、硬體描述、正確性證明」在同一套邏輯系統內完成，
並最終輸出可綜合的硬體描述（Veryl，經 transpile 得到 SystemVerilog）以接上 EDA 流程。

核心設計理念：

1. **證明優先（Proof-First）**：DSL 的每個結構都必須能對應到可證明的語義。
2. **分層 IR（Layered IR）**：不從高階語法一步跳到文字輸出，而是逐層精化（Refinement）。
3. **最小 TCB（Trusted Computing Base）**：證明只依賴 Lean 核心與經過檢查的 IR，
   不依賴 macro 展開或字串 printer 的正確性。

一句話總結：**語法交給 meta programming，語義交給 IR，正確性交給定理，實作交給後端。**

---

## 2. 設計目標與非目標

### 2.1 目標

| # | 目標 | 說明 |
|---|------|------|
| G1 | 演算法與硬體同構 | 純函數黃金模型與硬體描述共存於 Lean，可證明等價或精化 |
| G2 | 依賴型別防呆 | 位元寬度（`BitVec w`）、向量長度進型別系統，溢位/截斷在編譯期被要求交代 |
| G3 | Cycle-accurate 語義 | 定義明確的單步時鐘轉移語義，可證明週期級行為與延遲 |
| G4 | 可綜合輸出 | 後端輸出 Veryl（transpile 到 SystemVerilog），嚴格限制在可綜合白名單子集 |
| G5 | 精化鏈證明 | 每一層 IR 之間的轉換都可證明「下一層正確精化上一層」 |

### 2.2 非目標（本階段）

- 不做浮點運算的完整語義建模（後續版本再議）。
- 不做多時鐘域、CDC（Clock Domain Crossing）的自動處理；只允許明確宣告的跨域介面。
- 不保證實體時序（STA / P&R）收斂——那是 EDA 工具與後段驗證的責任，見 §9 TCB 劃分。
- 不追求取代 Chisel / Bluespec 的全部表達力；聚焦「可證明的資料流 + 有限狀態控制」。

---

## 3. 設計原則

### 原則 A：把「暫存器更新」與「組合求值」拆開

每個時鐘週期的語義分兩階段：

1. **組合階段**：由當前暫存器狀態依序求值組合賦值，得到本週期的組合訊號。
2. **時鐘邊緣階段**：依 `rst` 與 `enable` 決定下一個暫存器狀態。

這個拆分讓 reset、enable、保持（hold）行為在證明中各自獨立、互不糾纏。

### 原則 B：證明建在 IR 上，不建在 macro 上

Macro / elaborator 只負責「語法糖與 IR 建構」。即使 macro 有 bug，
後果必須是「編譯失敗或產出不符合預期的 IR」，而非悄悄破壞已證明的邏輯。

### 原則 C：白名單後端

後端只接受白名單 IR 節點。若某種 DSL 寫法無法無歧義對應到可綜合子集，
在轉譯期直接拒絕（回傳 `none` 或報錯），絕不默默產出可能被綜合工具誤解的語法。

### 原則 D：Printer 忠實轉譯，不做最佳化

最佳化只發生在有證明的 IR pass 或後端 EDA 工具中；
printer 保持精簡、無狀態、無隱式轉換。

---

## 4. 整體架構

```
┌─────────────────────────────────────────────────────────┐
│  高階 HLS DSL（Lean 內嵌語法 / combinator / macro）      │
│  演算法、資料流、管線參數                                  │
└───────────────────────┬─────────────────────────────────┘
                        │ elaboration / 構建
                        ▼
┌─────────────────────────────────────────────────────────┐
│  排程與微架構 IR（Scheduled / Micro-Arch IR）             │
│  cycle 排程、管線級切割、valid/ready 握手、FSM            │
│  ★ 主要證明層：功能精化 + cycle-level 正確性              │
└───────────────────────┬─────────────────────────────────┘
                        │ lowering（可證明的 pass）
                        ▼
┌─────────────────────────────────────────────────────────┐
│  可綜合 RTL IR（本規格 §6 定義）                          │
│  組合邏輯、暫存器、reset、明確位寬、模組實例化              │
└───────────────────────┬─────────────────────────────────┘
                        │ 位寬推導（§8）+ printer
                        ▼
┌─────────────────────────────────────────────────────────┐
│  Veryl 白名單子集（§9）→ transpile → SystemVerilog        │
│  → EDA：綜合、STA、P&R、模擬、LEC、BMC                    │
└─────────────────────────────────────────────────────────┘
```

**v0.1 範圍**：本規格先完整定義 RTL IR 層（§6–§8）與後端（§9）；
排程 / 微架構 IR 層與 HLS 前端語法為後續版本（§11）。

---

## 5. 型別系統

### 5.1 訊號與位寬

- 所有資料訊號以 `BitVec w` 表示，位寬 `w : Nat` 顯式存在。
- 訊號以具名識別碼 `SigId` 索引（v0.1 使用 `String`；未來可換成 `Nat` 索引以提升效能）。
- 狀態為總函數查表，未定義訊號回傳 `none`，使整體求值 total、無 `partial`：

```lean
abbrev SigId := String
abbrev State := SigId → Option (Σ w : Nat, BitVec w)
```

### 5.2 埠宣告

模組的輸入 / 輸出埠顯式建模，不寫死在 printer 中：

```lean
inductive PortDir where
  | input | output
  deriving DecidableEq, Repr

structure PortDecl where
  name  : SigId
  width : Nat
  dir   : PortDir
  deriving DecidableEq, Repr
```

每個模組自動隱含 `clk`（1 bit 輸入）與 `rst`（1 bit 輸入）埠；
使用者宣告的埠附加在其後。輸出埠若由組合邏輯驅動，printer 不得重複宣告（§9.4）。

---

## 6. RTL IR 定義（v0.1 核心）

### 6.1 組合運算式

組合邏輯只描述純函數運算，不碰時鐘邊緣：

```lean
inductive BinOp where
  | add | sub | and | or | xor | eq | ult | mul | shl | lshr
  deriving DecidableEq, Repr

inductive CombExpr where
  | const  (w : Nat) (val : BitVec w)
  | sig    (id : SigId)
  | mux    (cond tBranch fBranch : CombExpr)
  | bin    (op : BinOp) (lhs rhs : CombExpr)
  | zext   (expr : CombExpr) (newWidth : Nat)
  | trunc  (expr : CombExpr) (newWidth : Nat)
  deriving Repr
```

語義約束：

- `mux`：`cond` 必須為 1 bit；兩分支位寬必須一致（否則位寬推導失敗，見 §8）。
- `bin`：算術 / 位元運算要求左右同寬，結果同寬；`eq` / `ult` 結果為 1 bit。
  `mul` 為截斷語義（低 w bit）；`shl` / `lshr` 為邏輯位移，位移量為運算式（`BitVec.shiftLeft` / `shiftRight`）。
- `zext` / `trunc`：顯式目標寬度 `newWidth`，禁止隱式擴充 / 截斷。

### 6.2 暫存器與模組

```lean
structure RegDecl where
  name     : SigId
  width    : Nat
  resetVal : BitVec width
  nextExpr : CombExpr
  enable   : Option CombExpr := none
  deriving Repr

structure CombAssign where
  target : SigId
  expr   : CombExpr
  deriving Repr

structure RtlModule where
  name      : String
  syncReset : Bool := true
  ports     : List PortDecl := []
  combLogic : List CombAssign := []   -- 須為拓撲序（DAG），禁止組合迴圈
  regs      : List RegDecl := []
  deriving Repr
```

良構（well-formedness）要求（由靜態檢查強制）：

- `combLogic` 不得含組合迴圈；同一 `target` 不得被賦值兩次。
- `nextExpr` / `enable` 求值結果的位寬必須與 `width` 一致（`enable` 為 1 bit）。
- 暫存器名稱不得與埠名稱衝突。

---

## 7. 語義

### 7.1 組合求值

```lean
partial def evalExpr (st : State) : CombExpr → Option (Σ w : Nat, BitVec w)
```

- 位寬不匹配的 `bin` 運算回傳 `none`（配合 §8 位寬推導，正常構建的 IR 不會發生）。
- `mux` 的 `cond` 求值須為 1 bit，`1#1` 取真分支，否則取假分支。

組合賦值串列依序執行（隱含拓撲序），後寫覆蓋前寫：

```lean
def evalCombList (initSt : State) (assigns : List CombAssign) : Option State
```

### 7.2 單步時鐘轉移

```lean
def stepClock (m : RtlModule) (st : State) (rst : Bool) : Option State
```

執行順序（固定，不可重新排列）：

1. `combSt ← evalCombList st m.combLogic`（組合階段）。
2. 對每個 `reg : RegDecl`，依序計算下一值並寫入結果狀態：
   - `rst = true` → `resetVal`（**reset 優先級最高**，不看 `enable`）。
   - `rst = false` 且 `enable = none` → `evalExpr combSt reg.nextExpr`。
   - `rst = false` 且 `enable = some en` → `en` 求值為 `1#1` 時取 `nextExpr`，否則保持原值。
3. 暫存器更新讀取的是 `combSt`（本週期組合值），且各暫存器的 next 值
   一律由「進入本步前的 `combSt`」計算——即同週期讀寫不會看到其他暫存器的新值
   （等同 Veryl 暫存器賦值語義，見 §9.2）。

### 7.3 多步執行

```lean
def runCycles (m : RtlModule) (st : State) (resetsAndInputs : List Bool) : Option State
```

對輸入序列逐套用 `stepClock`。多步性質以歸納證明：先證單步定理，
再於歸納不變式中維持輸入假設（如 `st "en" = some ⟨1, 1#1⟩`）。

---

## 8. 位寬推導

位寬環境 `WidthEnv := SigId → Option Nat`，由模組依序建構：

1. 埠宣告（`ports`）→ 2. 暫存器宣告（`regs`）→ 3. 組合賦值（`combLogic`）。

```lean
def inferWidth (env : WidthEnv) : CombExpr → Option Nat
```

推導規則：

| 運算式 | 結果位寬 | 失敗條件 |
|--------|----------|----------|
| `const w v` | `w` | — |
| `sig id` | `env id` | 訊號未定義 → `none` |
| `mux c t f` | `wt` | `wc ≠ 1` 或 `wt ≠ wf` → `none` |
| `bin eq/ult l r` | `1` | `wl ≠ wr` → `none` |
| `bin 其他 l r` | `wl` | `wl ≠ wr` → `none` |
| `zext/trunc e nw` | `nw` | — |

若 `buildWidthEnv m = none`，模組位寬不良構，轉譯直接失敗。
推導成功後，printer 的所有 wire / reg / port 宣告位寬皆來自此環境，**禁止硬編碼**。

---

## 9. 後端：Veryl 白名單子集

後端目標定案為 **[Veryl](https://github.com/veryl-lang/veryl)**（Veryl 自身 transpile 為 SystemVerilog，
再接上 EDA 流程）。LeanEDA 只需維護「RTL IR → Veryl」這一層 printer，
Veryl → SystemVerilog 的正確性由 Veryl 工具鏈保證。

### 9.1 白名單（Veryl 0.23 構造）

輸出僅允許以下 Veryl 構造（已以 `veryl check` + `veryl build` 實測驗證）：

- 埠：`clk: input clock`、`rst: input reset`（Veryl 內建型別），
  一般埠 `name: input logic<W>` / `name: output logic<W>`。
- 訊號宣告一律 `var <name>: logic<W>;`，位寬 `W` 來自 §8 推導，**禁止硬編碼**。
- `always_comb` + 賦值，所有分支賦值完整，不產生 latch。
- `always_ff (clk, rst)` + `if_reset` / `else if`，暫存器賦值。
  reset 型別（同步 / 非同步、極性）由 Veryl 專案設定（Veryl.toml `[build] reset_type`）統一管理，
  v0.1 對應 `reset_type = "sync_high"`。
- 常數一律顯式標寬：`8'd1`；禁止裸整數參與位寬敏感運算。
- `mux` → `(if cond { t } else { f })` 條件運算式。
- `zext` / `trunc` → `expr as logic<W>` 顯式轉換（由型別檢查過的 IR 保證寬度關係）。
- 輸出埠若由組合邏輯驅動，以模組層級 `assign` 敘述驅動，不進入 `always_comb`。
- 禁止：動態結構、模擬專用語法、未定值、阻塞 / 非阻塞混用、隱式位寬轉換。

### 9.2 語義對齊規則

| RTL IR 語義 | Veryl 對應 | 對齊要點 |
|-------------|-----------------|----------|
| 組合賦值（拓撲序） | `always_comb` 賦值 | IR 已保證 DAG，求值順序無關；printer 仍依原序列印 |
| 暫存器同週期讀舊值 | `always_ff (clk, rst)` 內暫存器賦值 | `stepClock` 的「next 值皆由進入本步前的 combSt 計算」與 Veryl 暫存器語義同構（transpile 為 `<=`） |
| reset 優先 | `if_reset { ... } else ...` | 證明「reset 後第 1 週期狀態 = resetVal」直接對應 |
| enable | `else if en { ... }`（無 en 時省略，直接賦值） | 對應 `nextRegVal` 的保持語義 |
| `BitVec w` 運算 | 顯式標寬常數與 `logic<W>` | 避免隱式擴充 / 截斷規則造成偏差 |

實測：`counter8` 經 `veryl build` transpile 出的 SystemVerilog 為同步 reset、
非阻塞賦值、顯式位寬的乾淨 RTL。

### 9.3 埠產生

- 由 `m.ports` 動態產生埠清單：`name: input<logic<W>>` / `name: output<logic<W>>`，
  自動附加 `clk`、`rst` 兩個 1 bit 輸入埠。
- 輸出埠若同時出現在 `combLogic` 的 target 中，以 `assign` 驅動並**跳過對應的 `var` 宣告**，
  不得重複宣告同名訊號。

### 9.4 交叉驗證

轉出後端程式碼後，以 LEC（等價性檢查）、SVA 斷言或 BMC 抽查關鍵不變式
（reset 行為、valid/ready 穩定性、FIFO 邊界），用於捕捉語義模型或 printer 的 bug。
這些工具的發現回饋為 IR 測試與證明補強，但**不構成** Lean 證明的一部分。

---

## 10. TCB（可信計算基）劃分

| 層級 / 元件 | 在核心 TCB 內？ | 控制方式 |
|-------------|:---:|----------|
| Lean 核心邏輯與公理 | ✅ | 不引入非標準公理；證明環境可重現 |
| RTL IR 型別與語義定義（§6–§7） | ✅ | 核心中的核心；變更需連帶重審所有精化定理 |
| 靜態良構檢查（§6.2、§8） | ✅ | 以總函數實作並附單元測試 |
| HLS 前端 macro / elaborator | ❌ | 只產生 IR；IR 經檢查後再證明，macro bug 不影響已證內容 |
| IR → Veryl printer | ⚠️ 邊界 | 精簡、無狀態、無最佳化；以測試 + `veryl check` / LEC 抽查控管 |
| Veryl transpile → SV | ⚠️ 邊界 | Veryl 工具鏈自身保證；LeanEDA 不重複驗證其正確性 |
| EDA 綜合 / STA / P&R | ❌ | 明確宣告：Lean 證明涵蓋「符合 RTL IR 語義的設計」；實體時序由後段負責 |

驗證邊界聲明：**Lean 定理證明涵蓋邏輯功能與週期級行為；時序收斂、功耗、佈局由 EDA 流程涵蓋。**

---

## 11. HLS 前端（規劃中，v0.2+）

在 RTL IR 之上引入排程 / 微架構 IR 與高階語法：

- **資料流 / 迴圈**：定界迴圈、迴圈展開（unrolling）參數、pipeline 化。
- **握手協定**：`valid` / `ready` 背壓，作為微架構 IR 的一等公民。
- **排程語義**：固定 cycle 排程 → 證明「排程後行為精化排程前規格」。
- **黃金模型**：純函數規格 `spec : ... → ...`，
  定理形如 `runCycles m st inputs = ... → spec ...`（功能等價 / 精化）。
- DSL 結構限制在可分析的資料流、FSM 與定界迴圈，避免證明無法收斂的動態結構。

---

## 12. 套件結構

```
leaneda/
├── lean-toolchain
├── lakefile.toml
├── LeanEDA.lean               # root module
├── LeanEDA/HLS/
│   ├── Basic.lean             # §5–§6：型別、RTL IR 資料結構
│   ├── Semantic.lean          # §7：evalExpr / stepClock / runCycles
│   ├── Width.lean             # §8：inferWidth / buildWidthEnv
│   ├── WF.lean                # 良構檢查 checkModule（名稱、拓撲、mux 位置、位寬）
│   ├── Printer.lean           # §9：Veryl backend
│   ├── DSL.lean               # combinator 與 hls_simp 證明工具
│   ├── Hierarchy.lean         # 模組實例扁平化
│   ├── Fsm.lean               # FSM 控制 IR 與 toggle lowering
│   ├── Loop.lean              # 定界迴圈語義與累加器 lowering
│   ├── Memory.lean            # 同步記憶體模型與獨立 emitter
│   ├── MicroArch.lean         # RegStage / Fifo2 / Pipe3 微架構語義
│   ├── Handshake.lean         # FifoN / Skid / combStage、FSM 語法出口檢查
│   ├── Schedule.lean          # DFG、ASAP 排程、資源衝突偵測
│   ├── Param.lean             # 參數化生成器與證明自動化
│   ├── Perf.lean              # 管線吞吐 / 資源報告
│   └── Examples/              # Counter、ShiftReg、Alu、Fir、Hierarchy 等案例
├── doc/hls/                   # 規格、API、路線圖、變更紀錄
└── scripts/                   # cosim、範例檢查
```

---

## 13. 里程碑

| 階段 | 內容 | 驗收標準 | 現況 |
|------|------|----------|------|
| M1 | RTL IR + 語義（§6–§7） | `counter8` 的 reset / 單步遞增定理編譯通過 | ✅ |
| M2 | 位寬推導（§8） | `buildWidthEnv counter8 = some env`；位寬不良模組被拒絕 | ✅ |
| M3 | Veryl printer（§9） | `emitVeryl counter8` 輸出可通過 `veryl check`，transpile 得到 SystemVerilog | ✅（Veryl 0.23 實測） |
| M4 | 多步歸納 | 「致能 n 週期後 cnt = cur + ofNat 8 n」證明完成 | ✅ |
| M5 | 微架構 IR | valid/ready 握手模組 + 精化定理 | ✅ 語義與 FIFO / skid 定理（`Handshake.lean` 於 v1.2.1 修復編譯）；通用 lowering 見 [roadmap1.x.md](roadmap1.x.md) §2.5 |
| M6 | 通用控制 lowering | FSM → RTL 精化定理 | ✅（`fsmToRtl_refine` / `fsmToRtl_trace` / `fsmToRtlOut_refine`；v1.3.0–v1.3.3）|
| M7 | 排程依賴驗證 | `asap` 產出的排程滿足依賴 | ✅（`asap_valid`，v1.3.1；降階 `dfgRTL_refine`，v1.4.1）|

---

## 附錄 A：證明樣板（參考）

狀態更新的兩條基本引理是所有模組證明的基礎：

```lean
@[simp] theorem setSig_self (st : State) (id : SigId) (v : Σ w : Nat, BitVec w) :
    setSig st id v id = some v := by simp [setSig]

@[simp] theorem setSig_other (st : State) (id k : SigId) (v : Σ w : Nat, BitVec w)
    (h : k ≠ id) :
    setSig st id v k = st k := by simp [setSig, h]
```

單步定理採「先證具體等式、再推存在式」的兩段式：

```lean
-- 具體等式：simp 展開語義後直接計算出確定的下一狀態
theorem counter8_step_inc_eq (st : State) (cur : BitVec 8)
    (hcnt : st "cnt" = some ⟨8, cur⟩) (hen : st "en" = some ⟨1, 1#1⟩) :
    stepClock counter8 st false =
      some (setSig (setSig (setSig st "next_cnt" ⟨8, cur + 1#8⟩) "cnt_out" ⟨8, cur⟩)
        "cnt" ⟨8, cur + 1#8⟩) := by
  simp [stepClock, updateRegs, counter8, evalCombList, evalExpr, nextRegVal, asBit,
    setSig, hcnt, hen]

-- 存在式：由具體等式取 witness
theorem counter8_step_inc (st : State) (cur : BitVec 8)
    (hcnt : st "cnt" = some ⟨8, cur⟩) (hen : st "en" = some ⟨1, 1#1⟩) :
    ∃ st', stepClock counter8 st false = some st' ∧ st' "cnt" = some ⟨8, cur + 1#8⟩ :=
  ⟨_, counter8_step_inc_eq st cur hcnt hen, by simp [setSig]⟩
```

證明策略備忘：

- `simp` 展開語義（`stepClock`、`updateRegs`、`evalCombList`、`evalExpr`、`nextRegVal`、`asBit`）
  後自動化簡；`setSig` 展開後，訊號名稱不等（`"en" ≠ "next_cnt"` 等）由 `reduceIte`
  對 `String.decEq` 直接判定，不需手寫 `hne` 引理。
- `evalExpr` 必須是 `def`（結構遞迴），不可用 `partial def`——partial 的 equation lemma
  無法被 `simp` 使用。
- 多步歸納（`counter8_run_enabled`）：對 `n` 歸納並 generalize `st`、`cur`；
  歸納步把 `counter8_step_inc_eq` 的具體下一狀態直接作為 IH 的參數（不可用
  `obtain` 引入不透明 witness，否則與具體狀態項失去可判定相等）。
  BitVec 端點等式 `(cur + 1#8) + ofNat 8 n = cur + ofNat 8 (n + 1)` 以
  `BitVec.ofNat_add` / `add_comm` / `add_assoc` 重寫完成。
