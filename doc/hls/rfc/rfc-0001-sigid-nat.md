# RFC-0001：`SigId` 由 `String` 改為 `Nat` 索引

- 狀態：**已決定：方案 C（維持 `String`）；移出 v2.0.0**（決定依據見 §7）
- 對應路線圖：[roadmap2.x.md](../roadmap2.x.md) §2 v2.0.0 的 RFC-1
- 破壞性：是（`State`、`SigId`、所有以字串查表的定理陳述）

## 1. 動機

目前（`LeanEDA/HLS/Basic.lean`）：

```lean
abbrev SigId := String
abbrev State := SigId → Option (Σ w : Nat, BitVec w)
def setSig (st : State) (id : SigId) (val : ...) : State :=
  fun k => if k == id then some val else st k
```

- `setSig` 以閉包鏈表示更新：一次查表的成本與「之後寫入過的訊號數」成正比，且每次比較都是字串相等。
- `evalCombList` 對每個組合目標呼叫一次 `setSig`，一個模組的 `stepClock` 因此會建立深度為 O(訊號數) 的閉包鏈。
- 1.x 的 perf 基準只記錄定理數與輸出大小，**沒有量到執行期成本**；因此「效能」動機目前是推論，尚未量測。

## 2. 現況盤點（2026-12 快照）

| 項目 | 數量 | 說明 |
|---|---|---|
| `LeanEDA/` 中以字串字面值出現的行 | 約 750 | 含 RTL 定義、名稱、測試 |
| 以 `st "name"` 形式查表的陳述 | 約 156 | 主要在 `Fifo4RTL`、`SkidRTL`、`Fsm`、`Hierarchy`、`Vectors` |
| 直接使用 `State` 或 `setSig` 的檔案 | 29 | |
| printer 依賴的名稱 | 全部埠與暫存器名 | 輸出的 Veryl 與 SV 必須逐字相同 |

## 3. 方案

### 方案 A：全面 `Nat` 索引 + 陣列狀態（完整版）

- `SigId := Nat`；每個 `RtlModule` 推導出 `SigTable : Array String`（埠、暫存器、組合目標的名稱）。
- `State := Array (Option (Σ w, BitVec w))`，`setSig` 變為陣列更新。
- 名稱 ↔ 索引的雙射引理 `sigTable_inj`，printer 以 `SigTable` 反查名稱。
- 所有 `st "name"` 改為 `st (idx "name")`，或以 `sigOf` 宏在編譯期解析字面值。

優點：查表 O(1)，閉包鏈消失，符合 roadmap1.x §5 的原始動機。
缺點：約 156 處查表與 750 行字面值需要改寫；`hierarchy` 的 `renameSig` 與 `cstOf` 需要重寫；`Vectors`、`Printer` 與 CLI 的名稱路徑都要經 `SigTable`。

### 方案 B：保留 `String`，以編譯期解析的 `SigId` 包裝

- `SigId` 為結構 `{ name : String, idx : Nat }`，相等性比較只比 `idx`（`idx` 由模組內的唯一編號產生）。
- `State` 仍為函數，但鍵為 `Nat`；字面值由 `sig!"in_valid"` 之類的巨集在編譯期對應到索引。
- 查表成本降為 `Nat` 比較，但閉包鏈仍在。

優點：改動面較小，名稱保留在型別中。
缺點：閉包鏈未消除；`Nat` 索引的一致性（不同模組間的同名訊號）需額外約定；巨集是新的 TCB 成分。

### 方案 C：不改（維持 `String`）

- 以 `HashMap` 快取或僅在 `Vectors`／cosim 這類大批量路徑最佳化。
- 不改變任何定理；效能問題只在實際量測後才處理。

## 4. 建議

**建議先做量測再決定，不要先承諾 v2.0.0 納入。** 具體步驟：

1. 以 `fifo4Rtl` 與 `pathRtl` 為對象，量測目前 `stepClock` 的執行時間（`#eval` 迴圈 1000 步，或以 `lake exe` 的基準程式），作為基線。
2. 做方案 A 的最小切片（只在 `fifo4Rtl` 與其 `FRel` 引理上試做），記錄：改寫的行數、證明失敗的次數、執行時間變化。
3. 若執行時間改善 < 20% **或** 改寫行數超過 1.x 同等規模的 1/3，則**退回方案 C**，並在路線圖 v2.0.0 移除本項（路線圖已有此備援）。

若只為了可讀性與型別安全，方案 B 是較低風險的替代。

## 5. 相容性與遷移

- 所有公開定理（`fifo4Rtl_refine`、`skidRtl_refine` 等）的陳述會改變；遷移指南須列出每個改名。
- Veryl 與 SystemVerilog 的輸出必須以 golden 比對保持逐字相同（`scripts/check_examples.sh` 的輸出 diff）。
- cosim、SVA、LEC 的結果不得改變（以 `build/sim` 與 `build/lec` 的比對為準）。

## 6. 待決定

1. 採用 A、B、C 哪一個？（建議：先做 §4 的量測，再由量測結果決定）
2. 若採 A：`SigTable` 由誰產生——每個 `RtlModule` 自動推導，或要求作者宣告？

## 7. 決定（v2.0.0 實作時）

量測（`scratchpad/bench.lean`、`scratchpad/repr.lean`，2026-12-09）：

| 量測 | 結果 |
|---|---|
| `pathRtl 8` 的 `simVectors`（現行 String 閉包狀態） | 2000 拍 2849 ms；8000 拍 11716 ms（約 1.4 ms/拍） |
| 合成基準：14 訊號、每拍寫入 14 次並讀回 14 次，String 閉包 vs Nat 陣列 | 200000 拍：9221 ms vs 1009 ms（狀態操作本身約 9 倍） |

判讀：狀態操作的加速是確定的，但它只佔整體執行時間的一部分（`evalExpr` 的遞迴與位寬檢查也佔時間）。
端到端的加速需要方案 A 的完整改寫才能量到，而該改寫涉及約 156 處查表與 750 行字面值。
RFC 的門檻是「端到端 < 20% 或改寫量超過 1.x 的三分之一即退回方案 C」；在沒有端到端量測的情況下，
無法證明通過門檻，因此採方案 C，並把本項移至 v2.x 候選清單，待有明確效能需求時再以 spike 量測。

## 8. 重新評估（roadmap3.x v3.5.0，2026-12-09）

重開門檻：最大範例的 cosim 向量產生（256 拍）超過 10 秒。

| 範例 | 規模 | `leaneda vectors`（256 拍，含程式啟動） |
|---|---|---|
| `mlp`（v3.4，完全展開的 4→6→3 MLP） | 約 160 個 DFG 節點 | 1.42 s |
| `fifo_n6` | 小 | 1.35 s |
| `tdot4` | 小 | 0.93 s |

結論：未達門檻，維持方案 C（不改 `SigId`）。最大設計與小設計的時間差距不到 0.1 秒，代表目前主要成本是程式啟動，
不是 String 狀態查表。
