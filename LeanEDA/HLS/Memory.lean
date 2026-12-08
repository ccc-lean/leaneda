/-
LeanEDA / HLS — 記憶體模型（roadmap v0.6 / v1.2）

`MemContents` 以函數（位址 → 資料）建模記憶體內容；
`memWrite` / `memRead` 為同步讀寫語義，附讀後寫一致性定理。
雙埠記憶體（v1.2）：`memDPStep` write-first 衝突語義 + 定理。
Veryl lowering：`emitMemSP` / `emitMemDP`
（記憶體讀寫尚不在 `CombExpr` 運算式語言內，為 IR 擴充點）。
-/

import LeanEDA.HLS.DSL

namespace LeanEDA.HLS

/-- 記憶體內容：位址 → 資料。 -/
def MemContents (aw dw : Nat) := BitVec aw → BitVec dw

/-- 同步寫入：指定位址更新為 d，其餘不變。 -/
def memWrite {aw dw : Nat} (m : MemContents aw dw) (addr : BitVec aw) (d : BitVec dw) :
    MemContents aw dw :=
  fun a => if a == addr then d else m a

/-- 讀取。 -/
def memRead {aw dw : Nat} (m : MemContents aw dw) (addr : BitVec aw) : BitVec dw :=
  m addr

/-- 寫後讀一致：寫入後同位址讀出即為寫入值。 -/
theorem memWrite_read {aw dw : Nat} (m : MemContents aw dw) (addr : BitVec aw) (d : BitVec dw) :
    memRead (memWrite m addr d) addr = d := by
  simp [memRead, memWrite]

/-- 寫入不影響其他位址。 -/
theorem memWrite_ne {aw dw : Nat} (m : MemContents aw dw) (addr : BitVec aw) (d : BitVec dw)
    (a : BitVec aw) (h : a ≠ addr) :
    memRead (memWrite m addr d) a = memRead m a := by
  simp [memRead, memWrite, h]

/-- 單埠同步記憶體的 Veryl lowering（`always_ff (clk)` 無 reset，記憶體陣列）。 -/
def emitMemSP (aw dw : Nat) (depth : Nat) (name : String) : String :=
  let ports :=
    "    clk: input clock,\n    rst: input reset,\n"
      ++ s!"    addr: input logic<{aw}>,\n    wdata: input logic<{dw}>,\n"
      ++ "    we: input logic,\n    rdata: output logic<" ++ s!"{dw}" ++ ">"
  let body :=
    s!"    var mem: logic<{dw}>[{depth}];\n\n"
      ++ "    always_ff (clk) {\n        if we {\n            mem[addr] = wdata;\n        }\n    }\n"
      ++ "    always_comb {\n        rdata = mem[addr];\n    }"
  "module " ++ name ++ " (\n" ++ ports ++ "\n) {\n" ++ body ++ "\n}\n"

/-! ## 雙埠記憶體（roadmap v1.2 §2.2） -/

/--
雙埠記憶體一步：寫埠（`we` / `pa` / `pd`）+ 讀埠（`pb`）。
衝突（`we ∧ pa == pb`）採 **write-first**：讀出寫入值。
回傳（新內容, 讀埠讀出值）。
-/
def memDPStep {aw dw : Nat} (m : MemContents aw dw)
    (we : Bool) (pa : BitVec aw) (pd : BitVec dw) (pb : BitVec aw) :
    MemContents aw dw × BitVec dw :=
  (if we then memWrite m pa pd else m,
   if we && pa == pb then pd else m pb)

/-- 無衝突時讀出舊內容。 -/
theorem memDP_noConflict {aw dw : Nat} (m : MemContents aw dw)
    (pa : BitVec aw) (pd : BitVec dw) (pb : BitVec aw) :
    (memDPStep m false pa pd pb).2 = m pb := by
  simp [memDPStep]

/-- 衝突時 write-first：讀出寫入值。 -/
theorem memDP_conflict {aw dw : Nat} (m : MemContents aw dw)
    (pa : BitVec aw) (pd : BitVec dw) :
    (memDPStep m true pa pd pa).2 = pd := by
  simp [memDPStep]

/-- 寫埠仍具寫後讀一致（讀埠位址 == 寫埠位址）。 -/
theorem memDP_write_read {aw dw : Nat} (m : MemContents aw dw)
    (pa : BitVec aw) (pd : BitVec dw) (pb : BitVec aw) (h : (pa == pb) = true) :
    (memDPStep m true pa pd pb).2 = pd := by
  simp [memDPStep, h]

/--
雙埠記憶體 Veryl lowering：寫埠（we/waddr/wdata）+ 讀埠（raddr/rdata），
write-first 衝突語義（讀位址 == 寫位址且 we 時讀出寫入值）。
-/
def emitMemDP (aw dw : Nat) (depth : Nat) (name : String) : String :=
  let ports :=
    "    clk: input clock,\n    rst: input reset,\n"
      ++ s!"    waddr: input logic<{aw}>,\n    wdata: input logic<{dw}>,\n"
      ++ "    we: input logic,\n"
      ++ s!"    raddr: input logic<{aw}>,\n    rdata: output logic<{dw}>"
  let body :=
    s!"    var mem: logic<{dw}>[{depth}];\n\n"
      ++ "    always_ff (clk) {\n        if we {\n            mem[waddr] = wdata;\n        }\n    }\n"
      ++ "    always_comb {\n"
      ++ "        if we && (raddr == waddr) {\n            rdata = wdata;\n"
      ++ "        } else {\n            rdata = mem[raddr];\n        }\n    }"
  "module " ++ name ++ " (\n" ++ ports ++ "\n) {\n" ++ body ++ "\n}\n"

end LeanEDA.HLS
