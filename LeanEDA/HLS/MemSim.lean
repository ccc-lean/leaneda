/-
LeanEDA / HLS — 記憶體的語義對照（roadmap §2.7 P0-3）

`emitMemSP` / `emitMemDP`（Veryl 字串）與語義 `memWrite` / `memRead` / `memDPStep` 之間的
共模擬：以語義逐週期計算期望讀出值，與 Veryl 產生的 SystemVerilog（iverilog / veryl build）比對。

- 單埠（SP）：讀出為邊緣前的內容（與 `memRead m addr` 一致）；寫入於邊緣生效。
- 雙埠（DP）：寫後讀（write-first）衝突時讀出寫入值（與 `memDPStep` 一致）。
- 前 `2^aw` 週期依序寫入所有位址，之後的比對才有意義（避免未初始化的 X）。
-/

import LeanEDA.HLS.Memory
import LeanEDA.HLS.Vectors

namespace LeanEDA.HLS

/-- 單埠記憶體的埠（順序同 emitMemSP：addr, wdata, we → rdata）。 -/
def memSPPorts (aw dw : Nat) : RtlModule where
  name := "mem_sp"
  ports := [ { name := "addr",  width := aw, dir := .input },
             { name := "wdata", width := dw, dir := .input },
             { name := "we",    width := 1,  dir := .input },
             { name := "rdata", width := dw, dir := .output } ]

/-- 雙埠記憶體的埠（順序同 emitMemDP：waddr, wdata, we, raddr → rdata）。 -/
def memDPPorts (aw dw : Nat) : RtlModule where
  name := "mem_dp"
  ports := [ { name := "waddr", width := aw, dir := .input },
             { name := "wdata", width := dw, dir := .input },
             { name := "we",    width := 1,  dir := .input },
             { name := "raddr", width := aw, dir := .input },
             { name := "rdata", width := dw, dir := .output } ]

/-- 單埠刺激：前 2^aw 週期依序寫入位址 t；之後確定性隨機。 -/
def spStim (aw dw t : Nat) : Bool × BitVec aw × BitVec dw :=
  if t < 2 ^ aw then
    (true, BitVec.ofNat aw t, BitVec.ofNat dw (stimVal t 1 dw))
  else
    (stimVal t 2 1 == 1, BitVec.ofNat aw (stimVal t 0 aw), BitVec.ofNat dw (stimVal t 1 dw))

/-- 單埠語義模擬：每列 = [addr, wdata, we, rdata]（順序同埠宣告；rdata 為邊緣前讀出）。 -/
def simSPAux (aw dw : Nat) : Nat → Nat → MemContents aw dw → List (List Nat) → List (List Nat)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, t, m, acc =>
    let (we, a, d) := spStim aw dw t
    let rd := memRead m a
    let row : List Nat := [a.toNat, d.toNat, if we then 1 else 0, rd.toNat]
    simSPAux aw dw fuel (t + 1) (if we then memWrite m a d else m) (row :: acc)

/-- 單埠模擬（初始內容全 0）。 -/
def simSP (aw dw cycles : Nat) : List (List Nat) :=
  simSPAux aw dw cycles 0 (fun _ => 0#dw) []

/-- 雙埠刺激：前 2^aw 週期依序寫入位址 t 並讀取 t；之後確定性隨機，約 1/2 週期讀寫同位址（衝突）。 -/
def dpStim (aw dw t : Nat) : Bool × BitVec aw × BitVec dw × BitVec aw :=
  if t < 2 ^ aw then
    (true, BitVec.ofNat aw t, BitVec.ofNat dw (stimVal t 1 dw), BitVec.ofNat aw t)
  else
    let wa := BitVec.ofNat aw (stimVal t 0 aw)
    let ra := if stimVal t 4 1 == 1 then wa else BitVec.ofNat aw (stimVal t 3 aw)
    (stimVal t 2 1 == 1, wa, BitVec.ofNat dw (stimVal t 1 dw), ra)

/-- 雙埠語義模擬：每列 = [waddr, wdata, we, raddr, rdata]（順序同埠宣告；write-first）。 -/
def simDPAux (aw dw : Nat) : Nat → Nat → MemContents aw dw → List (List Nat) → List (List Nat)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, t, m, acc =>
    let (we, wa, d, ra) := dpStim aw dw t
    let (m', rd) := memDPStep m we wa d ra
    let row : List Nat := [wa.toNat, d.toNat, if we then 1 else 0, ra.toNat, rd.toNat]
    simDPAux aw dw fuel (t + 1) m' (row :: acc)

/-- 雙埠模擬（初始內容全 0）。 -/
def simDP (aw dw cycles : Nat) : List (List Nat) :=
  simDPAux aw dw cycles 0 (fun _ => 0#dw) []

end LeanEDA.HLS
