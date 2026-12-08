/-
LeanEDA / HLS — 良構檢查測試（roadmap v0.2）

四類錯誤各一個負向測試 + 正向模組測試。
全部為具體計算，以 rfl 驗證（kernel 求值）。
-/

import LeanEDA.HLS.Examples.Counter
import LeanEDA.HLS.Examples.ShiftReg
import LeanEDA.HLS.Hierarchy

namespace LeanEDA.HLS

/-- 正向：counter8 良構。 -/
example : checkModule counter8 = none := by rfl

/-- 正向：shiftreg2 良構。 -/
example : checkModule shiftreg2 = none := by rfl

/-- 負向 1：組合迴圈（a 讀取 a）。 -/
def badLoop : RtlModule where
  name := "bad_loop"
  combLogic := [ { target := "a", expr := .bin .add (.sig "a") (.const 8 0#8) } ]

example : checkModule badLoop = some (.combLoop "a") := by rfl

/-- 負向 2：未定義訊號（讀取不存在的 x）。 -/
def badUndefined : RtlModule where
  name := "bad_undefined"
  combLogic := [ { target := "a", expr := .sig "x" } ]

example : checkModule badUndefined = some (.undefinedSig "x") := by rfl

/-- 負向 3：雙重驅動（同一組合目標賦值兩次）。 -/
def badDouble : RtlModule where
  name := "bad_double"
  combLogic := [
    { target := "a", expr := .const 8 0#8 },
    { target := "a", expr := .const 8 1#8 }
  ]

example : checkModule badDouble = some (.nameConflict "a") := by rfl

/-- 負向 4：暫存器位寬不符（nextExpr 為 4 bit，暫存器為 8 bit）。 -/
def badWidth : RtlModule where
  name := "bad_width"
  regs := [
    { name := "r", width := 8, resetVal := 0#8,
      nextExpr := .trunc (.const 8 0#8) 4 }
  ]

example : checkModule badWidth = some (.regWidthMismatch "r") := by rfl

/-- 負向 5：組合目標與輸入埠同名。 -/
def badTarget : RtlModule where
  name := "bad_target"
  ports := [ { name := "en", width := 1, dir := .input } ]
  combLogic := [ { target := "en", expr := .const 1 1#1 } ]

example : checkModule badTarget = some (.nameConflict "en") := by rfl

/-- 負向 6（v1.2.2）：mux 條件式含 mux（先前漏檢，會輸出 `<nested-mux>`）。 -/
def badMuxCond : RtlModule where
  name := "bad_mux_cond"
  ports := [ { name := "x", width := 1, dir := .input },
             { name := "y", width := 1, dir := .input },
             { name := "z", width := 8, dir := .input },
             { name := "o", width := 8, dir := .output } ]
  combLogic := [ { target := "o",
                   expr := .mux (.mux (.sig "x") (.sig "y") (.sig "x")) (.sig "z") (.sig "z") } ]

example : checkModule badMuxCond = some .nestedMux := by rfl

/-- 負向 7（v1.2.2）：非同步 reset 尚未支援，拒絕。 -/
def badAsyncReset : RtlModule where
  name := "bad_async_reset"
  syncReset := false

example : checkModule badAsyncReset = some .unsupportedReset := by rfl

/-- 良構是輸出的前置條件：不良構模組 emitVeryl = none。 -/
example : emitVeryl badLoop = none := by rfl

end LeanEDA.HLS
