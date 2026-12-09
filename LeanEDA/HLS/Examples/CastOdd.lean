/-
LeanEDA / HLS — 任意位寬轉型範例（roadmap3.x v3.5.0）

12 位元輸入 `a`：
- `y`（5 位元）= trunc(a, 5) + 1
- `z`（20 位元）= zext(a, 20) · 3
- 暫存器 `r`（7 位元）每拍累加 trunc(a, 7)；`q`（13 位元）= zext(r, 13) + zext(trunc(a, 9), 13)（巢狀轉型）

5、7、9、12、13、20 位元都不是 Veryl 的標準無號型別寬度，因此全部經 `hoistModule` 提升為中間變數。
-/

import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

def castOdd : RtlModule where
  name := "cast_odd"
  syncReset := true
  ports := [{ name := "a", width := 12, dir := .input },
            { name := "y", width := 5, dir := .output },
            { name := "z", width := 20, dir := .output },
            { name := "q", width := 13, dir := .output }]
  combLogic :=
    [ { target := "y", expr := .bin .add (.trunc (.sig "a") 5) (.const 5 1#5) },
      { target := "z", expr := .bin .mul (.zext (.sig "a") 20) (.const 20 3#20) },
      { target := "q", expr := .bin .add (.zext (.sig "r") 13) (.zext (.trunc (.sig "a") 9) 13) } ]
  regs := [{ name := "r", width := 7, resetVal := 0#7,
             nextExpr := .bin .add (.sig "r") (.trunc (.sig "a") 7) }]

example : checkModule castOdd = none := by decide
example : emitVeryl castOdd |>.isSome := by rfl

end LeanEDA.HLS
