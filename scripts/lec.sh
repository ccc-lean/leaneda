#!/bin/sh
# LeanEDA — 等價性檢查（roadmap §4.2 LEC）：Veryl 產生的 SystemVerilog（Printer）
# 與獨立的 IR→Verilog 參考網表（IRVerilog）以 yosys miter + SAT（有界 40 拍，零初始狀態）比對。
# 需要：yosys（若 Homebrew 的 yosys 無法載入，可用 YOSYS 環境變數指定可執行檔）。
set -e
YOSYS=${YOSYS:-yosys}
lake build leaneda
.lake/build/bin/leaneda emit
rm -rf build/sim/veryl
mkdir -p build/sim
cp -R build/veryl build/sim/veryl
(cd build/sim/veryl && veryl build > /dev/null)
.lake/build/bin/leaneda lec
cd build/lec
fail=0
for ys in *.ys; do
  n=${ys%.ys}
  if "$YOSYS" -s "$ys" 2>&1 | grep -q "no model found: SUCCESS"; then
    echo "LEC PASS $n"
  else
    echo "LEC FAIL $n"; fail=1
  fi
done
exit $fail
