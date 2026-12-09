#!/bin/sh
# LeanEDA — 等價性檢查（roadmap §4.2 LEC；roadmap3.x v3.5.0 加入無界證明）：
# Veryl 產生的 SystemVerilog（Printer）與獨立的 IR→Verilog 參考網表（IRVerilog）比對。
#   1. 無界：yosys equiv_make + equiv_simple + equiv_induct（<name>.eq.ys）→「LEC PROVEN」
#   2. 若 1 未完成：有界 miter + SAT 40 拍，零初始狀態（<name>.ys）→「LEC PASS (bounded 40)」
# 另外做一次突變檢查：故意改壞 fifo_n6 的參考網表，equiv 流程必須失敗，以確認流程不是空洞地通過。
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
proven=0
bounded=0
for ys in *.eq.ys; do
  n=${ys%.eq.ys}
  if "$YOSYS" -s "$ys" 2>&1 | grep -q "Equivalence successfully proven"; then
    echo "LEC PROVEN $n"; proven=$((proven + 1))
  elif "$YOSYS" -s "$n.ys" 2>&1 | grep -q "no model found: SUCCESS"; then
    echo "LEC PASS (bounded 40) $n"; bounded=$((bounded + 1))
  else
    echo "LEC FAIL $n"; fail=1
  fi
done
# 突變檢查
mkdir -p mut
sed 's/assign w__1 = fv0 & out_ready;/assign w__1 = fv0 | out_ready;/' fifo_n6_ref.v > mut/fifo_n6_ref.v
if cmp -s fifo_n6_ref.v mut/fifo_n6_ref.v; then
  echo "MUTATION SKIPPED (pattern not found)"; fail=1
else
  sed 's#read_verilog fifo_n6_ref.v#read_verilog mut/fifo_n6_ref.v#' fifo_n6.eq.ys > mut/fifo_n6.eq.ys
  if "$YOSYS" -s mut/fifo_n6.eq.ys 2>&1 | grep -q "Equivalence successfully proven"; then
    echo "MUTATION NOT DETECTED"; fail=1
  else
    echo "MUTATION DETECTED fifo_n6"
  fi
fi
echo "proven $proven, bounded $bounded"
exit $fail
