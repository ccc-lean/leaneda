#!/bin/sh
# LeanEDA — 握手斷言檢查（roadmap v1.4.3）：輸出側 valid/ready 斷言，由 Verilator（--assert）執行
# 用法：./scripts/sva.sh   （需 verilator；斷言定義見 LeanEDA/HLS/Sva.lean）
set -e
lake build leaneda
.lake/build/bin/leaneda vectors
.lake/build/bin/leaneda sva
.lake/build/bin/leaneda emit
rm -rf build/sim/veryl
cp -R build/veryl build/sim/veryl
(cd build/sim/veryl && veryl build > /dev/null)
cd build/sim
fail=0
for tb in *_sva_tb.sv; do
  n=${tb%_sva_tb.sv}
  top="${n}_tb"
  verilator --binary --timing --assert -Wno-fatal -Wno-lint -Wno-style \
    --top-module "$top" -Mdir "obj_$n" -o "sva_$n" \
    "$tb" "veryl/$n.sv" "${n}_sva.sv" > /dev/null 2>&1
  if "./obj_$n/sva_$n" > "sva_$n.log" 2>&1 && grep -q "VECTORS PASS" "sva_$n.log" && ! grep -q "Assertion failed" "sva_$n.log"; then
    echo "PASS $n"
  else
    echo "FAIL $n"; fail=1
  fi
done
exit $fail
