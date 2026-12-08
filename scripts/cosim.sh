#!/bin/sh
# LeanEDA — 共模擬（roadmap v0.9 / v1.4.2）：IR 期望值 vs. Veryl 產生的 SystemVerilog（iverilog）
# 用法：./scripts/cosim.sh   （需 iverilog；對全部範例逐一比對）
set -e
lake build leaneda
.lake/build/bin/leaneda vectors
.lake/build/bin/leaneda emit
(cd build/veryl && veryl build > /dev/null)
cd build/sim
fail=0
for tb in *_tb.sv; do
  case "$tb" in *_sva_tb.sv) continue ;; esac
  n=${tb%_tb.sv}
  if iverilog -g2012 -o "tb_$n" "$tb" "../veryl/$n.sv" && vvp -n "tb_$n" | grep -q "VECTORS PASS"; then
    echo "PASS $n"
  else
    echo "FAIL $n"; fail=1
  fi
done
exit $fail
