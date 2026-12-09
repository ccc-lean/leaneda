#!/bin/sh
# LeanEDA — 共模擬（roadmap v0.9 / v1.4.2 / §2.7 P0-3）：IR／語義期望值 vs. Veryl 產生的 SystemVerilog（iverilog）
# 用法：./scripts/cosim.sh
# 注意：veryl build 在 build/sim/veryl（複本）內執行，不改寫已追蹤的 build/veryl 產物（§2.7 P1-2）。
set -e
lake build leaneda
.lake/build/bin/leaneda vectors
.lake/build/bin/leaneda mem
.lake/build/bin/leaneda emit
rm -rf build/sim/veryl build/sim/veryl_async
cp -R build/veryl build/sim/veryl
cp -R build/veryl_async build/sim/veryl_async
(cd build/sim/veryl && veryl build > /dev/null)
(cd build/sim/veryl_async && veryl build > /dev/null)
cd build/sim
fail=0
for tb in *_tb.sv; do
  case "$tb" in *_sva_tb.sv) continue ;; esac
  n=${tb%_tb.sv}
  # 同步專案的模組在 veryl/，非同步（reset_type = async_high）在 veryl_async/
  if [ -f "veryl/$n.sv" ]; then src="veryl/$n.sv"; else src="veryl_async/$n.sv"; fi
  if iverilog -g2012 -o "tb_$n" "$tb" "$src" && vvp -n "tb_$n" | grep -q "VECTORS PASS"; then
    echo "PASS $n"
  else
    echo "FAIL $n"; fail=1
  fi
done
exit $fail
