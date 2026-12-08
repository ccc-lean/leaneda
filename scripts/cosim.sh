#!/bin/sh
# LeanEDA — 共模擬（roadmap v0.9）：IR 期望值 vs. Verilog 模擬器
# 用法：./scripts/cosim.sh   （需 iverilog 或 verilator；未安裝時僅產生向量）
set -e
lake build leaneda
.lake/build/bin/leaneda vectors
.lake/build/bin/leaneda emit
cd build/sim
if command -v iverilog >/dev/null 2>&1; then
  iverilog -g2012 -o tb counter8_tb.sv ../veryl/counter8.sv
  ./tb > observed.txt
  diff counter8.expected observed.txt && echo "COSIM PASS" || { echo "COSIM FAIL"; exit 1; }
elif command -v verilator >/dev/null 2>&1; then
  echo "verilator flow: 請以 --binary 包裝 testbench（未自動化）"
else
  echo "未安裝模擬器（iverilog / verilator）；已產生 testbench 與期望值向量。"
fi
