#!/bin/sh
# LeanEDA — 驗證所有範例的 Veryl 輸出（roadmap v0.2 / 不變式 I3）
set -e
lake env lean --run scripts/EmitExamples.lean
cd build/veryl
veryl check
cd ../veryl_async
veryl check
