# leaneda
An EDA in Lean.  (HLS=>Veryl)

- HLS 語言設計規格書：[doc/hls/spec.md](doc/hls/spec.md)
- 版本路線圖：[doc/hls/roadmap.md](doc/hls/roadmap.md)
- 建置：`lake build`（需 Lean 4.36+）；Veryl 驗證：`veryl check`（Veryl 0.23+）

## Status: v1.0.0

- HLS DSL → 證明 → Veryl 全鏈路（見 `doc/hls/API.md`）
- CLI: `lake build leaneda && .lake/build/bin/leaneda check|emit|report|vectors`
