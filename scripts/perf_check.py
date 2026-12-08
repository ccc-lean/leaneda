#!/usr/bin/env python3
"""效能／規模回歸追蹤（roadmap §4.3）。

記錄兩類確定性指標（不計時，避免 CI 雜訊）：
- 證明面積：每個 LeanEDA/HLS/*.lean 的 theorem / lemma 數與行數；
- 輸出大小：build/veryl/*.veryl 的位元組數（需先執行 leaneda emit）。

基準檔：doc/hls/perf-baseline.json。
- 輸出大小成長超過 GROWTH_LIMIT（預設 20%）→ 失敗（退出碼 1）；
- 定理數減少 → 失敗（證明不得被靜默刪除；刻意刪除時以 --update 更新基準並於 CHANGELOG 說明）。
用法：python3 scripts/perf_check.py [--update]
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
HLS = ROOT / "LeanEDA" / "HLS"
VERYL = ROOT / "build" / "veryl"
BASE = ROOT / "doc" / "hls" / "perf-baseline.json"
GROWTH_LIMIT = 0.20
THM = re.compile(r"^\s*(theorem|lemma)\s", re.MULTILINE)


def measure():
    proofs = {}
    for f in sorted(HLS.rglob("*.lean")):
        text = f.read_text(encoding="utf-8")
        key = str(f.relative_to(ROOT))
        proofs[key] = {"theorems": len(THM.findall(text)), "lines": text.count("\n")}
    veryl = {}
    if VERYL.exists():
        for f in sorted(VERYL.glob("*.veryl")):
            veryl[f.stem] = f.stat().st_size
    return {"proofs": proofs, "veryl_bytes": veryl}


def main() -> int:
    cur = measure()
    if "--update" in sys.argv:
        BASE.write_text(json.dumps(cur, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"wrote {BASE.relative_to(ROOT)}")
        return 0
    if not BASE.exists():
        print("無基準檔：請先執行 python3 scripts/perf_check.py --update")
        return 1
    base = json.loads(BASE.read_text(encoding="utf-8"))
    failures = []
    for name, b in base.get("veryl_bytes", {}).items():
        c = cur["veryl_bytes"].get(name)
        if c is None:
            failures.append(f"輸出缺失：{name}.veryl")
        elif b and (c - b) / b > GROWTH_LIMIT:
            failures.append(f"輸出成長 {100 * (c - b) / b:.0f}%：{name}.veryl（{b} → {c} bytes）")
    for name, b in base.get("proofs", {}).items():
        c = cur["proofs"].get(name)
        if c is None:
            failures.append(f"檔案缺失（定理可能被移除）：{name}")
        elif c["theorems"] < b["theorems"]:
            failures.append(f"定理數減少：{name}（{b['theorems']} → {c['theorems']}）")
    total_b = sum(v["theorems"] for v in base.get("proofs", {}).values())
    total_c = sum(v["theorems"] for v in cur["proofs"].values())
    print(f"定理總數 {total_b} → {total_c}；輸出模組 {len(cur['veryl_bytes'])} 個")
    for msg in failures:
        print("FAIL:", msg)
    if failures:
        return 1
    print("PASS：無回歸")
    return 0


if __name__ == "__main__":
    sys.exit(main())
