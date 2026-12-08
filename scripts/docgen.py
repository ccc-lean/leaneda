#!/usr/bin/env python3
"""API 參考自動產生（roadmap §4.3）：從 LeanEDA/HLS/*.lean 的 docstring 產生 doc/hls/api-ref.md。

用法：python3 scripts/docgen.py            # 寫入 doc/hls/api-ref.md
      python3 scripts/docgen.py --check    # 與現有檔案比對，不一致則非零退出（供 CI 使用）
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "LeanEDA" / "HLS"
OUT = ROOT / "doc" / "hls" / "api-ref.md"

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(def|theorem|lemma|structure|inductive|abbrev|class|instance)\s+([^\s:({\[]+)")
DOC_START = "/--"


def module_name(path: pathlib.Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def collect(path: pathlib.Path):
    """回傳 [(kind, name, doc 首行)]；僅列出有 docstring 的宣告。"""
    lines = path.read_text(encoding="utf-8").split("\n")
    items = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith(DOC_START):
            doc_lines = []
            j = i
            # 收集到 -/ 為止
            while j < len(lines) and "-/" not in lines[j]:
                doc_lines.append(lines[j])
                j += 1
            if j < len(lines):
                doc_lines.append(lines[j])
            doc_text = " ".join(l.strip() for l in doc_lines)
            doc_text = doc_text.replace(DOC_START, "").replace("-/", "").strip()
            first = doc_text.split("。")[0].split(". ")[0].strip()
            # 下一個非空行應為宣告
            k = j + 1
            while k < len(lines) and lines[k].strip() == "":
                k += 1
            if k < len(lines):
                m = DECL.match(lines[k])
                if m:
                    items.append((m.group(1), m.group(2), first))
            i = j + 1
        else:
            i += 1
    return items


def render() -> str:
    out = [
        "# LeanEDA HLS — API 參考（自動產生）",
        "",
        "由 `scripts/docgen.py` 從 `LeanEDA/HLS/*.lean` 的 docstring 產生；請勿手動編輯。",
        "只列出有 docstring 的宣告；穩定性等級見 [API.md](API.md)。",
        "",
    ]
    files = sorted(SRC.rglob("*.lean"))
    for f in files:
        items = collect(f)
        if not items:
            continue
        out.append(f"## `{module_name(f)}`")
        out.append("")
        out.append("| 種類 | 宣告 | 說明 |")
        out.append("|---|---|---|")
        for kind, name, doc in items:
            out.append(f"| {kind} | `{name}` | {doc.replace('|', '\\|')} |")
        out.append("")
    return "\n".join(out) + "\n"


def main() -> int:
    text = render()
    if "--check" in sys.argv:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != text:
            print("api-ref.md 已過時：請執行 python3 scripts/docgen.py")
            return 1
        print("api-ref.md 最新")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)} ({text.count(chr(10))} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
