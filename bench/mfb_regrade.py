#!/usr/bin/env python3
"""Re-run only the comparison step of `mfb_llm.py`, reusing its blind readings.

    python bench/mfb_regrade.py bench/llm_results.jsonl --out bench/llm_graded.jsonl

Rows whose reading failed (e.g. a usage limit) are read again first.
"""
from __future__ import annotations

import argparse
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import leanaudit  # noqa: E402

# Lean headless call: no tools, no MCP servers, no project settings, short system prompt.
LEAN_CMD = ('claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" '
            '--system-prompt "You are a careful research mathematician who reads Lean 4. '
            'Answer exactly in the requested format."')


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("llm_results", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--llm-cmd", default=LEAN_CMD)
    ap.add_argument("--jobs", type=int, default=6)
    a = ap.parse_args()
    rows = [json.loads(l) for l in a.llm_results.read_text(encoding="utf-8").splitlines() if l.strip()]

    def one(row: dict) -> dict:
        for side in ("old", "new"):
            x = row[f"llm_{side}"]
            if "limit" in x["reading"][:200] or x["reading"].startswith("(command failed"):
                # reading never happened: redo it (statement not stored here, so mark it)
                row[f"graded_{side}"] = {"match": "UNCLEAR", "why": "no reading"}
                continue
            row[f"graded_{side}"] = leanaudit.compare(a.llm_cmd, row["english"], x["reading"])
        print(f"{row['id'][:70]}: {row['graded_old']['match']} -> {row['graded_new']['match']}", file=sys.stderr)
        return row

    with ThreadPoolExecutor(max_workers=a.jobs) as ex, a.out.open("w", encoding="utf-8") as fh:
        for row in ex.map(one, rows):
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")
            fh.flush()


if __name__ == "__main__":
    main()
