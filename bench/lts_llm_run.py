#!/usr/bin/env python3
"""Run leanaudit's LLM layer (blind reading, then comparison) on `lts_llm_prep.py` items.

    python bench/lts_llm_run.py items.jsonl --out results.jsonl [--jobs 3] [--llm-cmd CMD]
    python bench/lts_llm_run.py items.jsonl --out results.jsonl --summary-only

Resumable: ids already in the output are skipped. The summary gives, per source and label,
the share graded MAJOR and the share not MATCH, with Wilson 95% intervals.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import leanaudit  # noqa: E402

LEAN_CMD = ('claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" '
            '--system-prompt "You are a careful research mathematician who reads Lean 4."')


def wilson(k: int, n: int) -> str:
    if not n:
        return "-"
    p, z = k / n, 1.96
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return f"{100 * (c - h):.0f}–{100 * (c + h):.0f}%"


def summary(res: list[dict]) -> None:
    for src in sorted({r["source"] for r in res}) + ["all"]:
        for lab in ("flagged", "confirmed"):
            s = [r for r in res if r["label"] == lab and src in ("all", r["source"])]
            n = len(s)
            c = Counter(r["match"] for r in s)
            nm = n - c["MATCH"]
            print(f"{src:5} {lab:9} n={n:4}  MAJOR {c['MAJOR']:4} ({100 * c['MAJOR'] / (n or 1):4.1f}%, "
                  f"{wilson(c['MAJOR'], n)})  not MATCH {nm:4} ({100 * nm / (n or 1):4.1f}%, {wilson(nm, n)})  "
                  f"{dict(c)}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("items", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--llm-cmd", default=LEAN_CMD)
    ap.add_argument("--summary-only", action="store_true")
    a = ap.parse_args()
    if not a.summary_only:
        items = [json.loads(l) for l in a.items.read_text(encoding="utf-8").splitlines() if l.strip()]
        done = set()
        if a.out.exists():
            done = {json.loads(l)["id"] for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()}
        todo = [it for it in items if it["id"] not in done]
        print(f"{len(todo)} of {len(items)} items to run, {2 * len(todo)} model calls", file=sys.stderr)

        def one(it: dict) -> dict:
            stmt = f"{it['body']}\n\nThe claim is `main`. As elaborated by Lean:\n{it['elaborated']}"
            out = leanaudit.backtranslate(a.llm_cmd, {"statement": stmt, "theoremName": "main"}, it["english"])
            res = {k: it[k] for k in ("id", "label", "source")}
            res.update(match=out.get("match", "UNCLEAR"), why=out.get("why", ""), reading=out.get("reading", ""))
            note = "" if res["match"] != "UNCLEAR" else " " + (res["why"] or res["reading"])[:120].replace("\n", " ")
            print(it["id"], it["label"], res["match"] + note, file=sys.stderr, flush=True)
            return res

        with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "a", encoding="utf-8") as fh:
            for res in ex.map(one, todo):
                if res["reading"].startswith("(command failed") or res["match"] == "UNCLEAR":
                    continue                       # not recorded: a rerun retries it
                fh.write(json.dumps(res, ensure_ascii=False) + "\n")
                fh.flush()
        if leanaudit.USAGE_LIMIT.is_set():
            print("stopped: the model hit its usage limit. Rerun later to resume.", file=sys.stderr)
    summary([json.loads(l) for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()])


if __name__ == "__main__":
    main()
