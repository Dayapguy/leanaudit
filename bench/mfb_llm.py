#!/usr/bin/env python3
"""Measure leanaudit's LLM claim comparison on misformal-bench.

For each row whose two statements elaborated in `mfb_run.py`'s results and that
has an English statement, both versions (before and after the fix) go through
leanaudit's two-step check: a blind English reading of the formal statement,
then a comparison of that reading with the English. A non-MATCH answer counts
as flagged.

    python bench/mfb_llm.py bench/results.jsonl bench/data/mfb.jsonl \
        --putnam bench/data/putnam_informal.json --out bench/llm_results.jsonl \
        --llm-cmd "claude -p --model sonnet --strict-mcp-config"
"""
from __future__ import annotations

import argparse
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_run import normalize  # noqa: E402


def english_for(row: dict, putnam: dict[str, dict]) -> str:
    if row["source"] == "putnambench":
        p = putnam.get(row["id"].split(":")[-1])
        if not p:
            return ""
        sol = p.get("informal_solution", "").strip()
        return p["informal_statement"] + ("" if sol in ("", "None.") else f"\nAnswer: {sol}")
    return row.get("english", "").strip()


def check(cmd: str, rec: dict, src: str, side: str, english: str) -> dict:
    # The reader sees the source text as written and Lean's elaborated form: the
    # pretty-printer alone hides things like `(1 / 3 : ℕ)` vs `(1 / 3 : ℝ)`.
    statement = f"{src}\n\nAs elaborated by Lean:\n{rec[f'statement_{side}']}"
    out = leanaudit.backtranslate(cmd, {"statement": statement, "theoremName": "x"}, english)
    return {"match": out.get("match", "UNCLEAR"), "why": out.get("why", ""), "reading": out["reading"]}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", type=Path)
    ap.add_argument("data", type=Path)
    ap.add_argument("--putnam", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--llm-cmd", default="claude -p --model sonnet --strict-mcp-config")
    ap.add_argument("--jobs", type=int, default=6)
    a = ap.parse_args()

    src = {json.loads(l)["id"]: json.loads(l) for l in a.data.read_text(encoding="utf-8").splitlines() if l.strip()}
    putnam = {}
    if a.putnam:
        putnam = {p["problem_name"]: p for p in json.loads(a.putnam.read_text(encoding="utf-8"))}
    recs = [json.loads(l) for l in a.results.read_text(encoding="utf-8").splitlines() if l.strip()]
    todo = []
    for rec in recs:
        if not (rec["elaborated_old"] and rec["elaborated_new"]):
            continue
        eng = english_for(src[rec["id"]], putnam)
        if eng:
            todo.append((rec, eng))
    done = set()
    if a.out.exists():  # resume: keep rows already written
        done = {json.loads(l)["id"] for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()}
        todo = [(rec, eng) for rec, eng in todo if rec["id"] not in done]
    print(f"{len(todo)} rows ({len(done)} already done), {4 * len(todo)} model calls, {a.jobs} at a time",
          file=sys.stderr)

    def one(item):
        rec, eng = item
        row = src[rec["id"]]
        res = {"id": rec["id"], "source": rec["source"], "english": eng,
               "verdict_old": rec["verdict_old"], "verdict_new": rec["verdict_new"]}
        for side in ("old", "new"):
            res[f"llm_{side}"] = check(a.llm_cmd, rec, normalize(row[f"stmt_{side}"]), side, eng)
        print(f"{rec['id'][:70]}: {res['llm_old']['match']} -> {res['llm_new']['match']}", file=sys.stderr)
        return res

    with ThreadPoolExecutor(max_workers=a.jobs) as ex, a.out.open("a", encoding="utf-8") as fh:
        for res in ex.map(one, todo):
            fh.write(json.dumps(res, ensure_ascii=False) + "\n")
            fh.flush()
    print(f"wrote {a.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
