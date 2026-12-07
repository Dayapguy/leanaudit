#!/usr/bin/env python3
"""Majority-of-3 claim comparison on misformal-bench.

Reuses the single grade in `llm_graded.jsonl` (from `mfb_regrade.py`) as the
first vote and asks for two more independent grades of the same blind reading.

    python bench/mfb_vote.py bench/llm_graded.jsonl --out bench/llm_voted.jsonl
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
from mfb_regrade import LEAN_CMD  # noqa: E402

GRADES = ("MATCH", "MINOR", "MAJOR")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("graded", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--llm-cmd", default=LEAN_CMD)
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    rows = [json.loads(l) for l in a.graded.read_text(encoding="utf-8").splitlines() if l.strip()]
    rows = [r for r in rows if all(r[f"graded_{s}"]["match"] in GRADES for s in ("old", "new"))]

    def one(r: dict) -> dict:
        for s in ("old", "new"):
            votes = [r[f"graded_{s}"]["match"]]
            for k in (1, 2):
                votes.append(leanaudit.compare_once(a.llm_cmd, r["english"], r[f"llm_{s}"]["reading"], k)["match"])
            ok = sorted((v for v in votes if v in GRADES), key=GRADES.index)
            r[f"voted_{s}"] = {"votes": votes, "match": ok[len(ok) // 2] if ok else "UNCLEAR"}
        print(f"{r['id'][:60]}: {r['voted_old']['votes']} -> {r['voted_new']['votes']}", file=sys.stderr)
        return r

    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        out = list(ex.map(one, rows))
    a.out.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in out), encoding="utf-8")
    ok = [r for r in out if all(r[f"voted_{s}"]["match"] in GRADES for s in ("old", "new"))]
    for key in ("graded", "voted"):
        o = sum(r[f"{key}_old"]["match"] == "MAJOR" for r in ok)
        n = sum(r[f"{key}_new"]["match"] == "MAJOR" for r in ok)
        better = sum(GRADES.index(r[f"{key}_old"]["match"]) > GRADES.index(r[f"{key}_new"]["match"]) for r in ok)
        worse = sum(GRADES.index(r[f"{key}_old"]["match"]) < GRADES.index(r[f"{key}_new"]["match"]) for r in ok)
        print(f"{key:6}: MAJOR before fix {o}/{len(ok)}, after fix {n}/{len(ok)}; "
              f"fixed version judged better {better}, worse {worse}")
    flips = sum(len(set(r[f"voted_{s}"]["votes"])) > 1 for r in ok for s in ("old", "new"))
    print(f"statements whose 3 votes disagree: {flips}/{2 * len(ok)}")


if __name__ == "__main__":
    main()
