#!/usr/bin/env python3
"""Held-out test of leanaudit's LLM layer on Left to Solve OEIS problems.

For a sample of OEIS-based statements (half `flagged`, half `confirmed` by
human reviewers), the English is taken from the OEIS entry itself (name, plus
every comment / formula line that states a conjecture), never from the
formalizer's docstring. The Lean side is the statement file (definitions
included) and Lean's elaboration of `main`. Each pair goes through
`leanaudit.backtranslate` (blind reading, then comparison); anything other
than MATCH counts as flagged.

    python bench/lts_llm.py --lts lts_all.jsonl --statements DIR --out lts_llm.jsonl [--per-label 50]
"""
from __future__ import annotations

import argparse
import json
import random
import re
import sys
import time
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from lts_heldout import statement_body  # noqa: E402


def oeis_english(aid: str, cache: Path) -> str:
    f = cache / f"{aid}.json"
    if not f.exists():
        url = f"https://oeis.org/search?q=id:{aid}&fmt=json"
        req = urllib.request.Request(url, headers={"User-Agent": "leanaudit-benchmark"})
        for attempt in range(3):
            try:
                f.write_bytes(urllib.request.urlopen(req, timeout=60).read())
                break
            except Exception:  # noqa: BLE001
                time.sleep(5 * (attempt + 1))
        else:
            return ""
        time.sleep(1)
    data = json.loads(f.read_text(encoding="utf-8"))
    entry = data[0] if isinstance(data, list) and data else (data.get("results") or [{}])[0]
    if not entry:
        return ""
    lines = [f"OEIS {aid}: {entry.get('name', '')}"]
    for key in ("comment", "formula", "example"):
        for l in entry.get(key, []) or []:
            if re.search(r"onjecture|onjectured|onjecturally", l):
                lines.append(f"({key}) {l}")
    return "\n".join(lines) if len(lines) > 1 else ""


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lts", type=Path, required=True)
    ap.add_argument("--statements", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cache", type=Path, default=Path("oeis_cache"))
    ap.add_argument("--per-label", type=int, default=50)
    ap.add_argument("--seed", type=int, default=11)
    ap.add_argument("--llm-cmd", default="claude -p --model sonnet --strict-mcp-config")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--summary-only", action="store_true")
    ap.add_argument("--same-as", type=Path,
                    help="an earlier output: rerun exactly its statements with its English (e.g. another model)")
    a = ap.parse_args()
    if not a.summary_only:
        a.cache.mkdir(exist_ok=True)
        rows = {}
        for l in a.lts.read_text(encoding="utf-8").splitlines():
            r = json.loads(l)
            rows[r["id"]] = r
        rng = random.Random(a.seed)
        todo = []
        if a.same_as:
            for l in a.same_as.read_text(encoding="utf-8").splitlines():
                prev = json.loads(l)
                if prev["id"] in rows:
                    todo.append((rows[prev["id"]], prev["english"]))
        for lab in (() if a.same_as else ("flagged", "confirmed")):
            pool = sorted(i for i, r in rows.items() if r["label"] == lab and r.get("elaborated")
                          and i.startswith("oeis-a") and (a.statements / f"{i}.lean").exists())
            rng.shuffle(pool)
            picked = 0
            for i in pool:
                if picked == a.per_label:
                    break
                eng = oeis_english("A" + i[len("oeis-a"):], a.cache)
                if eng:
                    todo.append((rows[i], eng))
                    picked += 1
        print(f"{len(todo)} statements, {2 * len(todo)} model calls", file=sys.stderr)

        def one(item):
            r, eng = item
            body, _ = statement_body((a.statements / f"{r['id']}.lean").read_text(encoding="utf-8"))
            body = re.sub(r"/-!.*?-/", "", body, flags=re.S)  # the formalizer's own description is not evidence
            body = re.sub(r"(?m)^\s*--.*$", "", body)
            stmt = f"{body.strip()}\n\nThe claim is `main`. As elaborated by Lean:\n{r['report']['statement']}"
            out = leanaudit.backtranslate(a.llm_cmd, dict(r["report"], statement=stmt, theoremName="main"), eng)
            res = {"id": r["id"], "label": r["label"], "level": r["level"], "english": eng,
                   "match": out.get("match", "UNCLEAR"), "why": out.get("why", ""),
                   "reading": out.get("reading", ""), "review_note": r.get("review_note", "")}
            print(r["id"], r["label"], res["match"], file=sys.stderr)
            return res

        with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "w", encoding="utf-8") as fh:
            for res in ex.map(one, todo):
                fh.write(json.dumps(res, ensure_ascii=False) + "\n")
                fh.flush()
    res = [json.loads(l) for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()]
    for lab in ("flagged", "confirmed"):
        s = [r for r in res if r["label"] == lab]
        c = Counter(r["match"] for r in s)
        n = len(s) or 1
        print(f"{lab:9} n={len(s):3}  LLM non-MATCH {sum(v for k, v in c.items() if k != 'MATCH') / n:5.1%}"
              f"  MAJOR {c['MAJOR'] / n:5.1%}  {dict(c)}")


if __name__ == "__main__":
    main()
