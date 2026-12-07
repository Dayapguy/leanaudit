#!/usr/bin/env python3
"""Random testing (Plausible, `#leanaudit_random`) on held-out Left to Solve statements.

Runs only the random-testing pass, on statements already audited by `lts_heldout.py`
(skipping those the main audit found vacuous, refuted or false at a small instance), and
reports how the flag rate changes when a random counterexample counts as MISLEADING.

    python bench/lts_random.py ~/repos/oma path/to/mathlib-project --lts lts_all.jsonl \
        --ids ids.txt --out lts_random.jsonl [--per-shard 40] [--shards 3]
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from lts_heldout import namespace_of, statement_body  # noqa: E402


def degenerate(r: dict) -> bool:
    return bool(r.get("vacuousBy") or r.get("refutedBy")
                or (r.get("witness") or {}).get("conclusionFailsAtWitness"))


def shard(k: int, rows: list[dict], oma: Path, project: Path, timeout: int) -> list[dict]:
    parts, names = [], {}
    for j, r in enumerate(rows):
        src = (oma / "statements" / f"{r['id']}.lean").read_text(encoding="utf-8")
        body, _ = statement_body(src)
        ns = namespace_of(src)
        if ns:
            names[f"{ns}.main"] = r["id"]
            parts.append(f"\nsection RndItem{j}\n{body}\nend RndItem{j}\n")
    prefix = ("import Lean\nimport Mathlib\nset_option relaxedAutoImplicit false\n" + "".join(parts) + "\n"
              + leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, 4000) + "\n")
    t0 = time.monotonic()
    res = leanaudit.random_pass(project, prefix, list(names), timeout, tag=f"Rnd{k}")
    out = [{"id": names[n], "random": v} for n, v in res.items() if n in names]
    print(f"shard {k}: {len(names)} statements, {sum(1 for o in out if o['random'] and o['random'] != leanaudit.CRASHED)} "
          f"counterexamples, {sum(1 for o in out if o['random'] == leanaudit.CRASHED)} crashed/timed out, "
          f"{time.monotonic() - t0:.0f}s", file=sys.stderr)
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("oma", type=Path)
    ap.add_argument("project", type=Path)
    ap.add_argument("--lts", type=Path, required=True)
    ap.add_argument("--ids", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--per-shard", type=int, default=40)
    ap.add_argument("--shards", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--summary-only", action="store_true")
    a = ap.parse_args()
    lts = {}
    for l in a.lts.read_text(encoding="utf-8").splitlines():
        r = json.loads(l)
        lts[r["id"]] = r
    ids = [i.strip() for i in a.ids.read_text(encoding="utf-8").split() if i.strip() in lts]
    if not a.summary_only:
        rows = [lts[i] for i in ids if lts[i].get("elaborated") and lts[i].get("report")
                and not degenerate(lts[i]["report"])]
        chunks = [rows[k:k + a.per_shard] for k in range(0, len(rows), a.per_shard)]
        print(f"{len(rows)} statements to test in {len(chunks)} shards", file=sys.stderr)
        with ThreadPoolExecutor(a.shards) as ex, open(a.out, "w", encoding="utf-8") as fh:
            for out in ex.map(lambda kc: shard(kc[0], kc[1], a.oma, a.project, a.timeout), enumerate(chunks)):
                for o in out:
                    fh.write(json.dumps(o, ensure_ascii=False) + "\n")
                fh.flush()
    rnd = {}
    for l in a.out.read_text(encoding="utf-8").splitlines():
        o = json.loads(l)
        rnd[o["id"]] = o["random"]
    bad = ("FAIL", "MISLEADING")
    print(f"tested {len(rnd)}; crashed or timed out {sum(v == leanaudit.CRASHED for v in rnd.values())}")
    for lab in ("flagged", "confirmed"):
        sel = [i for i in ids if lts[i]["label"] == lab and lts[i].get("elaborated")]
        before = sum(lts[i]["level"] in bad for i in sel)
        found = [i for i in sel if rnd.get(i) and rnd[i] != leanaudit.CRASHED]
        after = sum(lts[i]["level"] in bad or i in found for i in sel)
        print(f"{lab:9} n={len(sel):4}  FAIL/MISLEADING {before} -> {after} with random testing "
              f"({len(found)} random counterexamples; by direction "
              f"{dict(Counter(lts[i]['direction'] for i in found))})")
        for i in found[:12]:
            print(f"    {i}: {rnd[i][:150]}")


if __name__ == "__main__":
    main()
