#!/usr/bin/env python3
"""Mutation testing: inject known bugs into statements reviewers confirmed as
faithful, and count how many leanaudit catches.

Base statements: Left to Solve `confirmed` statements (held out) that leanaudit
itself passes (no FAIL / MISLEADING), taken from a `lts_heldout.py` results file.
`#leanaudit_mutants` derives up to 12 type-correct mutants per statement
(le<->lt, ge<->gt, and->or, or->and, eq->ne, numeral+1, exists->forall, drop a
hypothesis), drops the ones cheap automation proves equivalent to the original,
and audits original and mutants together.

A mutant is *killed* when leanaudit's verdict on it is FAIL or MISLEADING.
Most mutants of a faithful statement are still meaningful, different
statements, so a symbolic checker cannot be expected to kill them all; the
kill rate per operator shows which injected bug kinds it does catch.

    python bench/mutation_run.py ~/repos/oma path/to/mathlib-project --lts lts_all.jsonl \
        --out mutants.jsonl [--n 200] [--per-shard 8] [--shards 2]
"""
from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_run import flags  # noqa: E402
from lts_heldout import namespace_of, statement_body  # noqa: E402


def run_shard(k: int, ids: list[str], oma: Path, project: Path, timeout: int) -> list[dict]:
    parts, names = [], []
    for j, i in enumerate(ids):
        src = (oma / "statements" / f"{i}.lean").read_text(encoding="utf-8")
        body, _ = statement_body(src)
        ns = namespace_of(src)
        if ns:
            names.append(f"{ns}.main")
            parts.append(f"\nsection MutItem{j}\n{body}\nend MutItem{j}\n")
    src = ("import Lean\nimport Mathlib\nset_option relaxedAutoImplicit false\n" + "".join(parts) + "\n"
           + leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, 4000) + "\n#leanaudit_mutants " + " ".join(names) + "\n")
    work = project / ".leanaudit"
    work.mkdir(exist_ok=True)
    f = work / f"Mut{k}.lean"
    f.write_text(src, encoding="utf-8")
    t0 = time.monotonic()
    try:
        out = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                             capture_output=True, text=True, encoding="utf-8", errors="replace",
                             timeout=timeout).stdout
    except subprocess.TimeoutExpired:
        print(f"shard {k}: TIMEOUT", file=sys.stderr)
        return []
    muts, reps = {}, {}
    for line in out.splitlines():
        if line.startswith("LEANAUDIT_MUTANT "):
            m = json.loads(line[len("LEANAUDIT_MUTANT "):])
            muts[m["mutant"]] = m
        elif line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            reps[r["theoremName"]] = r
    rows = []
    for name, r in reps.items():
        if not r.get("found"):
            continue
        v = leanaudit.judge(r, {}, [], None, statements_only=True)
        m = muts.get(name)
        rows.append({"name": name, "original": m["theorem"] if m else name, "op": m["op"] if m else None,
                     "level": v.level, "flags": flags(r), "reasons": v.reasons[:4],
                     "statement": r.get("statement", "")[:600]})
    print(f"shard {k}: {len(names)} statements, {len(muts)} mutants, {len(rows)} audited, "
          f"{time.monotonic() - t0:.0f}s", file=sys.stderr)
    return rows


def summarize(rows: list[dict]) -> None:
    orig = {r["name"]: r for r in rows if r["op"] is None}
    by_op = defaultdict(Counter)
    for r in rows:
        if r["op"] is None or orig.get(r["original"], {}).get("level") in ("FAIL", "MISLEADING"):
            continue
        by_op[r["op"]]["n"] += 1
        by_op[r["op"]]["killed"] += r["level"] in ("FAIL", "MISLEADING")
        for fl in r["flags"]:
            if r["level"] in ("FAIL", "MISLEADING"):
                by_op[r["op"]]["via " + fl] += 1
    tot = Counter()
    print(f"base statements: {len(orig)} (judged {dict(Counter(r['level'] for r in orig.values()))})")
    for op, c in sorted(by_op.items(), key=lambda kv: -kv[1]["n"]):
        tot.update({"n": c["n"], "killed": c["killed"]})
        how = {k[4:]: v for k, v in c.items() if k.startswith("via ")}
        print(f"  {op:16} {c['killed']:4}/{c['n']:4} killed ({c['killed'] / max(1, c['n']):5.1%})  {how}")
    print(f"  {'all':16} {tot['killed']:4}/{tot['n']:4} killed ({tot['killed'] / max(1, tot['n']):5.1%})")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("oma", type=Path)
    ap.add_argument("project", type=Path)
    ap.add_argument("--lts", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--n", type=int, default=200)
    ap.add_argument("--seed", type=int, default=3)
    ap.add_argument("--per-shard", type=int, default=8)
    ap.add_argument("--shards", type=int, default=2)
    ap.add_argument("--timeout", type=int, default=1500)
    ap.add_argument("--summary-only", action="store_true")
    a = ap.parse_args()
    if not a.summary_only:
        lts = [json.loads(l) for l in a.lts.read_text(encoding="utf-8").splitlines() if l.strip()]
        base = sorted(r["id"] for r in lts if r["label"] == "confirmed" and r.get("elaborated")
                      and r["level"] in ("PASS", "REVIEW"))
        random.Random(a.seed).shuffle(base)
        base = base[: a.n]
        shards = [base[k:k + a.per_shard] for k in range(0, len(base), a.per_shard)]
        print(f"{len(base)} base statements in {len(shards)} shards", file=sys.stderr)
        with ThreadPoolExecutor(a.shards) as ex, open(a.out, "w", encoding="utf-8") as fh:
            for rows in ex.map(lambda ks: run_shard(ks[0], ks[1], a.oma, a.project, a.timeout), enumerate(shards)):
                for r in rows:
                    fh.write(json.dumps(r, ensure_ascii=False) + "\n")
                fh.flush()
    summarize([json.loads(l) for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()])


if __name__ == "__main__":
    main()
