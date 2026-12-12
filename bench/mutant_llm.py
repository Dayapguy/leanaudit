#!/usr/bin/env python3
"""Does the LLM layer catch the plausible-looking bugs the symbolic checks miss?

Takes the mutation run (`mutation_run.py`, e.g. bench/heldout/mutants.jsonl), keeps the
mutants leanaudit did NOT kill (verdict PASS or REVIEW), samples them per operator, and
runs leanaudit's LLM layer (blind reading, then comparison with the problem's English)
on each mutant and on its unmutated original. The original is the control: the same
definitions, the same English, the same format, and a statement reviewers confirmed.

    python bench/mutant_llm.py MUTANTS.jsonl --oma OMA_CLONE --out res.jsonl \
        [--per-op 15] [--seed 3] [--jobs 6] [--cache oeis_cache]
    python bench/mutant_llm.py MUTANTS.jsonl --out res.jsonl --summary-only

The English is the OEIS entry (OEIS statements) or the MathOverflow question, as in
`lts_llm_prep.py`. Statements whose file states the claim as a separate `claim`
definition are skipped, since that definition would show the model the original.
So are statements cut at 600 characters (older mutation runs stored only that much):
a cut can hide the mutation. The summary leaves out results for such statements too.
Resumable: ids already in the output are skipped.
"""
from __future__ import annotations

import argparse
import gzip
import json
import random
import re
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from lts_llm import oeis_english  # noqa: E402
from lts_llm_prep import clean_body  # noqa: E402
from lts_llm_run import LEAN_CMD, wilson  # noqa: E402


def lts_id(name: str) -> str:
    """OMA.S_oeis_a028884.main._mut3 -> oeis-a028884"""
    return name.split(".")[1][2:].replace("_", "-", 1)


def defs_only(body: str) -> str | None:
    """The statement file without its `theorem main`, or None if the file has a claim definition."""
    if re.search(r"(?m)^\s*(noncomputable\s+)?(def|abbrev)\s+claim\b", body):
        return None
    out = re.sub(r"(?ms)^theorem main\b.*?(?=^end\b|\Z)", "", body)
    return out.strip() if "theorem main" not in out else None


TRUNCATED = 600     # mutation_run.py used to keep only this many characters of a statement


def summary(res: list[dict], rows: list[dict]) -> None:
    stmt = {r["name"]: r["statement"] for r in rows}
    cut = {n for n, st in stmt.items() if len(st) >= TRUNCATED}
    dropped = [r for r in res if r["name"] in cut or r["base"] in cut]
    res = [r for r in res if r not in dropped]
    print(f"left out {len(dropped)} results whose statement or original was cut at {TRUNCATED} characters")
    by = defaultdict(list)
    for r in res:
        by[r["op"] or "original"].append(r)
    print(f"{'operator':14} {'n':>4}  {'MAJOR':>14}  {'not MATCH':>14}")
    for op in ["original"] + sorted(k for k in by if k != "original") + ["all mutants"]:
        s = by[op] if op != "all mutants" else [r for r in res if r["op"]]
        n = len(s)
        if not n:
            continue
        c = Counter(r["match"] for r in s)
        nm = n - c["MATCH"]
        print(f"{op:14} {n:4}  {c['MAJOR']:4} ({100 * c['MAJOR'] / n:3.0f}%)    {nm:4} ({100 * nm / n:3.0f}%)   "
              f"95% CI MAJOR {wilson(c['MAJOR'], n)}")
    # paired view: mutants whose own original the model graded MATCH
    orig = {r["base"]: r["match"] for r in res if not r["op"]}
    paired = [r for r in res if r["op"] and orig.get(r["base"]) == "MATCH"]
    if paired:
        k = sum(r["match"] == "MAJOR" for r in paired)
        print(f"mutants of originals graded MATCH: {k}/{len(paired)} MAJOR ({wilson(k, len(paired))})")
    # the sample is balanced per operator; weight each operator by its share of all survivors
    surv = Counter(r["op"] for r in rows if r["op"] and r["level"] in ("PASS", "REVIEW"))
    rate = {op: sum(r["match"] == "MAJOR" for r in s) / len(s) for op, s in by.items() if op != "original"}
    covered = sum(surv[op] for op in rate)
    if covered:
        est = sum(rate[op] * surv[op] for op in rate) / covered
        print(f"MAJOR weighted by each operator's share of survivors: {100 * est:.0f}% "
              f"(operators covering {covered} of {sum(surv.values())} survivors)")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mutants", type=Path)
    ap.add_argument("--oma", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cache", type=Path, default=Path("oeis_cache"))
    ap.add_argument("--per-op", type=int, default=15)
    ap.add_argument("--seed", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--llm-cmd", default=LEAN_CMD)
    ap.add_argument("--summary-only", action="store_true")
    a = ap.parse_args()
    if not a.summary_only:
        rows = [json.loads(l) for l in a.mutants.read_text(encoding="utf-8").splitlines() if l.strip()]
        originals = {r["name"]: r for r in rows if not r["op"]}
        a.cache.mkdir(exist_ok=True)
        mo = {f"mo-{r[0]}": f"MathOverflow question {r[0]}: {r[1]}\n\n{r[9]}" for r in json.load(
            gzip.open(a.oma / "data" / "extra3.json.gz", "rt", encoding="utf-8"))["rows"]}
        ctx: dict[str, tuple[str, str] | None] = {}

        def context(base: str) -> tuple[str, str] | None:
            """(English, definitions) for an original, or None if unusable."""
            if base not in ctx:
                i = lts_id(base)
                f = a.oma / "statements" / f"{i}.lean"
                eng = (oeis_english("A" + i[len("oeis-a"):], a.cache) if i.startswith("oeis-a")
                       else mo.get(i, "") if i.startswith("mo-") else "")
                defs = defs_only(clean_body(f.read_text(encoding="utf-8"))) if f.exists() else None
                ctx[base] = (eng, defs) if eng and defs is not None else None
            return ctx[base]

        survivors = defaultdict(list)
        for r in rows:
            if r["op"] and r["level"] in ("PASS", "REVIEW") and r["original"] in originals:
                survivors[r["op"]].append(r)
        rng = random.Random(a.seed)
        picked = []
        for op in sorted(survivors):
            pool = sorted(survivors[op], key=lambda r: r["name"])
            rng.shuffle(pool)
            took = 0
            for r in pool:
                if took == a.per_op:
                    break
                if (context(r["original"]) and len(r["statement"]) < TRUNCATED
                        and len(originals[r["original"]]["statement"]) < TRUNCATED):
                    picked.append(r)
                    took += 1
            print(f"{op}: {took} of {len(pool)} survivors", file=sys.stderr)
        bases = sorted({r["original"] for r in picked})
        items = [originals[b] for b in bases] + picked
        done = set()
        if a.out.exists():
            done = {json.loads(l)["name"] for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()}
        todo = [r for r in items if r["name"] not in done]
        print(f"{len(picked)} mutants of {len(bases)} originals; {len(todo)} to run, "
              f"about {2 * len(todo)} model calls", file=sys.stderr)

        def one(r: dict) -> dict:
            eng, defs = context(r["original"])
            stmt = f"{defs}\n\nThe claim is `main`. As elaborated by Lean:\ntheorem main : {r['statement']}"
            out = leanaudit.backtranslate(a.llm_cmd, {"statement": stmt, "theoremName": "main"}, eng)
            res = {"name": r["name"], "base": r["original"], "op": r["op"],
                   "match": out.get("match", "UNCLEAR"), "why": out.get("why", ""),
                   "reading": out.get("reading", "")}
            print(r["name"], r["op"] or "original", res["match"], file=sys.stderr, flush=True)
            return res

        with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "a", encoding="utf-8") as fh:
            for res in ex.map(one, todo):
                if res["reading"].startswith("(command failed") or res["match"] == "UNCLEAR":
                    continue                       # not recorded: a rerun retries it
                fh.write(json.dumps(res, ensure_ascii=False) + "\n")
                fh.flush()
        if leanaudit.USAGE_LIMIT.is_set():
            print("stopped: the model hit its usage limit. Rerun later to resume.", file=sys.stderr)
    rows = [json.loads(l) for l in a.mutants.read_text(encoding="utf-8").splitlines() if l.strip()]
    summary([json.loads(l) for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()], rows)


if __name__ == "__main__":
    main()
