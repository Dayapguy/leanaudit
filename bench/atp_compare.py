#!/usr/bin/env python3
"""Head-to-head with atp-checkers (github.com/Shashi456/atp-checkers).

    # 1. inputs for atp-checkers' runner
    python bench/atp_compare.py make --mfb bench/data/mfb.jsonl --mfb-results results.jsonl \
        --lts lts_all.jsonl --oma ~/repos/oma --lts-per-label 250 --out atp_in.jsonl
    # 2. in the atp-checkers workspace
    python -m runner atp_in.jsonl -w . -o atp_out -j 4 --timeout 120
    # 3. compare
    python bench/atp_compare.py score --atp atp_out/results.jsonl --mfb-results results.jsonl --lts lts_all.jsonl

Two test sets:
  mfb  misformal-bench pairs whose old (buggy) and new (fixed) statement both elaborate
       against plain Mathlib. leanaudit was tuned on this set, so its numbers here are
       optimistic; atp-checkers was not.
  lts  Left to Solve statements with human labels (flagged / confirmed): held out for both tools.

A tool "flags" a statement when it reports a finding; for atp-checkers that is any
finding, or only `confidence: proven` ones; for leanaudit, a FAIL or MISLEADING verdict,
or any verdict other than PASS.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from mfb_run import theorem_src  # noqa: E402
from lts_heldout import statement_body  # noqa: E402

MFB_HEADER = """import Mathlib
set_option relaxedAutoImplicit false
open BigOperators Real Nat Topology Rat

syntax "answer(" term ")" : term
macro_rules | `(answer($t)) => pure t

"""


def load(p: Path) -> list[dict]:
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def make(a) -> None:
    out = []
    if a.mfb_results:
        rows = {r["id"]: r for r in load(a.mfb)}
        for res in load(a.mfb_results):
            if not (res.get("elaborated_old") and res.get("elaborated_new")):
                continue
            row = rows[res["id"]]
            for side in ("old", "new"):
                out.append({"id": f"mfb|{res['id']}|{side}",
                            "lean_code": MFB_HEADER + theorem_src(f"mfb_{side}", row[f"stmt_{side}"]),
                            "natural_language": row.get("english", "")[:2000]})
    if a.lts:
        lts = [r for r in load(a.lts) if r.get("elaborated")]
        rng = random.Random(a.seed)
        for lab in ("flagged", "confirmed"):
            pool = sorted((r for r in lts if r["label"] == lab), key=lambda r: r["id"])
            rng.shuffle(pool)
            for r in pool[: a.lts_per_label]:
                src = (a.oma / "statements" / f"{r['id']}.lean").read_text(encoding="utf-8")
                body, _ = statement_body(src)
                out.append({"id": f"lts|{r['id']}|{lab}", "lean_code": "import Mathlib\n" + body})
    a.out.write_text("".join(json.dumps(o, ensure_ascii=False) + "\n" for o in out), encoding="utf-8")
    print(f"{len(out)} problems -> {a.out}")


def atp_flags(r: dict) -> tuple[bool, bool, list[str]]:
    fs = r.get("findings") or []
    cats = sorted({f["category"] for f in fs})
    return bool(fs), any(f.get("confidence") == "proven" for f in fs), cats


def score(a) -> None:
    atp = {r["problem_id"]: r for r in load(a.atp)}
    ok = {k: r for k, r in atp.items() if r["status"] in ("ok", "findings") and not r.get("compile_error")}
    print(f"atp-checkers: {len(atp)} results, {len(ok)} compiled and linted; status "
          f"{dict(Counter(r['status'] for r in atp.values()))}")
    cats = Counter()

    def la_flag(level, strict):  # leanaudit
        return level in ("FAIL", "MISLEADING") if strict else level not in (None, "PASS")

    if a.mfb_results:
        res = {r["id"]: r for r in load(a.mfb_results)}
        pairs = [i for i in res if f"mfb|{i}|old" in ok and f"mfb|{i}|new" in ok]
        print(f"\n== mfb pairs (old buggy vs new fixed), both compiled for atp: {len(pairs)}"
              "  [leanaudit was tuned on this set]")
        for name, fn in [
            ("atp any finding", lambda i, s: atp_flags(ok[f"mfb|{i}|{s}"])[0]),
            ("atp proven finding", lambda i, s: atp_flags(ok[f"mfb|{i}|{s}"])[1]),
            ("leanaudit FAIL/MISLEADING", lambda i, s: la_flag(res[i][f"verdict_{s}"], True)),
            ("leanaudit not PASS", lambda i, s: la_flag(res[i][f"verdict_{s}"], False)),
        ]:
            old = sum(fn(i, "old") for i in pairs)
            new = sum(fn(i, "new") for i in pairs)
            disc = sum(fn(i, "old") and not fn(i, "new") for i in pairs)
            print(f"  {name:28} flags old {old:3}/{len(pairs)}  flags fixed {new:3}/{len(pairs)}  "
                  f"old-only (pair caught) {disc:3}")
        for i in pairs:
            for s in ("old", "new"):
                cats.update(atp_flags(ok[f"mfb|{i}|{s}"])[2])
    if a.lts:
        lts = {r["id"]: r for r in load(a.lts)}
        ids = [k.split("|")[1] for k in ok if k.startswith("lts|")]
        print(f"\n== Left to Solve (held out for both): {len(ids)} statements compiled for atp")
        for lab in ("flagged", "confirmed"):
            sel = [i for i in ids if lts[i]["label"] == lab]
            n = len(sel) or 1
            a_any = sum(atp_flags(ok[f"lts|{i}|{lab}"])[0] for i in sel)
            a_pr = sum(atp_flags(ok[f"lts|{i}|{lab}"])[1] for i in sel)
            l_s = sum(la_flag(lts[i]["level"], True) for i in sel)
            l_a = sum(la_flag(lts[i]["level"], False) for i in sel)
            print(f"  {lab:9} n={len(sel):4}  atp any {a_any/n:6.1%}  atp proven {a_pr/n:6.1%}  "
                  f"leanaudit FAIL/MISL {l_s/n:6.1%}  leanaudit not-PASS {l_a/n:6.1%}")
            for i in sel:
                cats.update(atp_flags(ok[f"lts|{i}|{lab}"])[2])
    print("\natp-checkers finding categories:", dict(cats.most_common()))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("make")
    m.add_argument("--mfb", type=Path, default=HERE / "data" / "mfb.jsonl")
    m.add_argument("--mfb-results", type=Path)
    m.add_argument("--lts", type=Path)
    m.add_argument("--oma", type=Path)
    m.add_argument("--lts-per-label", type=int, default=250)
    m.add_argument("--seed", type=int, default=7)
    m.add_argument("--out", type=Path, required=True)
    s = sub.add_parser("score")
    s.add_argument("--atp", type=Path, required=True)
    s.add_argument("--mfb-results", type=Path)
    s.add_argument("--lts", type=Path)
    a = ap.parse_args()
    make(a) if a.cmd == "make" else score(a)


if __name__ == "__main__":
    main()
