#!/usr/bin/env python3
"""Summarize mfb_run.py results: how often each check fires on the
misformalized statement (old) vs the fixed one (new).

    python bench/mfb_summary.py results.jsonl [--md summary.md]
"""
from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path

FLAGGED = ("MISLEADING", "REVIEW")


def pct(n: int, d: int) -> str:
    return f"{100 * n / d:.1f}%" if d else "n/a"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("results", type=Path)
    ap.add_argument("--md", type=Path)
    a = ap.parse_args()
    recs = [json.loads(l) for l in a.results.read_text(encoding="utf-8").splitlines() if l.strip()]
    both = [r for r in recs if r["elaborated_old"] and r["elaborated_new"]]
    out = [f"# misformal-bench results", "",
           f"- rows attempted: {len(recs)}",
           f"- both statements elaborate against current Mathlib: {len(both)} "
           f"({pct(len(both), len(recs))})", ""]

    def table(title: str, subset: list[dict], levels: tuple[str, ...]) -> None:
        n = len(subset)
        old = sum(r["verdict_old"] in levels for r in subset)
        new = sum(r["verdict_new"] in levels for r in subset)
        fixed = sum(r["verdict_old"] in levels and r["verdict_new"] not in levels for r in subset)
        out.extend([f"## {title} (n = {n})", "",
                    "| | count | rate |", "|---|---|---|",
                    f"| misformalized (old) flagged | {old} | {pct(old, n)} |",
                    f"| fixed (new) flagged | {new} | {pct(new, n)} |",
                    f"| flag disappears with the fix | {fixed} | {pct(fixed, n)} |", ""])

    table("Flagged = MISLEADING", both, ("MISLEADING",))
    table("Flagged = MISLEADING or REVIEW", both, FLAGGED)

    by_src = collections.defaultdict(list)
    for r in both:
        by_src[r["source"]].append(r)
    out += ["## By source (MISLEADING)", "", "| source | n | old flagged | new flagged | fix-sensitive |",
            "|---|---|---|---|---|"]
    for s, sub in sorted(by_src.items()):
        n = len(sub)
        o = sum(r["verdict_old"] == "MISLEADING" for r in sub)
        w = sum(r["verdict_new"] == "MISLEADING" for r in sub)
        f = sum(r["verdict_old"] == "MISLEADING" and r["verdict_new"] != "MISLEADING" for r in sub)
        out.append(f"| {s} | {n} | {o} ({pct(o, n)}) | {w} ({pct(w, n)}) | {f} ({pct(f, n)}) |")
    out.append("")

    old_c, new_c, sens = collections.Counter(), collections.Counter(), collections.Counter()
    for r in both:
        fo, fn = set(r["flags_old"]), set(r["flags_new"])
        old_c.update(fo); new_c.update(fn); sens.update(fo - fn)
    out += ["## Per check", "", "Fix-sensitive: fires on the misformalized statement and no longer fires after "
            "the fix, the strongest sign that the check found the actual bug.", "",
            "| check | old | new | fix-sensitive |", "|---|---|---|---|"]
    for k in sorted(set(old_c) | set(new_c), key=lambda k: -sens[k] * 1000 - old_c[k]):
        out.append(f"| {k} | {old_c[k]} | {new_c[k]} | {sens[k]} |")
    out += ["", "## Fix-sensitive examples", ""]
    for r in both:
        gone = sorted(set(r["flags_old"]) - set(r["flags_new"]))
        strong = [g for g in gone if not g.startswith("hazard:") and g != "no_small_witness"]
        if strong:
            out += [f"- `{r['id']}`: {', '.join(strong)} (commit: {r['commit_subject'][:80]})",
                    f"  - old: `{r['statement_old'][:200]}`", f"  - new: `{r['statement_new'][:200]}`"]
    md = "\n".join(out)
    print(md)
    if a.md:
        a.md.write_text(md, encoding="utf-8")


if __name__ == "__main__":
    main()
