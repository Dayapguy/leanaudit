#!/usr/bin/env python3
"""Summarize the in-context runs (`bench/ctx_*.jsonl`) next to the plain-Mathlib run.

    python bench/mfb_ctx_summary.py bench/ctx_*.jsonl --plain bench/results.jsonl [--plain94 bench/results_94.jsonl]
"""
from __future__ import annotations

import argparse
import collections
import json
import re
from pathlib import Path


def load(p: Path) -> list[dict]:
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def probe_flag(r: dict, s: str) -> str | None:
    p = r.get(f"probe_{s}") or {}
    if p.get("counterexamples"):
        return "counterexample"
    if p.get("discrepancies"):
        return "discrepancy"
    return None


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("ctx", nargs="+", type=Path)
    ap.add_argument("--plain", type=Path, required=True)
    ap.add_argument("--plain94", type=Path)
    ap.add_argument("--list", action="store_true", help="list every MISLEADING / probe-flagged row")
    a = ap.parse_args()
    plain = {r["id"]: r for r in load(a.plain)}
    p94 = {r["id"]: r for r in load(a.plain94)} if a.plain94 else {}
    tot = collections.Counter()
    head_flags: dict[tuple, dict] = {}
    for f in a.ctx:
        rows = load(f)
        c = collections.Counter()
        for r in rows:
            both = r.get("elaborated_old") and r.get("elaborated_new")
            pl = plain.get(r["id"], {})
            c["rows"] += 1
            c["context ok"] += r.get("context") == "ok"
            c["both elaborate (in context)"] += bool(both)
            c["both elaborate (plain Mathlib)"] += bool(pl.get("elaborated_old") and pl.get("elaborated_new"))
            if not both:
                continue
            for s in ("old", "new"):
                v = r.get(f"verdict_{s}")
                c[f"{v} {s}"] += 1
                pf = probe_flag(r, s)
                if pf:
                    c[f"probe {pf} {s}"] += 1
                if r.get(f"budget_exhausted_{s}"):
                    c[f"budget exhausted {s}"] += 1
            if r.get("elaborated_head"):
                c["HEAD compiles"] += 1
                same = r.get("head_same_as_new")
                c[f"HEAD vs fixed version: {same}"] += 1
                key = (r["source"], re.sub(r"^MfbRow\d+\.", "", r.get("head_name") or ""))
                hv, hp = r.get("verdict_head"), probe_flag(r, "head")
                if hv == "MISLEADING" or hp == "counterexample":
                    head_flags[key] = r
                if same == "different":
                    # the fix was superseded: measure "after" on HEAD instead
                    for nm, flag in (("MISLEADING", r.get("verdict_new") == "MISLEADING"),
                                     ("probe counterexample", probe_flag(r, "new") == "counterexample")):
                        if flag:
                            c[f"superseded fix flagged ({nm})"] += 1
            if r.get("verdict_old") == "MISLEADING" and r.get("verdict_new") != "MISLEADING":
                c["MISLEADING cleared by fix"] += 1
            if probe_flag(r, "old") and not probe_flag(r, "new"):
                c["probe flag cleared by fix"] += 1
            q = p94.get(r["id"])
            if q and q.get("verdict_old"):
                for s in ("old", "new"):
                    if q.get(f"verdict_{s}") != r.get(f"verdict_{s}"):
                        c[f"verdict changed vs plain ({s})"] += 1
        tot.update(c)
        print(f"== {f.name}")
        for k in sorted(c):
            print(f"  {k}: {c[k]}")
        if a.list:
            for r in rows:
                if not (r.get("elaborated_old") and r.get("elaborated_new")):
                    continue
                for s in ("old", "new"):
                    if r.get(f"verdict_{s}") == "MISLEADING" or probe_flag(r, s) == "counterexample":
                        why = (r.get(f"reasons_{s}") or [""])[0][:160]
                        pr = r.get(f"probe_{s}") or {}
                        ce = (pr.get("counterexamples") or [""])[0][:160]
                        print(f"  - {s:3} {r['id'][:70]}  {r.get(f'verdict_{s}')}  {why}  {ce}")
    print(f"== flags on the current (HEAD) statements: {len(head_flags)} distinct declarations")
    for (src, name), r in sorted(head_flags.items()):
        why = (r.get("reasons_head") or [""])[0][:150]
        ce = ((r.get("probe_head") or {}).get("counterexamples") or [""])[0][:150]
        print(f"  - {src}:{name}  {r.get('verdict_head')}  [{r.get('head_proof_status')}]  {why}  {ce}")
    print("== total")
    for k in sorted(tot):
        print(f"  {k}: {tot[k]}")


if __name__ == "__main__":
    main()
