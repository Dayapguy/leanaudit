#!/usr/bin/env python3
"""Concrete-case probes on misformal-bench.

    # 1. a model reads the English and picks test points (local, needs `claude`)
    python bench/mfb_probe.py propose bench/results.jsonl bench/data/mfb.jsonl \
        --putnam bench/data/putnam_informal.json --out bench/probes.jsonl
    # 2. Lean evaluates both formal statements at those points (needs Mathlib)
    python bench/mfb_probe.py run bench/probes.jsonl bench/data/mfb.jsonl mathtest --out bench/probe_results.jsonl
    # 3. summary
    python bench/mfb_probe.py summary bench/probe_results.jsonl

The model chooses points from the English only; it sees the formal statement
just to learn the variable names. The same points are used for the statement
before and after the fix, so the comparison is fair.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_llm import english_for  # noqa: E402
from mfb_regrade import LEAN_CMD  # noqa: E402
from mfb_run import HEADER, HEARTBEATS, theorem_src, normalize  # noqa: E402


def load_jsonl(p: Path) -> list[dict]:
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def propose(a) -> None:
    src = {r["id"]: (i, r) for i, r in enumerate(load_jsonl(a.data))}
    putnam = {p["problem_name"]: p for p in json.loads(a.putnam.read_text(encoding="utf-8"))} if a.putnam else {}
    todo = []
    for rec in load_jsonl(a.results):
        if not (rec["elaborated_old"] and rec["elaborated_new"]):
            continue
        idx, row = src[rec["id"]]
        eng = english_for(row, putnam)
        if eng:
            todo.append((idx, rec, row, eng))
    print(f"{len(todo)} rows, {len(todo)} model calls", file=sys.stderr)

    def one(item):
        idx, rec, row, eng = item
        # variable names come from the fixed statement; points come from the English
        stmt = f"{normalize(row['stmt_new'])}\n\nAs elaborated by Lean:\n{rec['statement_new']}"
        ps = leanaudit.propose_probes(a.llm_cmd, stmt, eng)
        print(f"{rec['id'][:70]}: {len(ps)} points", file=sys.stderr)
        return {"id": rec["id"], "index": idx, "source": rec["source"], "english": eng, "probes": ps}

    with ThreadPoolExecutor(max_workers=a.jobs) as ex, a.out.open("w", encoding="utf-8") as fh:
        for res in ex.map(one, todo):
            fh.write(json.dumps(res, ensure_ascii=False) + "\n")


def run(a) -> None:
    rows = load_jsonl(a.data)
    items = [p for p in load_jsonl(a.probes) if p["probes"]]
    core = leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, HEARTBEATS)
    chunks = [items[j: j + a.rows_per_shard] for j in range(0, len(items), a.rows_per_shard)]
    project = a.project.resolve()

    def shard(k_chunk):
        k, chunk = k_chunk
        parts = ["import Lean\nimport Mathlib\n", HEADER]
        cmds = []
        for it in chunk:
            row = rows[it["index"]]
            for side in ("old", "new"):
                name = f"mfb_{it['index']}_{side}"
                parts.append(theorem_src(name, row[f"stmt_{side}"]))
                cmds.append(leanaudit.probe_cmd(name, it["probes"]))
        src = "".join(parts) + "\nend MfbBench\n\n" + core + "\n" + "\n".join(cmds) + "\n"
        f = project / ".leanaudit" / f"Probe{k}.lean"
        f.parent.mkdir(exist_ok=True)
        f.write_text(src, encoding="utf-8")
        t0 = time.monotonic()
        try:
            p = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                               capture_output=True, text=True, encoding="utf-8", errors="replace",
                               timeout=a.timeout)
            out = p.stdout
        except subprocess.TimeoutExpired as e:
            out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        res = leanaudit.parse_probe_output(out)
        print(f"probe shard {k}: {len(chunk)} rows, {len(res)} statements probed in "
              f"{time.monotonic() - t0:.0f}s", file=sys.stderr)
        return res

    results: dict[str, list[dict]] = {}
    with ThreadPoolExecutor(max_workers=a.shards) as ex:
        for res in ex.map(shard, enumerate(chunks)):
            results.update({k.split(".")[-1]: v for k, v in res.items()})
    with a.out.open("w", encoding="utf-8") as fh:
        for it in items:
            rec = dict(it)
            for side in ("old", "new"):
                lean = results.get(f"mfb_{it['index']}_{side}", [])
                rec[f"lean_{side}"] = lean
                rec[f"findings_{side}"] = leanaudit.probe_findings(it["probes"], lean)
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")


def summary(a) -> None:
    R = load_jsonl(a.probe_results)
    def flagged(f): return bool(f["counterexamples"] or f["discrepancies"])
    usable = [r for r in R if r["findings_old"]["settled"] or r["findings_new"]["settled"]]
    print(f"rows with test points: {len(R)}; with at least one point settled by Lean: {len(usable)}")
    for name, pick in (("any finding", flagged), ("counterexample", lambda f: bool(f["counterexamples"]))):
        o = sum(pick(r["findings_old"]) for r in usable)
        n = sum(pick(r["findings_new"]) for r in usable)
        s = sum(pick(r["findings_old"]) and not pick(r["findings_new"]) for r in usable)
        print(f"{name:15} before fix {o}/{len(usable)}, after fix {n}/{len(usable)}, cleared by the fix {s}")
    print()
    for r in usable:
        fo, fn = r["findings_old"], r["findings_new"]
        if flagged(fo) or flagged(fn):
            print(f"- {r['id']}  before: {len(fo['counterexamples'])}c/{len(fo['discrepancies'])}d  "
                  f"after: {len(fn['counterexamples'])}c/{len(fn['discrepancies'])}d")
            for x in (fo["counterexamples"] + fo["discrepancies"])[:2]:
                print(f"    before: {x[:220]}")
            for x in (fn["counterexamples"] + fn["discrepancies"])[:2]:
                print(f"    after:  {x[:220]}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("propose")
    p.add_argument("results", type=Path)
    p.add_argument("data", type=Path)
    p.add_argument("--putnam", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--llm-cmd", default=LEAN_CMD)
    p.add_argument("--jobs", type=int, default=4)
    r = sub.add_parser("run")
    r.add_argument("probes", type=Path)
    r.add_argument("data", type=Path)
    r.add_argument("project", type=Path)
    r.add_argument("--out", type=Path, required=True)
    r.add_argument("--shards", type=int, default=4)
    r.add_argument("--rows-per-shard", type=int, default=10)
    r.add_argument("--timeout", type=int, default=3600)
    s = sub.add_parser("summary")
    s.add_argument("probe_results", type=Path)
    a = ap.parse_args()
    {"propose": propose, "run": run, "summary": summary}[a.cmd](a)


if __name__ == "__main__":
    main()
