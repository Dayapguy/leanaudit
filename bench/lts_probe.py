#!/usr/bin/env python3
"""Concrete-case probes (`--probe`) on Left to Solve, held out.

Uses the items of the 1,000-statement LLM run (`lts_llm_prep.py`: id, label, source,
English, statement body, elaborated statement), so the probe results can be set beside
the blind-reading grades of the same statements (`lts_llm2.jsonl`).

    # 1. a model reads the English and picks test points (needs `claude`)
    python bench/lts_probe.py propose bench/lts_llm2_items.jsonl --out bench/lts_probes.jsonl [--per-cell 25]
    # 2. Lean evaluates the formal statement at those points (needs a Mathlib project)
    python bench/lts_probe.py run bench/lts_probes.jsonl bench/lts_llm2_items.jsonl PROJECT \
        --out bench/lts_probe_results.jsonl
    # 3. summary, with the LLM layer's grades for comparison
    python bench/lts_probe.py summary bench/lts_probe_results.jsonl --llm bench/lts_llm2.jsonl

Both stages are resumable. A model answer that failed (usage limit, no answer) is not
recorded, so a rerun retries it. The model sees the formal statement only to learn the
variable names; it decides each point from the English.
"""
from __future__ import annotations

import argparse
import json
import random
import re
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
from lts_llm_run import wilson  # noqa: E402

LLM_CMD = ('claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" '
           '--system-prompt "You are a careful research mathematician who reads Lean 4. '
           'You have no tools and cannot run code: answer from reading alone."')
HEARTBEATS = 4000   # as in the held-out runs


def load(p: Path) -> list[dict]:
    if not p.exists():
        return []
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def sample(items: list[dict], per_cell: int | None, seed: int) -> list[dict]:
    if not per_cell:
        return items
    cells = defaultdict(list)
    for it in items:
        cells[(it["source"], it["label"])].append(it)
    out = []
    for key in sorted(cells):
        c = cells[key][:]
        random.Random(f"{seed}{key}").shuffle(c)
        out += c[:per_cell]
    return out


def parse_points(ans: str) -> list[dict] | None:
    """The answer's JSON array of points; None when there is no parsable array."""
    i, j = ans.find("["), ans.rfind("]")
    if i < 0 or j < i:
        return None
    try:
        ps = json.loads(ans[i:j + 1])
    except json.JSONDecodeError:
        return None
    if not isinstance(ps, list):
        return None
    return [p for p in ps if isinstance(p, dict) and isinstance(p.get("values"), dict)][:5]


def propose(a) -> None:
    items = sample(load(a.items), a.per_cell, a.seed)
    done = {r["id"] for r in load(a.out)}
    todo = [it for it in items if it["id"] not in done]
    print(f"{len(todo)} of {len(items)} statements to run, {len(todo)} model calls", file=sys.stderr)

    def one(it: dict) -> dict | None:
        stmt = f"{it['body']}\n\nThe claim is `main`. As elaborated by Lean:\n{it['elaborated']}"
        ans = leanaudit.ask(a.llm_cmd, leanaudit.PROBE_PROMPT.format(claim=it["english"], statement=stmt))
        if ans.startswith("(command failed") or "hit your" in ans[:200].lower():
            print(f"{it['id']}: no answer, will retry on a rerun", file=sys.stderr, flush=True)
            return None
        ps = parse_points(ans)
        res = {k: it[k] for k in ("id", "label", "source")}
        res.update(probes=ps or [], unparsed=ps is None)
        if ps is None:
            res["answer"] = ans[:400]
        print(f"{it['id']} {it['label']}: {len(ps or [])} points{' (unparsed)' if ps is None else ''}",
              file=sys.stderr, flush=True)
        return res

    with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "a", encoding="utf-8") as fh:
        for res in ex.map(one, todo):
            if res:
                fh.write(json.dumps(res, ensure_ascii=False) + "\n")
                fh.flush()


def namespace_of(body: str) -> str | None:
    m = re.search(r"^namespace\s+(OMA\.S_\w+)", body, re.M)
    return m.group(1) if m else None


def run_shard(k: int, chunk: list[tuple[dict, dict]], project: Path, timeout: int) -> dict[str, list[dict]]:
    core = leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, HEARTBEATS)
    parts, jobs = [], []
    for n, (pr, it) in enumerate(chunk):
        ns = namespace_of(it["body"])
        if not ns:
            continue
        # a section per statement keeps a file's top-level `open`/`set_option` from leaking
        parts.append(f"\nsection LtsItem{n}\n{it['body']}\nend LtsItem{n}\n")
        jobs.append((f"{ns}.main", pr["probes"]))
    src = ("import Lean\nimport Mathlib\nset_option relaxedAutoImplicit false\n" + "".join(parts)
           + "\n" + core + "\n" + leanaudit.probes_cmd(jobs) + "\n")
    f = project / ".leanaudit" / f"LtsProbe{k}.lean"
    f.parent.mkdir(exist_ok=True)
    f.write_text(src, encoding="utf-8")
    t0 = time.monotonic()
    try:
        p = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        out = p.stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        print(f"shard {k}: TIMEOUT", file=sys.stderr)
    res = leanaudit.parse_probe_output(out)
    errs = [l for l in out.splitlines() if ": error:" in l]
    print(f"shard {k}: {len(chunk)} statements, {len(res)} probed in {time.monotonic() - t0:.0f}s"
          f"{f', {len(errs)} errors, first: {errs[0][:200]}' if errs else ''}", file=sys.stderr, flush=True)
    return res


def run(a) -> None:
    items = {it["id"]: it for it in load(a.items)}
    done = {r["id"] for r in load(a.out)}
    todo = [(p, items[p["id"]]) for p in load(a.probes) if p["probes"] and p["id"] not in done]
    random.Random(1).shuffle(todo)                 # mix sources and labels across shards
    chunks = [todo[j: j + a.per_shard] for j in range(0, len(todo), a.per_shard)]
    print(f"{len(todo)} statements with points, {len(chunks)} shards", file=sys.stderr)
    project = a.project.resolve()
    with ThreadPoolExecutor(a.shards) as ex, open(a.out, "a", encoding="utf-8") as fh:
        for chunk, res in zip(chunks, ex.map(lambda kc: run_shard(kc[0], kc[1], project, a.timeout),
                                              enumerate(chunks))):
            for pr, it in chunk:
                lean = res.get(f"{namespace_of(it['body'])}.main")
                rec = dict(pr)
                rec["lean"] = lean
                rec["findings"] = leanaudit.probe_findings(pr["probes"], lean) if lean is not None else None
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            fh.flush()


def summary(a) -> None:
    R = load(a.results)
    P = {r["id"]: r for r in load(a.probes)} if a.probes else {}
    llm = {r["id"]: r["match"] for r in load(a.llm)} if a.llm else {}
    ran = {r["id"] for r in R}
    no_points = [p for p in P.values() if not p["probes"] and p["id"] not in ran]

    def flag(f):
        return bool(f and (f["counterexamples"] or f["discrepancies"]))
    cells = sorted({(r["source"], r["label"]) for r in R})
    print(f"{'cell':18} {'n':>4} {'no pts':>6} {'Lean err':>8} {'settled':>8} {'cex':>4} {'disc':>4} "
          f"{'flag':>4}   {'MAJOR':>5} {'MAJOR or flag':>13} {'flag, not MAJOR':>15}")
    for src, lab in cells + [("all", "flagged"), ("all", "confirmed")]:
        rs = [r for r in R if r["label"] == lab and src in ("all", r["source"])]
        nps = [p for p in no_points if p["label"] == lab and src in ("all", p["source"])]
        n = len(rs) + len(nps)
        err = sum(r["findings"] is None for r in rs)
        settled = sum(bool(r["findings"] and r["findings"]["settled"]) for r in rs)
        cex = sum(bool(r["findings"] and r["findings"]["counterexamples"]) for r in rs)
        disc = sum(bool(r["findings"] and r["findings"]["discrepancies"]) for r in rs)
        fl = {r["id"] for r in rs if flag(r["findings"])}
        ids = [r["id"] for r in rs] + [p["id"] for p in nps]
        major = {i for i in ids if llm.get(i) == "MAJOR"}
        line = (f"{src + ' ' + lab:18} {n:4} {len(nps):6} {err:8} {settled:8} {cex:4} {disc:4} {len(fl):4}")
        if llm:
            union = major | fl
            line += (f"   {len(major):5} {len(union):5} ({wilson(len(union), n):>7}) {len(fl - major):8}")
        print(line)
    print()
    for r in R:
        f = r["findings"]
        if flag(f):
            print(f"- {r['id']} [{r['label']}, LLM {llm.get(r['id'], '-')}]")
            for x in (f["counterexamples"] + f["discrepancies"])[:3]:
                print(f"    {x[:300]}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("propose")
    p.add_argument("items", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--per-cell", type=int, help="statements per source and label (default: all)")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--llm-cmd", default=LLM_CMD)
    r = sub.add_parser("run")
    r.add_argument("probes", type=Path)
    r.add_argument("items", type=Path)
    r.add_argument("project", type=Path)
    r.add_argument("--out", type=Path, required=True)
    r.add_argument("--shards", type=int, default=2)
    r.add_argument("--per-shard", type=int, default=25)
    r.add_argument("--timeout", type=int, default=3600)
    s = sub.add_parser("summary")
    s.add_argument("results", type=Path)
    s.add_argument("--probes", type=Path, help="the propose output, to count statements with no points")
    s.add_argument("--llm", type=Path, help="lts_llm_run.py output for the same statements")
    a = ap.parse_args()
    {"propose": propose, "run": run, "summary": summary}[a.cmd](a)


if __name__ == "__main__":
    main()
