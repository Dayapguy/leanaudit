#!/usr/bin/env python3
"""Run leanaudit's statement checks on misformal-bench.

Each benchmark row holds a statement before a fix (`stmt_old`, the
misformalization) and after it (`stmt_new`). Both become `theorem … := by sorry`
in a scratch file next to a Mathlib project, are audited in `--statements-only`
mode, and the results are written as JSON lines, one per row.

    python bench/mfb_run.py misformal_bench_v0.jsonl path/to/mathlib-project \
        --out results.jsonl [--all] [--limit N] [--shards 4]

Rows that reference definitions from their original repository don't
elaborate against plain Mathlib, so they are recorded as `elaborated: false`
and left out of the metrics.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
import unicodedata
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import leanaudit  # noqa: E402

HEADER = """-- Unknown multi-letter names (definitions from the source repository) must be
-- errors, not silently auto-bound as variables, which would change the statement.
set_option relaxedAutoImplicit false

section MfbBench
open BigOperators Real Nat Topology Rat

/-- formal-conjectures marks answers as `answer(...)`; for auditing, treat it as its argument. -/
syntax "answer(" term ")" : term
macro_rules | `(answer($t)) => pure t
"""


_APP = re.compile(r"(?<!answer)(?<=[^\s(\[{⟨,.@])([({])")
_BIGOP_IN = re.compile(r"([∑∏⋃⋂]\s*[^,∑∏⋃⋂]*?)\s+in\s+")


def normalize(stmt: str) -> str:
    """Undo the dataset's whitespace stripping and update removed syntax.

    The benchmark stores statements with insignificant-looking whitespace
    removed (`a(i + 1)`, `IsGreatest{k | …}`), but Lean 4 needs whitespace
    before an argument. `∑ i in s, f i` was replaced by `∑ i ∈ s, f i` in
    Mathlib. `[` is left alone because `a[i]` is indexing.
    """
    stmt = _APP.sub(lambda m: " " + m.group(1), stmt)
    # and after a closing bracket that is followed by an argument: `(f n)i j`, `)atTop`
    out = []
    for k, ch in enumerate(stmt):
        out.append(ch)
        nxt = stmt[k + 1] if k + 1 < len(stmt) else ""
        if ch in ")}" and nxt and (nxt in "_↑√(" or unicodedata.category(nxt) in ("Lu", "Ll", "Lo", "Nd")):
            out.append(" ")
    stmt = "".join(out)
    return _BIGOP_IN.sub(lambda m: m.group(1) + " ∈ ", stmt)


def theorem_src(name: str, stmt: str) -> str:
    stmt = normalize(stmt.strip())
    sep = "" if stmt.startswith(("(", "{", "[", "⦃", ":")) else " "
    return f"theorem {name}{sep}{stmt} := by sorry\n"


HEARTBEATS = 4000   # per automation attempt; lower than the CLI default to keep 1,000+ statements tractable


def build_shard(rows: list[tuple[int, dict]], imports: list[str],
                parse_only: bool = False) -> tuple[str, list[str]]:
    core = PARSE_CHECK if parse_only else leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, HEARTBEATS)
    parts = ["import Lean\n"] + [f"import {m}\n" for m in imports] + [HEADER]
    names = []
    for i, row in rows:
        for side in ("old", "new"):
            name = f"mfb_{i}_{side}"
            names.append(name)
            parts.append(f"\n-- {row['id']} ({side})\n" + theorem_src(name, row[f"stmt_{side}"]))
    parts.append("\nend MfbBench\n\n" + core + "\n")
    if not parse_only:
        parts.append(AUDIT_IF_ELABORATED)
    cmd = "#mfb_parsed" if parse_only else "#mfb_audit"
    parts += [f"{cmd} {n}\n" for n in names]
    return "".join(parts), names


AUDIT_IF_ELABORATED = """
open Lean Elab Command in
/-- Audit only statements that elaborated; error recovery leaves `sorry` in the others. -/
elab "#mfb_audit " id:ident : command => do
  match (← getEnv).find? id.getId with
  | some ci =>
    if ci.type.hasSorry || ci.type.hasSyntheticSorry then IO.println s!"MFB_SKIP {id.getId}"
    else elabCommand (← `(#leanaudit $id))
  | none => IO.println s!"MFB_SKIP {id.getId}"
"""

PARSE_CHECK = """
open Lean Elab Command in
elab "#mfb_parsed " id:ident : command => do
  match (← getEnv).find? id.getId with
  | some ci => IO.println s!"MFB_PARSED {id.getId} {!ci.type.hasSorry && !ci.type.hasSyntheticSorry}"
  | none => IO.println s!"MFB_PARSED {id.getId} false"
"""


def run_shard(k: int, rows: list[tuple[int, dict]], project: Path, imports: list[str],
              timeout: int, parse_only: bool = False) -> dict[str, dict]:
    src, _ = build_shard(rows, imports, parse_only)
    work = project / ".leanaudit"
    work.mkdir(exist_ok=True)
    f = work / f"Mfb{k}.lean"
    f.write_text(src, encoding="utf-8")
    t0 = time.monotonic()
    try:
        p = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        out = p.stdout
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        print(f"shard {k}: TIMEOUT after {timeout}s (partial results kept)", file=sys.stderr)
    leanaudit.save_trace(out)
    reports = {}
    for line in out.splitlines():
        if line.startswith("MFB_PARSED "):
            _, n, ok = line.split()
            reports[n.split(".")[-1]] = {"parsed": ok == "true"}
        if line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            reports[r["theoremName"].split(".")[-1]] = r
    print(f"shard {k}: {len(rows)} rows, {len(reports)} statements audited in {time.monotonic() - t0:.0f}s",
          file=sys.stderr)
    return reports


def flags(r: dict) -> list[str]:
    """Compact, check-by-check list of what fired on one statement."""
    out = []
    if r.get("vacuousBy"):
        out.append("empty_domain" if r.get("vacuityKind") == "emptyDomain" else "vacuous_hypotheses")
    if r.get("refutedBy"):
        out.append("refuted")
    if r.get("trivialBy") and not r.get("vacuousBy"):
        out.append("trivial")
    if r.get("smuggledConclusion"):
        out.append("smuggled_conclusion")
    if r.get("logicRestatement"):
        out.append("logic_restatement")
    if r.get("unusedVariables"):
        out.append("unused_variable")
    if r.get("tautologicalConclusion"):
        out.append("tautology")
    if r.get("randomCounterexample"):
        out.append("random_counterexample")
    if r.get("defaultArguments"):
        out.append("default_argument")
    if r.get("singletonVariables"):
        out.append("singleton_domain")
    w = r.get("witness") or {}
    if w.get("applicable") and r.get("hypotheses") and not w.get("witness") and not r.get("vacuousBy") \
            and not r.get("negativeConclusion"):
        out.append("no_small_witness")
    if w.get("conclusionFailsAtWitness"):
        out.append("false_at_witness")
    out += sorted({"hazard:" + h["kind"] for h in r.get("hazards", [])})
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("data", type=Path)
    ap.add_argument("project", type=Path, help="Lake project with Mathlib (already built)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--all", action="store_true", help="include non-core rows")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--ids", type=Path, help="file with one row id per line: run only those rows")
    ap.add_argument("--shards", type=int, default=4)
    ap.add_argument("--rows-per-shard", type=int, default=40)
    ap.add_argument("--import", dest="imports", action="append", default=None)
    ap.add_argument("--timeout", type=int, default=5400)
    ap.add_argument("--parse-only", action="store_true",
                    help="only report which statements elaborate (fast; no audit)")
    ap.add_argument("--reuse", type=Path,
                    help="earlier results file; rows whose two statements both elaborated there are copied, not rerun")
    a = ap.parse_args()

    rows = [json.loads(l) for l in a.data.read_text(encoding="utf-8").splitlines() if l.strip()]
    sel = [(i, r) for i, r in enumerate(rows)
           if r["tier"] == "A_statement_fix" and r["kind"] in ("theorem", "lemma", "problem")
           and (a.all or r["core"]) and r["stmt_old"].strip() != r["stmt_new"].strip()]
    if a.ids:
        keep = {l.strip() for l in a.ids.read_text(encoding="utf-8").splitlines() if l.strip()}
        sel = [(i, r) for i, r in sel if r["id"] in keep]
    if a.limit:
        sel = sel[: a.limit]
    reused: dict[str, dict] = {}
    if a.reuse:
        for l in a.reuse.read_text(encoding="utf-8").splitlines():
            rec = json.loads(l)
            if rec["elaborated_old"] and rec["elaborated_new"]:
                reused[rec["id"]] = rec
    todo = [(i, r) for i, r in sel if r["id"] not in reused]
    if reused:
        print(f"reusing {len(sel) - len(todo)} rows from {a.reuse}", file=sys.stderr)
    chunks = [todo[j: j + a.rows_per_shard] for j in range(0, len(todo), a.rows_per_shard)]
    print(f"{len(todo)} rows in {len(chunks)} chunks, {a.shards} in parallel", file=sys.stderr)
    imports = a.imports or ["Mathlib"]
    project = a.project.resolve()
    reports: dict[str, dict] = {}
    with ThreadPoolExecutor(max_workers=a.shards) as ex:
        for res in ex.map(lambda kc: run_shard(kc[0], kc[1], project, imports, a.timeout, a.parse_only), enumerate(chunks)):
            reports.update(res)

    if a.parse_only:
        ok = {s: sum(bool(reports.get(f"mfb_{i}_{s}", {}).get("parsed")) for i, _ in todo) for s in ("old", "new")}
        both = sum(all(reports.get(f"mfb_{i}_{s}", {}).get("parsed") for s in ("old", "new")) for i, _ in todo)
        print(f"elaborated: old {ok['old']}/{len(todo)}, new {ok['new']}/{len(todo)}, both {both}/{len(todo)}")
        return

    with a.out.open("w", encoding="utf-8") as fh:
        for i, row in sel:
            if row["id"] in reused:
                fh.write(json.dumps(reused[row["id"]], ensure_ascii=False) + "\n")
                continue
            rec = {"id": row["id"], "source": row["source"], "core": row["core"],
                   "commit_subject": row.get("commit_subject", ""), "english": row.get("english", "")}
            for side in ("old", "new"):
                r = reports.get(f"mfb_{i}_{side}")
                # error recovery turns unknown identifiers into `sorry` inside the statement
                ok = bool(r and r.get("found") and "sorry" not in r.get("statement", ""))
                rec[f"elaborated_{side}"] = ok
                if ok:
                    v = leanaudit.judge(r, {}, [], None, statements_only=True)
                    rec[f"verdict_{side}"] = v.level
                    rec[f"flags_{side}"] = flags(r)
                    rec[f"reasons_{side}"] = v.reasons + v.review
                    rec[f"statement_{side}"] = r.get("statement", "")
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print(f"wrote {a.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
