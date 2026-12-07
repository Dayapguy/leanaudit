#!/usr/bin/env python3
"""Held-out evaluation on Left to Solve's human review labels.

Left to Solve (lefttosolve.com, repo lefttosolve2/open-math-agents) keeps one
formal statement per problem in `statements/<id>.lean` (namespace
`OMA.S_<id>`, theorem `main`, Mathlib only) and records human verdicts in
`content/open_review.json`:

  flagged    the formal statement does not say what the problem says
  confirmed  the statement was checked against the source and is faithful

None of these statements were used to tune leanaudit, so the flag rate on
`flagged` (recall) and on `confirmed` (false-positive rate) are held-out numbers.

    python bench/lts_heldout.py ~/repos/oma path/to/mathlib-project --out lts.jsonl \
        [--per-label 300] [--seed 1] [--shards 2] [--per-shard 25]

Each output line: id, label, direction (proof / disproof of the statement),
elaborated, level, flags, reasons, seconds per shard. With LEANAUDIT_TRACE=1
the per-tactic timing lines are kept in `<out>.tac`.
"""
from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_run import flags  # noqa: E402

ELAB_CHECK = """
open Lean Elab Command in
elab "#lts_elab " id:ident : command => do
  match (← getEnv).find? id.getId with
  | some ci => IO.println s!"LTS_ELAB {id.getId} {!ci.type.hasSorry && !ci.type.hasSyntheticSorry}"
  | none => IO.println s!"LTS_ELAB {id.getId} false"
"""

HEARTBEATS = 4000


def statement_body(src: str) -> tuple[str, list[str]]:
    """Split a statement file into its imports and the rest."""
    imports, body = [], []
    for line in src.splitlines():
        m = re.match(r"^import\s+(.+)$", line)
        (imports.extend(m.group(1).split()) if m else body.append(line))
    return "\n".join(body), imports


def namespace_of(src: str) -> str | None:
    m = re.search(r"^namespace\s+(OMA\.S_\w+)", src, re.M)
    return m.group(1) if m else None


def build_shard(items: list[dict], oma: Path) -> tuple[str, dict[str, str]]:
    core = leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, HEARTBEATS)
    parts, names = [], {}
    for k, it in enumerate(items):
        src = (oma / "statements" / f"{it['id']}.lean").read_text(encoding="utf-8")
        body, _ = statement_body(src)
        ns = namespace_of(src)
        if not ns:
            continue
        name = f"{ns}.main"
        names[name] = it["id"]
        # a section per file keeps a file's top-level `open`/`set_option` from leaking into the next
        parts.append(f"\nsection LtsItem{k}\n{body}\nend LtsItem{k}\n")
    head = "import Lean\nimport Mathlib\nset_option relaxedAutoImplicit false\n"
    prefix = head + "".join(parts) + "\n" + core + "\n"
    tail = ELAB_CHECK + "".join(f"#lts_elab {n}\n" for n in names)
    tail += "#leanaudit_many " + " ".join(names) + "\n"
    return prefix + tail, names, prefix


def run_shard(k: int, items: list[dict], oma: Path, project: Path, timeout: int) -> list[dict]:
    src, names, prefix = build_shard(items, oma)
    work = project / ".leanaudit"
    work.mkdir(exist_ok=True)
    f = work / f"Lts{k}.lean"
    f.write_text(src, encoding="utf-8")
    t0 = time.monotonic()
    try:
        p = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        out = p.stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        print(f"shard {k}: TIMEOUT", file=sys.stderr)
    secs = time.monotonic() - t0
    elab, reports, tac = {}, {}, []
    for line in out.splitlines():
        if line.startswith("LTS_ELAB "):
            _, n, ok = line.split()
            elab[n] = ok == "true"
        elif line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            reports[r["theoremName"]] = r
        elif line.startswith("LEANAUDIT_TAC "):
            tac.append(line)
    # random testing in its own processes (a Plausible evaluation can abort Lean), only where
    # the main audit found nothing degenerate
    def degenerate(r):
        return bool(r.get("vacuousBy") or r.get("refutedBy")
                    or (r.get("witness") or {}).get("conclusionFailsAtWitness"))
    test = [n for n in names if elab.get(n) and n in reports and reports[n].get("found")
            and not degenerate(reports[n])]
    t1 = time.monotonic()
    rnd = leanaudit.random_pass(project, prefix, test, timeout, tag=f"LtsRandom{k}") if test and RANDOM else {}
    for n, v in rnd.items():
        if n in reports:
            if v == leanaudit.CRASHED:
                reports[n]["randomCrashed"] = True
            elif v:
                reports[n]["randomCounterexample"] = v
    rsecs = time.monotonic() - t1
    rows = []
    by_id = {it["id"]: it for it in items}
    for n, i in names.items():
        it = dict(by_id[i])
        it["elaborated"] = elab.get(n, False)
        r = reports.get(n)
        if it["elaborated"] and r and r.get("found"):
            v = leanaudit.judge(r, {}, [], None, statements_only=True)
            it.update(level=v.level, flags=flags(r), reasons=v.reasons + v.review, report=r)
        else:
            it.update(level=None, flags=[], reasons=[], error=(r or {}).get("error"))
        it["shard_seconds"] = round(secs, 1)
        it["random_seconds"] = round(rsecs, 1)
        rows.append(it)
    for i in by_id:
        if i not in names.values():
            rows.append(dict(by_id[i], elaborated=False, level=None, flags=[], reasons=[], error="no namespace"))
    errs = [l for l in out.splitlines() if ": error:" in l][:3]
    print(f"shard {k}: {len(items)} statements, {sum(elab.values())} elaborated, {len(reports)} audited, "
          f"{secs:.0f}s + random {rsecs:.0f}s ({sum(1 for v in rnd.values() if v == leanaudit.CRASHED)} crashed) "
          f"{errs[:1]}", file=sys.stderr)
    if tac:
        with open(str(OUT) + ".tac", "a", encoding="utf-8") as fh:
            fh.write("\n".join(tac) + "\n")
    return rows


OUT: Path
RANDOM = True


def main() -> None:
    global OUT
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("oma", type=Path)
    ap.add_argument("project", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--labels", type=Path, help="open_review.json (default: <oma>/content/open_review.json)")
    ap.add_argument("--per-label", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--shards", type=int, default=2, help="Lean processes at once")
    ap.add_argument("--per-shard", type=int, default=25)
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--no-random", action="store_true", help="skip random testing (Plausible)")
    ap.add_argument("--ids", type=Path, help="file with one statement id per line: run exactly those")
    a = ap.parse_args()
    global RANDOM
    OUT = a.out
    RANDOM = not a.no_random
    labels = json.loads((a.labels or a.oma / "content" / "open_review.json").read_text(encoding="utf-8"))
    done = set()
    if a.out.exists():
        done = {json.loads(l)["id"] for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()}
    items = []
    rng = random.Random(a.seed)
    for lab in ("flagged", "confirmed"):
        ids = sorted(i for i in labels[lab] if (a.oma / "statements" / f"{i}.lean").exists())
        rng.shuffle(ids)
        if a.ids:
            wanted = set(a.ids.read_text(encoding="utf-8").split())
            ids = [i for i in ids if i in wanted]
        for i in ids[: len(ids) if a.ids else a.per_label]:
            proof = a.oma / "proofs" / f"{i}.lean"
            txt = proof.read_text(encoding="utf-8", errors="replace") if proof.exists() else ""
            direction = "disproof" if "OMA.disproof" in txt else "proof" if txt else "unknown"
            entry = labels[lab][i]
            note = entry.get("reason") or entry.get("note") or ""
            items.append({"id": i, "label": lab, "direction": direction, "review_note": note[:600]})
        print(f"{lab}: {len(ids)} with a statement file, sampled {min(len(ids), a.per_label)}", file=sys.stderr)
    todo = [it for it in items if it["id"] not in done]
    rng.shuffle(todo)  # mix labels across shards
    shards = [todo[k:k + a.per_shard] for k in range(0, len(todo), a.per_shard)]
    print(f"{len(todo)} to run in {len(shards)} shards", file=sys.stderr)
    with ThreadPoolExecutor(a.shards) as ex, open(a.out, "a", encoding="utf-8") as fh:
        for rows in ex.map(lambda ks: run_shard(ks[0], ks[1], a.oma, a.project, a.timeout), enumerate(shards)):
            for r in rows:
                fh.write(json.dumps(r, ensure_ascii=False) + "\n")
            fh.flush()


if __name__ == "__main__":
    main()
