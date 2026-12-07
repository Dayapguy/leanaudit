#!/usr/bin/env python3
"""Prototype: compare benchmark statements with an independent formalization.

A model formalizes the English claim without seeing either formal statement.
Lean then tries to prove `before -> indep`, `indep -> before`, `after -> indep`
and `indep -> after` by automation. Proved directions are kernel-checked.

    python bench/mfb_equiv.py formalize bench/llm_graded.jsonl --n 12 --out bench/equiv.jsonl
    python bench/mfb_equiv.py run bench/equiv.jsonl bench/data/mfb.jsonl mathtest   # on the Lean machine
    python bench/mfb_equiv.py fix bench/equiv.jsonl                                 # one repair round
    python bench/mfb_equiv.py summary bench/equiv.jsonl
"""
from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_regrade import LEAN_CMD  # noqa: E402
from mfb_run import HEADER, HEARTBEATS, PARSE_CHECK, theorem_src  # noqa: E402

FORMALIZE = """Formalize this mathematical claim as a Lean 4 theorem statement using Mathlib.

Claim:
{claim}

Write exactly one declaration, `theorem indep <binders> : <statement> := by sorry`.
Do not prove it. Use standard Mathlib names. If the claim is a yes/no question, state
the affirmative. Output only the Lean code in a ```lean block.
"""

FIX = """This Lean 4 + Mathlib statement of the claim below does not compile.

Claim:
{claim}

Code:
```lean
{code}
```

Lean errors:
{errors}

Fix it. Keep the meaning faithful to the claim. Output only the corrected
`theorem indep ... := by sorry` in a ```lean block.
"""


def load(p: Path) -> list[dict]:
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def save(p: Path, rows: list[dict]) -> None:
    p.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")


def extract_code(ans: str) -> str:
    m = re.search(r"```(?:lean4?)?\s*\n(.*?)```", ans, re.S)
    code = (m.group(1) if m else ans).strip()
    m = re.search(r"theorem\s+indep\b.*?:=\s*by\s+sorry", code, re.S)
    return m.group(0) if m else code


def formalize(a) -> None:
    graded = [r for r in load(a.graded)
              if all(r[f"graded_{s}"]["match"] in ("MATCH", "MINOR", "MAJOR") for s in ("old", "new"))]
    random.Random(0).shuffle(graded)
    pick = graded[: a.n]

    def one(r):
        code = extract_code(leanaudit.ask(a.llm_cmd, FORMALIZE.format(claim=r["english"])))
        return {"id": r["id"], "english": r["english"], "code": code, "attempts": 1}

    with ThreadPoolExecutor(max_workers=4) as ex:
        save(a.out, list(ex.map(one, pick)))


def run(a) -> None:
    rows = load(a.equiv)
    data = {json.loads(l)["id"]: (i, json.loads(l)) for i, l in
            enumerate(a.data.read_text(encoding="utf-8").splitlines()) if l.strip()}
    core = leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, HEARTBEATS)
    parts = ["import Lean\nimport Mathlib\n", HEADER]
    starts = []  # (first line, last line, row index) of each independent statement
    for k, r in enumerate(rows):
        i, row = data[r["id"]]
        r["index"] = i
        for side in ("old", "new"):
            parts.append(theorem_src(f"mfb_{i}_{side}", row[f"stmt_{side}"]))
        code = re.sub(r"theorem\s+indep\b", f"theorem indep_{i}", r["code"], count=1)
        first = "".join(parts).count("\n") + 2
        parts.append("\n" + code + "\n")
        starts.append((first, "".join(parts).count("\n"), k))
    cmds = [f"#mfb_parsed indep_{r['index']}" for r in rows]
    cmds += [f"#leanaudit_equiv mfb_{r['index']}_{s} indep_{r['index']}" for r in rows for s in ("old", "new")]
    src = "".join(parts) + "\nend MfbBench\n\n" + core + "\n" + PARSE_CHECK + "\n" + "\n".join(cmds) + "\n"
    project = a.project.resolve()
    f = project / ".leanaudit" / "Equiv.lean"
    f.parent.mkdir(exist_ok=True)
    f.write_text(src, encoding="utf-8")
    p = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                       capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=a.timeout)
    errors: dict[int, list[str]] = {}
    cur = None
    for line in p.stdout.splitlines():
        m = re.match(r".*?Equiv\.lean:(\d+):\d+: error: (.*)", line)
        if m:
            ln = int(m.group(1))
            cur = next((k for s, e, k in starts if s <= ln <= e), None)
            if cur is not None:
                errors.setdefault(cur, []).append(m.group(2))
            continue
        if cur is not None and line.startswith("  ") and len(errors[cur][-1]) < 600:
            errors[cur][-1] += "\n" + line
        elif line.startswith("MFB_PARSED "):
            _, n, ok = line.split()
            k = next(k for k, r in enumerate(rows) if f"indep_{r['index']}" == n.split(".")[-1])
            rows[k]["parsed"] = ok == "true"
        elif line.startswith("LEANAUDIT_EQUIV "):
            d = json.loads(line[len("LEANAUDIT_EQUIV "):])
            side = "old" if d["a"].endswith("_old") else "new"
            k = next(k for k, r in enumerate(rows) if f"indep_{r['index']}" == d["b"].split(".")[-1])
            rows[k][f"equiv_{side}"] = {"forward": d["forward"], "backward": d["backward"]}
        else:
            cur = None
    for k, r in enumerate(rows):
        r["errors"] = errors.get(k, [])
    save(a.equiv, rows)
    print(f"{sum(r.get('parsed', False) for r in rows)}/{len(rows)} independent statements compile", file=sys.stderr)


def fix(a) -> None:
    rows = load(a.equiv)

    def one(r):
        if r.get("parsed"):
            return r
        ans = leanaudit.ask(a.llm_cmd, FIX.format(claim=r["english"], code=r["code"],
                                                  errors="\n".join(r.get("errors", []))[:3000] or "(unknown)"))
        r["code"], r["attempts"] = extract_code(ans), r["attempts"] + 1
        return r

    with ThreadPoolExecutor(max_workers=4) as ex:
        save(a.equiv, list(ex.map(one, rows)))


PROVE = """Prove this implication between two Lean 4 + Mathlib statements.

Statement A (`{a}`):
```lean
{a_src}
```

Statement B (`{b}`):
```lean
{b_src}
```

Goal: `theorem {name} : (type_of% @{a}) → (type_of% @{b})`

Both A and B are stated with `sorry` proofs: you may NOT use `{a}` or `{b}` (or any
`sorry`, `admit`, `native_decide` or new axiom); work from the hypothesis `h : A`
only. If the implication is false, say so on the first line with the word FALSE and
a counterexample, and output no code. Otherwise output only
`theorem {name} : (type_of% @{a}) → (type_of% @{b}) := by ...` in a ```lean block.
"""

RETRY = """Your previous proof failed. Lean errors:
{errors}

Previous attempt:
```lean
{code}
```
Fix the proof (or answer FALSE with a counterexample if the implication does not hold).
"""

DIRS = {"forward": ("mfb", "indep"), "backward": ("indep", "mfb")}
SAFE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _names(i: int, side: str, d: str) -> tuple[str, str, str]:
    a, b = (f"mfb_{i}_{side}" if x == "mfb" else f"indep_{i}" for x in DIRS[d])
    return a, b, f"pf_{i}_{side}_{d}"


def _todo(r: dict):
    """(side, direction) pairs that automation did not settle and no proof has closed yet."""
    for side in ("old", "new"):
        for d in DIRS:
            if r.get(f"equiv_{side}", {}).get(d):
                continue
            p = r.setdefault("proofs", {}).get(f"{side}_{d}", {})
            if p.get("ok") or p.get("false"):
                continue
            yield side, d


def prove_ask(a) -> None:
    """One round: ask for a proof of every open direction (with Lean feedback after round 1)."""
    rows = load(a.equiv)
    data = {json.loads(l)["id"]: json.loads(l) for l in a.data.read_text(encoding="utf-8").splitlines() if l.strip()}
    jobs = [(r, side, d) for r in rows if r.get("parsed") for side, d in _todo(r)]

    def one(job):
        r, side, d = job
        i = int(r["index"])
        an, bn, name = _names(i, side, d)
        src = {f"mfb_{i}_{side}": theorem_src(f"mfb_{i}_{side}", data[r["id"]][f"stmt_{side}"]),
               f"indep_{i}": re.sub(r"theorem\s+indep\b", f"theorem indep_{i}", r["code"], count=1)}
        prompt = PROVE.format(a=an, b=bn, a_src=src[an], b_src=src[bn], name=name)
        p = r["proofs"].get(f"{side}_{d}", {})
        if p.get("code"):
            prompt += RETRY.format(errors="\n".join(p.get("errors", []))[:3000] or "(none)", code=p["code"])
        ans = leanaudit.ask(a.llm_cmd, prompt)
        rnd = p.get("round", 0) + 1
        if ans.strip().upper().startswith("FALSE"):
            # a claimed counterexample is only a model judgment; kept, but not counted as proof
            r["proofs"][f"{side}_{d}"] = {"round": rnd, "claimedFalse": ans.strip()[:800], "false": True}
            return
        m = re.search(r"```(?:lean4?)?\s*\n(.*?)```", ans, re.S)
        code = (m.group(1) if m else ans).strip()
        r["proofs"][f"{side}_{d}"] = {"round": rnd, "code": code}

    with ThreadPoolExecutor(max_workers=4) as ex:
        list(ex.map(one, jobs))
    save(a.equiv, rows)
    print(f"asked for {len(jobs)} proofs", file=sys.stderr)


def prove_check(a) -> None:
    """Compile every pending proof in one file; a proof counts only if it elaborates and
    `#print axioms` shows nothing beyond propext / Classical.choice / Quot.sound."""
    rows = load(a.equiv)
    data = {json.loads(l)["id"]: json.loads(l) for l in a.data.read_text(encoding="utf-8").splitlines() if l.strip()}
    parts = ["import Mathlib\n", HEADER]
    spans = []  # (first line, last line, row, key)
    pending = []
    for k, r in enumerate(rows):
        if not r.get("parsed"):
            continue
        i = int(r["index"])
        for side in ("old", "new"):
            parts.append(theorem_src(f"mfb_{i}_{side}", data[r["id"]][f"stmt_{side}"]))
        parts.append(re.sub(r"theorem\s+indep\b", f"theorem indep_{i}", r["code"], count=1) + "\n")
        for key, p in r.get("proofs", {}).items():
            if not p.get("code") or p.get("ok") is not None and p.get("checkedRound") == p["round"]:
                continue
            side, d = key.split("_")
            an, bn, name = _names(i, side, d)
            bad = re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b", p["code"])
            if bad or not re.match(rf"\s*theorem\s+{name}\b", p["code"]):
                p.update(ok=False, checkedRound=p["round"],
                         errors=[f"rejected: {'uses ' + bad.group(1) if bad else 'wrong theorem name'}"])
                continue
            first = "".join(parts).count("\n") + 2
            parts.append("\n" + p["code"] + "\n")
            spans.append((first, "".join(parts).count("\n"), k, key))
            pending.append((k, key, name))
    parts.append("\nend MfbBench\n\n")
    parts += [f"#print axioms {name}\n" for _, _, name in pending]
    project = a.project.resolve()
    f = project / ".leanaudit" / "Prove.lean"
    f.parent.mkdir(exist_ok=True)
    f.write_text("".join(parts), encoding="utf-8")
    p = subprocess.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], cwd=project,
                       capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=a.timeout)
    errs: dict[tuple[int, str], list[str]] = {}
    axioms: dict[str, str] = {}
    cur = None
    for line in p.stdout.splitlines():
        m = re.match(r".*?Prove\.lean:(\d+):\d+: error: (.*)", line)
        if m:
            ln = int(m.group(1))
            cur = next(((k, key) for s, e, k, key in spans if s <= ln <= e), None)
            if cur:
                errs.setdefault(cur, []).append(m.group(2))
            continue
        m = re.match(r"'(pf_\S+)' (depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if m:
            axioms[m.group(1)] = m.group(3) or ""
            cur = None
        elif cur and line.startswith("  ") and len(errs[cur][-1]) < 800:
            errs[cur][-1] += "\n" + line
        else:
            cur = None
    for k, key, name in pending:
        pr = rows[k]["proofs"][key]
        used = {x.strip() for x in axioms.get(name, "sorryAx").split(",") if x.strip()}
        e = errs.get((k, key), [])
        if not e and not used <= SAFE_AXIOMS:
            e = [f"proof depends on {sorted(used - SAFE_AXIOMS)}"]
        pr.update(ok=not e, errors=e, checkedRound=pr["round"])
    save(a.equiv, rows)
    print(f"{sum(rows[k]['proofs'][key]['ok'] for k, key, _ in pending)}/{len(pending)} proofs check", file=sys.stderr)


def summary(a) -> None:
    rows = load(a.equiv)
    ok = [r for r in rows if r.get("parsed")]
    print(f"{len(ok)}/{len(rows)} independent formalizations compile")

    def mark(r, side, d):
        if r.get(f"equiv_{side}", {}).get(d):
            return "✓a"   # automation
        p = r.get("proofs", {}).get(f"{side}_{d}", {})
        return "✓p" if p.get("ok") else "✗?" if p.get("false") else "?"
    for r in ok:
        fmt = lambda s: f"→{mark(r, s, 'forward')} ←{mark(r, s, 'backward')}"
        print(f"- {r['id'][:72]}  before {fmt('old')}  after {fmt('new')}")
    for side in ("old", "new"):
        both = sum(all(mark(r, side, d).startswith("✓") for d in DIRS) for r in ok)
        print(f"{'before fix' if side == 'old' else 'after fix '}: equivalence proved for {both}/{len(ok)}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("formalize")
    f.add_argument("graded", type=Path)
    f.add_argument("--n", type=int, default=12)
    f.add_argument("--out", type=Path, required=True)
    f.add_argument("--llm-cmd", default=LEAN_CMD)
    r = sub.add_parser("run")
    r.add_argument("equiv", type=Path)
    r.add_argument("data", type=Path)
    r.add_argument("project", type=Path)
    r.add_argument("--timeout", type=int, default=3600)
    x = sub.add_parser("fix")
    x.add_argument("equiv", type=Path)
    x.add_argument("--llm-cmd", default=LEAN_CMD)
    s = sub.add_parser("summary")
    s.add_argument("equiv", type=Path)
    pa = sub.add_parser("prove-ask")
    pa.add_argument("equiv", type=Path)
    pa.add_argument("data", type=Path)
    pa.add_argument("--llm-cmd", default=LEAN_CMD)
    pc = sub.add_parser("prove-check")
    pc.add_argument("equiv", type=Path)
    pc.add_argument("data", type=Path)
    pc.add_argument("project", type=Path)
    pc.add_argument("--timeout", type=int, default=3600)
    a = ap.parse_args()
    {"formalize": formalize, "run": run, "fix": fix, "summary": summary,
     "prove-ask": prove_ask, "prove-check": prove_check}[a.cmd](a)


if __name__ == "__main__":
    main()
