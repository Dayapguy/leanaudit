#!/usr/bin/env python3
"""Evaluate `#leanaudit_sae` (structural equivalence, after SAE, Yu et al. 2026)
on misformal-bench pairs.

For each pair whose old (buggy) and new (fixed) statement both elaborate against
plain Mathlib, an LLM writes a *blind* formalization from the English alone.
Then:
  old ~ new    must never be `equivalent` (the fix changed the meaning): a soundness check
  new ~ blind  `equivalent` means an independent formalization agrees with the fix
  old ~ blind  `equivalent` means the blind one reproduced the bug (or the pair is cosmetic)

    python bench/sae_eval.py blind --out blind.jsonl            # local: LLM calls
    python bench/sae_eval.py lean --blind blind.jsonl --out Sae.lean   # Lean file to run in a Mathlib project
    python bench/sae_eval.py score --blind blind.jsonl --log sae.log
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_run import theorem_src  # noqa: E402

PROMPT = """Formalize the following mathematical statement in Lean 4 with Mathlib.

Rules:
- Output exactly one Lean code block containing exactly one declaration:
  `theorem blind <binders> : <statement> := by sorry`
- Do not prove it. No imports, no `open`, no auxiliary definitions; write names fully qualified
  (e.g. `Real.sqrt`, `Finset.range`, `Nat.Prime`).
- If the problem asks to find or determine a value, state the claim with the answer written
  explicitly in the statement.
- If several parts are asked, formalize only what a single theorem would naturally state for the
  main claim.

Statement:
{english}
"""

HEADER = """import Mathlib
set_option relaxedAutoImplicit false
open BigOperators Real Nat Topology Rat

syntax "answer(" term ")" : term
macro_rules | `(answer($t)) => pure t
"""


def load(p: Path) -> list[dict]:
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def pairs(results: Path) -> list[dict]:
    rows = {r["id"]: r for r in load(HERE / "data" / "mfb.jsonl")}
    return [rows[r["id"]] for r in load(results) if r.get("elaborated_old") and r.get("elaborated_new")]


def extract(text: str) -> str | None:
    m = re.search(r"```(?:lean4?|)\s*\n(.*?)```", text, re.S)
    code = (m.group(1) if m else text).strip()
    m = re.search(r"\btheorem\s+\S+(.*?):=\s*by\s+sorry", code, re.S)
    return m.group(1).strip() if m else None


def blind(a) -> None:
    ps = pairs(a.results)
    done = {r["id"] for r in load(a.out)} if a.out.exists() else set()
    todo = [p for p in ps if p["id"] not in done]

    def one(p):
        txt = leanaudit.ask(a.llm_cmd, PROMPT.format(english=p["english"][:4000]))
        return {"id": p["id"], "blind": extract(txt), "raw": txt[:3000]}

    with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "a", encoding="utf-8") as fh:
        for r in ex.map(one, todo):
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")
            fh.flush()
            print(r["id"], "ok" if r["blind"] else "NO CODE", file=sys.stderr)


def lean(a) -> None:
    ps = {p["id"]: p for p in pairs(a.results)}
    parts, cmds = [HEADER, "\nsection SaeEval\n"], []
    for k, b in enumerate(load(a.blind)):
        if not b["blind"] or b["id"] not in ps:
            continue
        p = ps[b["id"]]
        parts.append(f"\n-- {b['id']}\n")
        parts.append(theorem_src(f"sae_{k}_old", p["stmt_old"]))
        parts.append(theorem_src(f"sae_{k}_new", p["stmt_new"]))
        sep = "" if b["blind"].startswith(("(", "{", "[", "⦃", ":")) else " "
        parts.append(f"theorem sae_{k}_blind{sep}{b['blind']} := by sorry\n")
        cmds += [f"#sae_if sae_{k}_old sae_{k}_new\n", f"#sae_if sae_{k}_new sae_{k}_blind\n",
                 f"#sae_if sae_{k}_old sae_{k}_blind\n"]
    parts.append("\nend SaeEval\n\n" + leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, 4000) + SAE_IF)
    a.out.write_text("".join(parts + cmds), encoding="utf-8")
    print(f"{len(cmds) // 3} pairs -> {a.out}")


SAE_IF = """
open Lean Elab Command in
/-- `#leanaudit_sae` when both statements elaborated, else a marker line. -/
elab "#sae_if " a:ident b:ident : command => do
  let ok (n : Name) : CommandElabM Bool := do
    match (← getEnv).find? n with
    | some ci => return !ci.type.hasSorry && !ci.type.hasSyntheticSorry
    | none => return false
  if (← ok a.getId) && (← ok b.getId) then elabCommand (← `(#leanaudit_sae $a $b))
  else IO.println s!"SAE_SKIP {a.getId} {b.getId}"
"""


def score(a) -> None:
    blinds = load(a.blind)
    res: dict[tuple[str, str], str] = {}
    for line in a.log.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("LEANAUDIT_SAE "):
            j = json.loads(line[len("LEANAUDIT_SAE "):])
            res[(j["a"].split(".")[-1], j["b"].split(".")[-1])] = (j.get("sae") or {}).get("result", "none")
        elif line.startswith("SAE_SKIP "):
            _, x, y = line.split()
            res[(x, y)] = "not_elaborated"
    n = sum(1 for b in blinds if b["blind"])
    print(f"pairs: {len(blinds)}, blind formalization produced: {n}")
    for kind in ("old~new", "new~blind", "old~blind"):
        x, y = kind.split("~")
        c = Counter(v for (p, q), v in res.items() if p.endswith("_" + x) and q.endswith("_" + y))
        print(f"  {kind:10} {dict(c.most_common())}")
    both = [k for k in range(len(blinds))
            if res.get((f"sae_{k}_new", f"sae_{k}_blind")) == "equivalent"
            and res.get((f"sae_{k}_old", f"sae_{k}_blind")) == "equivalent"]
    print("  blind equivalent to both old and new (cosmetic fix or SAE unsound):", [blinds[k]["id"] for k in both])
    on = [k for k in range(len(blinds)) if res.get((f"sae_{k}_old", f"sae_{k}_new")) == "equivalent"]
    print("  old equivalent to new:", [blinds[k]["id"] for k in on])


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("blind")
    b.add_argument("--results", type=Path, default=HERE / "results.jsonl")
    b.add_argument("--out", type=Path, required=True)
    b.add_argument("--llm-cmd", default="claude -p --model sonnet --strict-mcp-config")
    b.add_argument("--jobs", type=int, default=2)
    l = sub.add_parser("lean")
    l.add_argument("--results", type=Path, default=HERE / "results.jsonl")
    l.add_argument("--blind", type=Path, required=True)
    l.add_argument("--out", type=Path, required=True)
    s = sub.add_parser("score")
    s.add_argument("--blind", type=Path, required=True)
    s.add_argument("--log", type=Path, required=True)
    a = ap.parse_args()
    {"blind": blind, "lean": lean, "score": score}[a.cmd](a)


if __name__ == "__main__":
    main()
