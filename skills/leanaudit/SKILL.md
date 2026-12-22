---
name: leanaudit
description: Check that Lean 4 theorems genuinely prove what they claim, before reporting them as verified. Use after writing or editing Lean proofs, when asked whether a Lean project really proves its claims, or when reviewing Lean code another agent wrote. Catches sorry, custom axioms, native_decide, kernel bypasses, vacuous or contradictory hypotheses, always-true definitions, notation hijacks and statements false at small values.
---

# leanaudit

leanaudit audits a Lean 4 project theorem by theorem. It answers two questions:
**is the proof real**, and **does the statement say what's claimed**? The first
it checks mechanically. For the second it can only answer "no", "needs a look"
or, with `--llm-cmd`, a model's judgment; "not checked" means nobody has
compared the statement with a claim. It does not decide whether a statement
matches its English claim. That comparison is still your job, and the brief output is laid out to
make it quick.

## Run it

You need a checkout of https://github.com/Dayapguy/leanaudit and a Lean project
that builds (`lake build`). From anywhere:

```
python /path/to/leanaudit/leanaudit.py PROJECT [Full.theorem.name ...] --brief
```

- Name the theorems you claim to have proved. With no names it audits every
  theorem in the project, which on a large project is thousands of lines.
- Exit code: 0 all PASS, 1 something needs REVIEW, 2 something is FAIL or
  MISLEADING.
- It prints progress on stderr, including a line every minute during long
  phases. On a core-only project a run takes seconds to a few minutes. On a
  Mathlib project expect minutes, and about 16 GB of RAM for large ones.
- For a project you don't trust (Linux only): add `--sandbox`.
- `--json FILE` writes everything as JSON. The Markdown report
  (`PROJECT/leanaudit-report.md`, or `--out`) has the full details.
- On Windows, read the report as UTF-8 (`Get-Content -Encoding utf8`).

## Read the verdicts

| Verdict | Meaning | What to do |
|---|---|---|
| FAIL | The proof can't be trusted: `sorry`, a custom axiom, `native_decide`, `unsafe`, a kernel bypass, or the kernel replay rejected it. | Fix the proof. Replace `native_decide` by `decide` or `rfl` where it works. |
| MISLEADING | The proof is valid, but the statement is empty or not what it looks like: contradictory hypotheses, a hypothesis that restates the conclusion, a definition that is always true or false, an instance that redefines `+`. | Fix the statement, not the proof. |
| REVIEW | The proof is sound, but a specific part needs a reader: ℕ subtraction, division by zero, an `opaque` constant and the like. | Check each listed item against the claim; add the missing hypothesis if the claim needs one. |
| PASS | No known red flag. | **Still compare the statement with the claim.** |

A module listed as `ok` under kernel replay can still contain a FAIL theorem.
The replay checks that each proof typechecks, and a proof that uses `sorry` or
an axiom typechecks.

## PASS is not "faithful"

Most real misformalizations are statements that are well-formed, provable and
wrong: a missing "prime", an off-by-one bound, a definition that admits 0 and 1.
No check flags those. For every theorem you report as proved:

1. Read the `statement:` line the brief output prints (the statement as Lean
   elaborated it, not the source text) and compare it with the claim word by
   word: quantifiers, every hypothesis, every constant, the types (ℕ subtraction
   truncates, `x / 0 = 0`).
2. Read `The proof's witnesses:` when present. A witness taken from the
   statement itself (the number as its own "prime factor") usually means the
   statement is weaker than intended.
3. Read `... at small values:` for each project predicate. `IsPrime` true at
   0 or 1 is a broken definition.
4. If the claim is in a docstring or `--claim "..."`, `--llm-cmd CMD` adds an
   independent model reading of the statement and a comparison with the claim
   (two model calls per theorem; it can be wrong, and the report says so).
   Without theorem names it reads only theorems no other project declaration
   uses; `--llm-all` reads the helper lemmas too.

## Typical loop

1. Prove the theorems.
2. Run leanaudit on them with `--brief`.
3. Fix every FAIL and MISLEADING; read every REVIEW item; compare every PASS
   statement with its claim.
4. Run again (unchanged theorems are cached, so re-runs are fast) until the
   exit code is 0 and every statement matches its claim.
5. When you report, say which theorems leanaudit passed and that you compared
   their statements with the claims yourself.
