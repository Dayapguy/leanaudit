# How it works

1. **Proof integrity**: `collectAxioms` on each theorem, plus kernel replay of
   every project module with `leanchecker` (shipped with Lean). From Lean 4.36
   on, `leanexport` writes the modules' declarations, with everything they use
   down to the axioms, to a file, and `leanchecker --from-export` re-checks it
   in a fresh kernel (see [Kernel replay through `leanexport`](results.md#kernel-replay-through-leanexport)). Older
   toolchains run `leanchecker MODULE` on each module.
2. **Source scan**: regexes over the project for `debug.skipKernelTC`,
   environment hacking, `implemented_by`, local or priority instances, custom
   notation and macros, and `#eval`/`run_cmd`. Hits inside a theorem's range
   affect that theorem's verdict.
3. **Statement checks**: a Lean metaprogram (`LeanAudit.lean`) pasted into a
   generated file and run with `lake env lean` in the target project, so it
   always uses the project's own Lean version. It runs these checks:
   - vacuity: contradictory hypotheses, or variables of an empty type
     (`Empty`, `Fin 0`, `Fin n` with `n = 0`). This is skipped when the
     conclusion is `False` or a negation, where unsatisfiable premises are the point.
   - restated conclusion: a hypothesis, or a conjunct of one, equal to the
     conclusion even behind irreducible project definitions
   - tautological conclusions by shape: `t = t`, `P ∨ ¬P`, `True`, `P ↔ P`
   - variables that occur nowhere in the elaborated statement (coercion and
     notation games), and variables over one-element types (`Unit`, `Fin 1`)
   - binders with a default value, `(S : T := v)`: they look like a
     definition, but the theorem is still about every `S`. MISLEADING for a
     statement still to be proved (a benchmark problem), REVIEW for a proved
     theorem, since a proof for every `S` covers the intended one. 215 of
     misformal-bench's 1,206 statement fixes remove exactly this pattern
     (PutnamBench's `(f : ℕ := {…}.ncard)` style)
   - triviality (info only): the statement closes by automation alone
   - witness search: small ℕ/ℤ/Bool values satisfying all hypotheses, checking
     the conclusion there with `decide`
   - random testing with Plausible (when the project has it; Mathlib does), for
     counterexamples at values the witness search never reaches (`n := 79`).
     It runs as `#leanaudit_random` in separate Lean processes. Plausible
     evaluates compiled code, which ignores heartbeats and can abort Lean
     (`INTERNAL PANIC: Nat.pow exponent is too big`), so each result goes to
     a log file as it is found. A theorem that crashes or runs past 15 s is
     recorded as such and the rest are retried. A counterexample is
     MISLEADING for a statement to be proved and REVIEW for a proved theorem.
     It is not kernel-checked.
   - transitive closure of project (non-library) declarations in the
     statement, each tested for always true / always false (defs and Prop
     inductives, universe-polymorphic ones included), class-valued definitions
     at library types (seen through `abbrev` aliases, so `local` and `scoped`
     instances are caught), `opaque` constants, explicit arguments a
     definition never uses (`def hiddenZero (_ : ℕ) : ℕ := 0`), and hazards
     inside their bodies (a note, except for direct calls like `Nat.sub a b`)
   - type-aware hazards: ℕ subtraction, integer division, `/ 0`, `% 0`,
     division by a literal 0, `Fin` literals that wrap, casts after
     truncation, fallback functions (`headD`, `getD`…), junk-value functions,
     whether written as notation or as direct calls (`Nat.sub`)
   - guard discharge: for ℕ subtraction, field division, `%`, `x⁻¹`, `√` and
     `log`, each occurrence's side condition (`b ≤ a` for `a - b`, `y ≠ 0`,
     `0 ≤ x`, …) is proved from what is in scope there: the premises, an
     enclosing `if` condition, the left side of `∧`, the negated left side of
     `∨`, and `i ∈ s` inside `∑ i ∈ s`. When every occurrence's condition has
     a kernel-checked proof (`omega`, `simp_all … <;> omega`, `positivity`,
     `grind`), the hazard becomes a note. ℕ/ℤ division stays: rounding is
     not a side condition.
   - project notation in a statement's source (its proof is not searched), and
     `open scoped … in`. It is MISLEADING only when the statement is trivial and
     mentions no project definition; otherwise REVIEW
4. **Review packet**: the docstring next to the elaborated statement, its
   fully explicit form (instances and coercions visible), and the bodies of
   every project definition it uses. `--llm-cmd` makes two separate model calls
   per main theorem (every theorem with `--llm-all`).
   The first is a blind back-translation: the model never sees the claim, so it
   can't rationalize toward it. The second compares that reading with the
   claim (`--claim`, or else the theorem's name and docstring; a name alone is
   held only to what its words promise) and grades it
   MATCH, MINOR or MAJOR. Attribution, wording and degenerate-value
   conventions don't count. MAJOR turns PASS into REVIEW and is labeled as
   model judgment.
5. **Concrete-case probes** (`--probe`): the model reads the claim and picks
   up to 5 test points (values for every variable, plus what the claim says
   holds there). Lean instantiates the formal statement at each point and
   settles each hypothesis and the conclusion by automation. If Lean proves
   every hypothesis and refutes the conclusion, that is a kernel-checked
   counterexample and the verdict is MISLEADING. If Lean refutes a hypothesis
   where the claim applies, the formal statement excludes a case the claim
   covers (REVIEW). The model only chooses points; Lean decides.

Each automation attempt has its own heartbeat budget, and each statement has
a total budget of 8 attempts. When it runs out, the remaining checks are
skipped and the report says so (`automationBudgetExhausted`).

## Which theorems are audited

`--main-only` audits only a project's main theorems: those no other project
declaration uses. In a sweep most theorems are helper lemmas: on PFR this
keeps 173 of 1,037 (43 s instead of 160 s for the statement audit), on
Carleson 394 of 2,723 (153 s instead of 50 min). It includes every theorem at
the end of a chain, such as `PFR_conjecture`, `torsion_PFR`,
`classical_carleson_theorem` and the `Challenge`/`Solution` statements. It
skips a headline result that the project itself goes on to use: Carleson's
`metric_carleson` (used by its corollaries) and PFR's `weak_PFR_int` (used in
`PFR/Examples.lean`). Name those on the command line to audit them too.

## What the kernel replay does and does not show

A module that the kernel replay reports `ok` can still contain a FAIL theorem.
The replay checks that every proof typechecks, and a proof that uses `sorry` or an
axiom typechecks; the axioms are what makes it FAIL.

- Kernel replay checks what `leanexport` exports. A declaration whose name has
  macro scopes is checked only through the declarations that use it, and on
  toolchains after 4.37 a false rejection by the export checker
  (lean4#15643) can no longer be cross-checked, so it stays FAIL.
