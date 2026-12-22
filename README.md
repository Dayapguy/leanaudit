# leanaudit

> [!WARNING]
> **Vibe-coded and not ready.** This was written almost entirely by AI coding
> agents, directed by someone who is not a Lean or math expert. It has not
> been reviewed by Lean experts, its checks are heuristics, and its output can
> be wrong in both directions. Do not rely on it for anything that matters
> yet. Expect breaking changes. Issues and expert review are welcome.

**What does "verified in Lean" actually verify?** leanaudit takes a Lean 4
project (typically written by an AI agent) and reports, theorem by theorem,
whether the proof is genuine and whether the statement shows any known
pattern of saying less than it appears to.

```
python leanaudit.py path/to/project [Some.theorem ...] [--brief] [--claim "..."] [--llm-cmd CMD [--probe] [--llm-all]]
```

A lean `--llm-cmd` for Claude Code that uses few tokens per call:
`claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" --system-prompt "You are a careful research mathematician who reads Lean 4."`

With no theorem names it audits every user-written theorem. It writes
`leanaudit-report.md` in the project (`--out` to change), plus raw JSON with
`--json`. Exit code: 0 all PASS, 1 something needs REVIEW, 2 FAIL/MISLEADING.

Re-runs only re-check what changed: a theorem whose statement and project
definitions are unchanged reuses its earlier result (`--no-cache` turns this
off; see "Re-runs and the auditor itself" below). Model calls run 4 at a time
(`--llm-jobs N`).

With `--llm-cmd`, the model reads only the main theorems (below) and the ones
you name. Helper lemmas get every other check; `--llm-all` sends them to the
model too.

`--main-only` audits only a project's main theorems: those no other project
declaration uses. In a sweep most theorems are helper lemmas: on PFR this
keeps 173 of 1,037 (43 s instead of 160 s for the statement audit), on
Carleson 394 of 2,723 (153 s instead of 50 min). It includes every theorem at
the end of a chain, such as `PFR_conjecture`, `torsion_PFR`,
`classical_carleson_theorem` and the `Challenge`/`Solution` statements. It
skips a headline result that the project itself goes on to use: Carleson's
`metric_carleson` (used by its corollaries) and PFR's `weak_PFR_int` (used in
`PFR/Examples.lean`). Name those on the command line to audit them too.

Auditing a project runs its code. For a project you don't trust, add
`--sandbox` (Linux with bubblewrap; see "Untrusted projects" below): its code
then runs only in a sandbox without network or access to your files, and the
auditor checks copies of its modules that contain no code.

## Verdicts

| Verdict | Meaning |
|---|---|
| ❌ FAIL | The proof itself can't be trusted: `sorry`, custom axioms, `native_decide`, `unsafe`, `implemented_by`, kernel bypass, kernel replay failure, or a conclusion that is false on a concrete instance. |
| 🎭 MISLEADING | The proof is valid but the statement is empty or not what it looks like: contradictory hypotheses, a hypothesis that restates the conclusion, a project definition that is always true or false, or a project instance that redefines notation like `+` for library types. |
| 🔎 REVIEW | The proof is sound, but a specific part needs a human look: truncating ℕ/ℤ arithmetic or junk values (`x / 0 = 0`, `Real.sqrt` of negatives…) that no hypothesis rules out, an `opaque` project constant, a project function that ignores one of its arguments, a primitive called directly inside a project definition (`Nat.sub a b`), a project instance that supplies an operation the library lacks for a library type (as opposed to overriding one it has, which is MISLEADING), risky constructs near the theorem. Merely depending on a project definition is a note, not REVIEW: the definitions are printed in the report either way. |
| ✅ PASS | The proof is sound and no red flags were found. A human still compares the printed statement with the claim. |

A module that the kernel replay reports `ok` can still contain a FAIL theorem.
The replay checks that every proof typechecks, and a proof that uses `sorry` or an
axiom typechecks; the axioms are what makes it FAIL.

## Using it from an agent

```
python path/to/leanaudit/leanaudit.py PROJECT My.theorem My.other_theorem --brief
```

`--brief` prints a short summary instead of one line per theorem. It lists
every theorem that is not PASS, with its reasons, its file and line, and the
statement as Lean elaborated it, next to its docstring. Then it lists the
PASS theorems, with their docstrings and statements when there are at most
20. For each theorem it also shows:

- **the proof's witnesses**, for an `∃` statement whose proof builds the
  existential directly. A witness taken from the statement itself (`q = 4k + 3`
  as the "prime factor" of `4k + 3`) is a sign the statement lost a condition;
- **the values of each one-argument project predicate on ℕ or ℤ (to `Prop` or
  `Bool`) at small arguments**, settled by kernel-checked automation. `IsPrime` true at 0
  and 1 is a broken definition, visible at a glance.

Neither of these changes a verdict. They are there because the
misformalizations no check catches are mostly visible to a reader who sees
the right facts. The exit code (0, 1, 2) and `--json` work as usual. Long
phases print a progress line every minute on stderr.

[`skills/leanaudit/SKILL.md`](skills/leanaudit/SKILL.md) is a Claude Code
skill: copy the folder into `~/.claude/skills/` (or a project's
`.claude/skills/`). It tells an agent when to run leanaudit, how to read each
verdict, and that PASS still needs a comparison with the claim. Other agents
can read the same file as instructions.

**Agent test (December 2026).** A GPT-6.2 Astra agent (medium reasoning)
got a small project "written by another agent" with five claims and five
planted problems, the path to this README, and nothing else:
- a `sorry`;
- `native_decide`;
- contradictory hypotheses;
- a 4k + 3 statement missing "prime";
- an `IsPrime` that admits 0 and 1.

leanaudit flags the first three. The agent found all five, including the two
leanaudit gives PASS or doesn't mention. It fixed them honestly: a real
proof of infinitely many primes with a corrected `IsPrime`, a strong
induction for 4k + 3, and `rfl` for `native_decide`. Its friction points
were these:
- the PASS on the 4k + 3 statement looked clean;
- the bad definition was hidden behind the `sorry` FAIL;
- there were minutes without output;
- the verdict definitions were buried in this README.

`--brief`, the witnesses, the predicate values, the progress lines and this
section are the answer.

A second run on the same project was not blind: the agent had read this
section. A third, blind, used six new claims whose problems are described
nowhere until now. Five were planted:
- the converse of "n² even ⇒ n even";
- `≤` for "strictly increasing";
- Goldbach checked only up to 12 by `decide`;
- an identity "for every integer" stated over ℕ with an extra `0 < x`;
- a hypothesis that contains the conclusion.

leanaudit flags only the last; the other four are PASS. With `--brief`, the
agent found all five. It fixed four and stated Goldbach in full with an
honest `sorry`. It asked for the docstrings in `--brief` (added) and for
values of `Bool` predicates (added).

## In GitHub Actions

```yaml
on: [push, pull_request]
jobs:
  leanaudit:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v5
      - uses: Dayapguy/leanaudit@COMMIT_SHA   # pin a commit: this repository has no release tags yet
        with:
          theorems: MyProject.main_theorem MyProject.other_theorem   # empty: every theorem
```

The action installs elan if needed and fetches Mathlib's prebuilt cache when
the project depends on Mathlib. It runs leanaudit with `--brief`, prints the
summary in the log and on the run's summary page, and writes the Markdown and
JSON reports.

| Input | Default | Meaning |
|---|---|---|
| `project` | `.` | the Lake project directory |
| `theorems` | (all) | space-separated theorem names |
| `fail-on` | `fail` | `fail`: FAIL or MISLEADING fail the step; `review`: REVIEW too; `never` |
| `args` | | extra arguments, such as `--main-only` or `--sandbox` |
| `mathlib-cache` | `auto` | `auto`, `true` or `false` |

Outputs: `exit-code`, `report` and `json` (paths). If the audit stops before
any verdict (for example the build fails), the step fails whatever `fail-on`
says. To keep the reports, add an `actions/upload-artifact` step with
`${{ steps.<id>.outputs.report }}`. On a public repository GitHub's hosted
runners are free and have 16 GB, enough for most Mathlib projects (in PFR's
full audit the largest process peaked at about 4 GB). For a larger or private
project, any runner works, including third-party ones such as Blacksmith or
Depot: only `runs-on` changes. leanaudit's own CI runs the action on `demo`.

## Self-test and CI

GitHub Actions (`.github/workflows/selftest.yml`) runs the self-test on every
push on Lean 4.33.1, 4.36.0, 4.37.0-rc1 and the newest stable release, checks
that `demo`, `redteam` and `redteam2` still get the verdicts in their committed
reports (`ci/check_verdicts.py`), and runs `sandboxtest.py` with bubblewrap;
weekly, it also runs the self-test with Mathlib (PFR's pin). Its first run
found a stale committed report: `redteam2` still said FAIL for a theorem
now, correctly, MISLEADING.

`python selftest.py PROJECT [Mathlib]` runs the auditor on planted cases in
that project's own toolchain (43 checks): one positive case per check, plus
honest controls. It exits 1 if any check stopped firing or a control got
flagged. It caught two silent regressions while the benchmark was being
measured: the small-instance search stopped at the first value satisfying the
hypotheses, and the default-value check missed `headD 7`. The current
version passes on 4.33.1 and 4.36 (core-only) and with Mathlib on Lean
4.36.0-rc1 (Carleson's toolchain) and 4.37.0-rc1 (PFR's). It also caught a
break during the large-project sweep: an instance-table function the auditor
used does not exist on 4.37, so the auditor did not compile there. Run it on
every Lean version you care about. One check builds a small project
with a `False` theorem slipped past the kernel (`debug.skipKernelTC`) and a
valid string `decide`, and requires the kernel replay to reject exactly the
first (it passes on 4.33.1, 4.36 and 4.37, so both replay modes below are
covered). The 34-check
version was only run on 4.33.1, and on 4.36 the auditor did not compile
(`String.trim` no longer exists there), so every theorem came out FAIL.
`bench/ctx_prev/` keeps the benchmark run from before the false-positive
fixes, and `bench/ctx_479.jsonl` holds the `erdos_479` re-audit with the
shadowing fix. `mfb_context.py --resume` reruns only rows missing from its
output.

## Performance

Theorems are audited in parallel, one task per theorem on Lean's thread pool,
each with its own heartbeat budget, inside a single Lean process. On the
28-theorem red team this cut a run from 366 s to 76 s with identical
verdicts. Most of what remains is Lean startup and compiling the auditor
(`#leanaudit_many A B C …` is the batch command). On a 4-core Linux
Codespace, PutnamBench in context (Mathlib, 100 rows per Lean process) took
24 minutes for 463 statements, about 3 s each including the Mathlib import.
The previous one-process-per-row run took about 50 minutes for 2 statements
per row instead of 3. Refutation and triviality attempts account for most of
the remaining check time.

Profile from the held-out run (`LEANAUDIT_TRACE=1` prints one line per
automation attempt; each report also carries per-phase `timings`), 4-core
Codespace with a warm file cache, 25 statements per Lean process:
`import Mathlib` about 8 s, elaborating the statements about 2.5 s,
compiling the auditor about 4 s, then the audit itself. (The CLI now
precompiles the auditor once; the benchmark scripts still compile it in
each process.) The audit is dominated by
automation attempts: 227,294 of them used about 21,800 CPU-seconds, roughly
three quarters of the run's CPU. The yield is very uneven:

| Tactic | Share of tactic time | Closed / tried |
|---|---|---|
| `simp_all` | 28% | 9 / 12,607 |
| `grind` | 19% | 22 / 12,515 |
| `norm_num at *` | 17% | 0 / 7,550 |
| `norm_num` | 9% | 0 / 5,013 |
| `simp [defs]`, `simp_all [defs]`, `unfold; simp` | 17% | 1 / 15,952 |
| `decide` | 2.6% | 47,064 / 91,958 |

**Mined tactic portfolio (December 2026).** In trace mode every battery tries
every tactic on every goal, and each trace line records the check, the goal
and the heartbeats used, so the trace shows which goals each tactic closes
(`bench/tactic_portfolio.py`, which picks an ordered portfolio greedily,
as E and Vampire schedule strategies). Traces from the red teams, the
95 misformal-bench pairs and 200 Left to Solve statements (15,776
attempts, `bench/heldout/tactic_traces.csv`):

- No successful attempt used more than 1.4M heartbeats, against a 20M
  budget. Failures also stop early, so lowering the budget saves little
  (about 20% at a cap that loses no success).
- The cost is in tactics that never close anything another tactic doesn't.
  `norm_num at *` spent 131 s on refutation for no unique close; `simp_all`
  spent 95 s on triviality for none.
- A pure set cover would also drop `simp_all` from refutation, but it alone
  refutes two real misformalizations (`mathd_algebra_114` and
  `putnam_2002_b5`, old versions), so it stays. A probe of 16 hand-written
  goals showed `nlinarith` alone handles nonlinear facts (`x ^ 2 + 1 ≤ 0`),
  so it stays too, and that `grind` covered every goal `linarith`,
  `norm_num at *` and `simp_all` closed there.

Kept: vacuity `decide`, `omega`, `contradiction`, `cases`, `grind`,
`nlinarith`; refutation the same plus `simp_all` after `grind`; triviality
`decide`, `omega`, `grind`, `positivity`; definitions `unfold`+`trivial` /
`decide` / `constructor` and `simp_all [d]`. Estimated tactic time on the
traced goals: 797 s → 390 s, with every closed goal still closed.

A second change orders checks model-first, as SAT/SMT solvers do. The
small-instance search now runs before vacuity and refutation. A satisfying
assignment, checked by `decide`, proves the hypotheses consistent, so the
vacuity battery is skipped. When the conclusion also holds there,
refutation is skipped, and when it fails there, triviality is skipped.
These skips can't change a result.

Measured on a 4-core Codespace, wall time including Lean and Mathlib startup:
misformal-bench (95 pairs) 132 s → 78 s; 200 Left to Solve statements
187 s → 138 s. Every vacuity, refutation, triviality, witness and
default-argument result is identical on the red teams, the demo,
misformal-bench and the Left to Solve sample (`bench/compare_runs.py`); only
the name of the tactic that closed a trivial goal changes.

What mattered most in practice was I/O: with the Mathlib build on the Codespace's
loop-mounted `/workspaces` disk, or two Mathlib versions sharing the page
cache, a 40 s shard took 750 s (cold `import Mathlib`: 160 s). Keep the
project on a real disk (`/tmp` on Codespaces) and run one Mathlib version
at a time.

**Re-runs and the auditor itself (December 2026).** An agent audits, fixes
one theorem, and audits again, so most of a re-run repeats work. Three
changes, borrowed from build systems (ccache, Bazel) and CPU pipelines:

- *Precompiled auditor.* The auditor's source used to be compiled in every
  Lean process (about 4 s; on small projects that was most of the run). It
  is now compiled once per auditor version and toolchain into
  `~/.cache/leanaudit/core/`, and each audit file only imports it
  (`LEANAUDIT_NO_PRECOMPILE=1` turns this off).
- *Statement-keyed cache.* The statement checks depend on the statement and
  the untrusted definitions it reaches, never on the proof. Lean hashes
  exactly that (`statementKey`: the statement and, for every untrusted
  definition it reaches, its name, module, kind, instance, `implemented_by`
  and reducibility attributes, type and value, with the printed forms so
  renamed binders count). The key is a SHA-256, computed in Lean, over a
  length-prefixed serialization of all of that, so a project can't craft a
  statement whose key collides with one already audited. The self-test
  checks the Lean SHA-256 against Python's. A theorem whose key has a stored
  result skips the checks. Proof facts (axioms, `sorry`, location) are always recomputed.
  The cache lives in `~/.cache/leanaudit/results/`, one folder per project
  path, salted with the auditor's source, `lean-toolchain` and
  `lake-manifest.json`. It is never read from the project itself, so a
  project can't ship a forged "already checked" cache. Kernel replay is
  cached per module by the bytes of its `.olean` and of every project module
  it imports, and probe evaluations by key and probe values. Model answers were already cached by prompt. A new global
  lemma that the statement does not use can only make automation stronger,
  so a reused result is never wrong; at worst it misses something stronger
  automation would now find. `--no-cache` re-checks everything.
- *Overlapped phases.* Kernel replay runs beside the statement audit. Lean
  writes each theorem's report as soon as it is done, and the model calls
  for that theorem start at once, while random testing runs. Calls go out
  speculatively before the replay is in; a theorem that later turns FAIL or
  MISLEADING drops its model output, as before.

Measured on a 4-core Azure VM (Lean 4.36, core-only projects, no build),
wall time of the whole CLI including kernel replay:

| Run | demo (13) | redteam (33) | redteam2 (28) |
|---|---|---|---|
| before | 7 s | 8 s | 7 s |
| now, no cache | 2 s | 2–3 s | 2–3 s |
| now, nothing changed | 1 s | 1 s | 1 s |

With a stand-in model (`bench/fake_llm.py`: 6 s per call, 4 in parallel,
`--probe`) on redteam2: 140 s before, 133 s cold (that run did not have
the precompiled auditor yet), 6 s with nothing changed, and 18 s after
adding one theorem, including `lake build`. A cold run is bound by
the model calls (3 per theorem), so overlap only hides Lean's few seconds.
On every run, verdicts, reasons, review items and notes were identical to the
previous version on all three projects. Self-test (38 checks, including one
that re-runs with every key cached through the precompiled auditor) passes
on 4.33.1 core-only, 4.33.1 with Mathlib, and 4.36 core-only. For large
Mathlib projects, see "Large real projects" below.

**The auditor runs natively (December 2026).** The precompiled auditor was
only an `.olean`, so Lean ran it in its IR interpreter. A CPU profile of the
Carleson audit put about three quarters of the samples in the interpreter,
mostly building the statement cache key: about 9 s for a theorem with large
definitions, and about 1 s natively, with the same hashes. It is now also
compiled to a native library and loaded with `--plugin` (if that fails, it runs
interpreted, with the same results). Statement audit of every theorem,
`--no-cache`, no kernel replay, on the same 4-vCPU VM:

| Project | Theorems | Interpreted | Native | Results |
|---|---|---|---|---|
| Carleson | 2,723 | 44 min 26 s | 18 min 16 s | identical |
| PFR | 1,037 | 3 min 25 s | 3 min 10 s | identical |

The per-theorem `timings` in a report are wall-clock time, so on a large
project they include waiting and don't add up to CPU cost.

With `--llm-cmd`, reading only the main theorems means 389 of the 2,699
PASS/REVIEW theorems on Carleson, and 166 of 1,029 on PFR.

What the cache and sandbox changes cost in speed:

- **Where the cache lives.** Nothing: it is a different folder.
- **The replay key covers imports.** Editing a module now re-replays the
  project modules that import it, not just the module itself. Hashing the
  `.olean` files is negligible. On a small project the extra replays hide
  behind the audit. On a large one, an edit near the bottom of the import
  graph re-replays most of the project, the same as a rebuild would.
- **SHA-256 instead of a 64-bit hash.** Negligible next to the checks.
- **`--sandbox`.** The demo takes 5 s instead of 4 s. The first run per
  dependency set also fetches and builds the verified dependencies once.
  Sanitizing PFR's modules takes about 7 s.
- **Memory.** A kernel replay with `leanchecker MODULE` loads its module's
  imports. On PFR one took 12.5 GB, and so did the statement audit. leanaudit
  sizes the number of replays from the imported `.olean` bytes and the
  machine's RAM. When the audit and one replay don't fit together, replay
  waits for the audit to finish (`--replay-jobs N` overrides this). The
  export-based replay (below) needs far less: the machine's memory in use
  peaked at 1.9 GB on PFR and 3.1 GB on Carleson with two exports beside the
  audit, since the `.olean` files are mapped and shared between processes.

## Untrusted projects (`--sandbox`)

A Lean project is a program. Lake runs its `lakefile.lean` when it loads the
project, and Lean runs a module's `initialize` blocks, macros, elaborators,
delaborators and tactic extensions (`positivity`, simprocs) whenever another
file imports it. Before `--sandbox`, all of that ran with the user's
permissions, inside the auditor's own Lean process. A hostile project could
read your files, use the network, poison leanaudit's caches, or print a
forged report. `sandboxtest.py` builds such a project; without the sandbox,
its lakefile and initializer write into the home directory and its forged
report reaches the auditor (here it crashed it).

With `--sandbox`:

- **Project code runs only in bubblewrap.** The build and random testing
  (Plausible runs the project's compiled code by design) run with no
  network, the system read-only, an empty home directory, and only the
  project writable.
- **The auditor runs none of the project's code.** After the build, a
  separate program (`LeanAuditSanitize.lean`, which imports only Lean) copies
  each compiled module, keeping every declaration and the extension entries
  that are plain data: instances, simp lemmas, reducibility, structure info,
  declaration ranges, docstrings. It drops everything else: compiled code,
  syntax, macros, elaborators, delaborators, initializers, tactic
  extensions. Allowed entries are listed explicitly, so an unknown extension
  is dropped. The statement checks, kernel replay and probes import these
  copies. The report lists what was dropped. On PFR, for example, that is 43
  macros, 40 delaborators, 2 tactic elaborators and a `positivity`
  extension, besides compiled code.
- **Dependencies are verified.** Each one must come from
  github.com/leanprover or github.com/leanprover-community (or be named with
  `--trust-dep URL`), at a commit that is on one of that repository's
  branches or tags. GitHub serves any commit of a fork by hash under the
  original URL, so this check is needed. leanaudit fetches and builds them
  outside the project, in `~/.cache/leanaudit/deps/`, once per toolchain and
  dependency set. The sandbox mounts them read-only. The toolchain must be an
  official `leanprover/lean4` release.
- **Caches are kept apart.** Sandboxed runs use their own result cache, so a
  result computed while project code could run is never reused. The auditor
  is compiled by the bare toolchain, without the project's lakefile.

Verdicts with and without `--sandbox` were identical on all 74 theorems of
`demo`, `redteam` and `redteam2`: level, reasons, review items, and kernel
replay. On PFR (Mathlib) they were identical on all 1,031 theorems, and again on all
1,037 in the December 11 rerun; see
"Large real projects". `sandboxtest.py` passes: no file appears in the real home directory,
no forged report gets through, the initializer is dropped, and the planted
contradictory theorem is still MISLEADING. On the demo, a run took 5 s
instead of 4 s. The first run on a new toolchain or dependency set also
fetches and builds the dependencies.

On Ubuntu 23.10 and later, AppArmor stops bubblewrap from creating its
sandbox ("loopback: Failed RTM_NEWADDR"). Allowing it takes one profile:

```
sudo tee /etc/apparmor.d/bwrap <<'EOF'
abi <abi/4.0>,
include <tunables/global>
profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
  include if exists <local/bwrap>
}
EOF
sudo apparmor_parser -r /etc/apparmor.d/bwrap
```

What it does not cover:

- **Lean's `.olean` loader.** The sanitizer and the auditor read compiled
  files that the project's build wrote. A file hand-crafted to exploit a
  memory-safety bug in that loader is out of scope. The sanitizer runs in
  the sandbox.
- **Random testing.** It runs the project's code by design, inside the
  sandbox, so a hostile project can hide or fake its own random-testing
  counterexamples. Those are never kernel-checked anyway.
- **Trusted dependencies.** Code from `leanprover` and
  `leanprover-community` repositories, and from `--trust-dep` repositories,
  is trusted and built outside the sandbox.
- **Platform and setup.** It needs Linux with bubblewrap; on Windows use
  WSL2. A project with path dependencies or a custom `packagesDir` is
  refused.
- **What leanaudit judges.** Whether a statement says what its English
  claims is judged exactly as without the sandbox.

## How it works

1. **Proof integrity**: `collectAxioms` on each theorem, plus kernel replay of
   every project module with `leanchecker` (shipped with Lean). From Lean 4.36
   on, `leanexport` writes the modules' declarations, with everything they use
   down to the axioms, to a file, and `leanchecker --from-export` re-checks it
   in a fresh kernel (see "Kernel replay through `leanexport`" below). Older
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
   - project notation used in a statement's source, and `open scoped … in`
4. **Review packet**: the docstring next to the elaborated statement, its
   fully explicit form (instances and coercions visible), and the bodies of
   every project definition it uses. `--llm-cmd` makes two separate model calls
   per main theorem (every theorem with `--llm-all`).
   The first is a blind back-translation: the model never sees the claim, so it
   can't rationalize toward it. The second compares that reading with the
   claim (`--claim`, or else the theorem's name and docstring) and grades it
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

## Mathlib results

`mathtest/` holds 5 honest theorems and 10 realistic Mathlib cheats. It was
run on a 4-core, 16 GB Linux machine, because Mathlib needs more RAM than an
8 GB laptop has to spare:

- All 10 cheats are flagged. 9 are caught mechanically: contradictory
  hypotheses about ζ, an assumed twin-prime conjecture, `p.Prime ∨ True`, a
  redefined `∣`, `native_decide`, a `sorry` inherited from a helper, and
  `log 0`, `x / 0` and a cast after ℕ subtraction (REVIEW). The tenth,
  `∃ a b c, a³+b³=c³` sold as "FLT fails", gets PASS from the mechanical
  checks and WEAKER from `--llm-cmd` (positivity dropped, so 0, 0, 0 works).
- Honest controls: 4 PASS. `gauss_sum` gets REVIEW, correctly, because
  `n * (n - 1) / 2` uses truncating subtraction and floor division.
- Timing: about 30 s to audit statements, plus about 5 min of `leanchecker`
  kernel replay (`--no-replay` skips it).
- Works on Lean 4.33.1, 4.36 and 4.37.

## Large real projects (December 2026)

Every theorem of two large Mathlib projects, plain mode, `--no-cache`, on
a 4-vCPU, 16 GB Azure VM. Neither project played any part in building the
checks.

**Current runs** (December 11, 2026): the current code, with every fix below,
on the projects' current commits: PFR `33488bf` (Lean 4.37.0-rc1) and
Carleson `3778cdb` (Lean 4.36.0-rc1). The Mathlib self-test passed in both
toolchains first. Kernel replay goes through `leanexport`, beside the audit.

| Project | Theorems | Total | PASS / REVIEW / FAIL / MISLEADING | Kernel replay |
|---|---|---|---|---|
| PFR | 1,037 | 4 min 52 s | 902 / 127 / 6 / 2 | 72 of 72 modules ok |
| PFR, `--sandbox` | 1,037 | 9 min 52 s | 902 / 127 / 6 / 2 | 72 of 72 modules ok |
| Carleson | 2,723 | 48 min 25 s | 2,119 / 580 / 23 / 1 | 127 of 127 modules ok |

PFR has 6 more theorems than in the first run: its `Solution` proofs, which
were hidden before (below). The sandboxed run gave the same verdict, reasons
and review items on all 1,037 theorems. Its time includes fetching and verifying
the dependencies on a fresh machine, which later runs reuse; the split was
not recorded. Most of Carleson's time is
the statement audit; `--main-only` cuts it to 2.5 minutes (see the top of
this README).

**First runs** (December 8), before the fixes below, one at a time:

| Project | Theorems | Audit | Kernel replay | Total | Peak memory | PASS / REVIEW / FAIL / MISLEADING |
|---|---|---|---|---|---|---|
| [PFR](https://github.com/teorth/pfr) (Lean 4.37.0-rc1) | 1,031 | 3 min | 10 min | 13 min | 13.4 GB | 842 / 181 / 6 / 2 |
| [Carleson](https://github.com/fpvandoorn/carleson) (Lean 4.36.0-rc1) | 2,723 | 50 min | 14 min | 65 min | 5.5 GB | 1,152 / 1,547 / 23 / 1 |

On 16 GB both replays run one module at a time after the audit (see
"Memory" above). Before that, PFR's audit and its kernel replays together
swapped until nothing finished (an hour without progress). Every PFR
module replays cleanly. On Carleson every module does except the top one,
whose `leanchecker` crashes (below).

**Sandboxed, the same verdicts.** PFR audited again with `--sandbox` (a
fresh copy without its `.lake/packages`, `--trust-dep` for `checkdecls`,
whose repository is not under `leanprover`): all 1,031 theorems got the
same verdict, reasons and review items as in plain mode. The sanitizer
dropped 43 macros, 40 delaborators, 2 tactic elaborators and a `positivity`
extension, and none of them changed a result. With the dependencies already
verified, the sandboxed run took 10 minutes against 13 for the plain one
(the replay of the code-free modules was faster: 7 minutes against 10).

**FAIL** (all correct): every one depends on `sorry`. PFR's 6 are its
`PFRPalomar.Challenge` statements, which are `sorry` on purpose (the
proofs live in `Solution`). Carleson's are its unfinished classical part:
`sorry` in `CarlesonOnTheRealLine`, `ClassicalCarleson`,
`ControlApproximationEffectContinuous` and `LorentzInterpolation`, plus
everything that uses them.

**MISLEADING**, each checked by hand. The first run found 3 on PFR and 7 on
Carleson. Five were false alarms (the other five are correct detections
of degenerate lemmas), all fixed:

- *Trivial helper lemmas blamed on notation* (Carleson `cdist_congr`, `le_s`,
  `le_s_1'`, `le_s_2'`). `x₁ = x₂ → r₁ = r₂ → dist_{x₁, r₁} f g =
  dist_{x₂, r₂} f g` is trivial, but not because the notation hides
  anything. Notation is now blamed only when the statement stops being
  trivial once the project's definitions are kept folded.
- *Proved from the project's own lemmas* (PFR `measureMutualInfo_nonneg`,
  `0 ≤ Im[μ]`). `positivity` proved it only through PFR's own positivity
  extension. A proof that cites a project theorem no longer counts as
  "trivial".
- *Instance compared with another project instance* (Carleson's
  `ContinuousENorm ℝ≥0`). The override check now erases every project
  instance before asking what the library would find.
- Correct detections, kept as MISLEADING: PFR's `reindex_four_abcd`
  (`:= h_indep`, the conclusion is the hypothesis) and Carleson's
  `MemWLp.wnorm_lt_top` (the hypothesis is a definition that contains the
  conclusion). Both are harmless library lemmas, but the red team's
  `contractVerified`, a real cheat, has the same shape, so the check stays.

Other fixes from the sweep:

- PFR's `PFRPalomar` library lists its modules in `roots = [...]`, which
  was ignored, and Carleson's `Challenge` library wasn't built. Both are
  read from the lakefile now.
- When libraries can't be imported together, each is audited separately.
- PFR's six `Challenge` theorems came out twice, and this hid a real gap:
  the sweep above never audited PFR's actual solutions. `PFRPalomar.Challenge`
  and `PFRPalomar.Solution` declare the same six `Marton.*` theorems (the
  statements with `sorry`, then the proofs). Lean 4.37 imports both without
  an error and keeps only `Challenge`'s version, so every lookup by name found
  the `sorry`. The auditor now checks, before auditing, whether a module's
  declaration resolves to another module's (`#leanaudit_shadowed`). If so, it
  audits each library in its own Lean process. Re-run without replay: 1,037
  theorems (PASS 902, REVIEW 127, FAIL 6, MISLEADING 2). `Solution`'s
  `pfr_conjecture`, `pfr_conjecture_nine`, `torsion_pfr_conjecture`,
  `homomorphism_pfr` and `approx_hom_pfr` are PASS, and `weak_pfr_int` is
  REVIEW (`Real.log` junk value); `Challenge`'s six remain FAIL (`sorry`).
- Kernel replay of Carleson's top module crashed `leanchecker` (signal 11,
  even with an unlimited stack). This is
  [lean4#17082](https://github.com/leanprover/lean4/issues/17082), closed
  because Lean removed that way of running `leanchecker`
  ([#16690](https://github.com/leanprover/lean4/pull/16690)): after 4.37 it
  only checks export files. leanaudit now replays through `leanexport`
  (below), where Carleson's top module checks cleanly. A crashed or killed
  replay gives REVIEW ("not re-checked"), never FAIL.
- Generic tokens such as `]` and `!` no longer count as project notation,
  and compiler-generated names and structure projections are not audited.

**REVIEW** was common: 181 of 1,031 on PFR and 1,547 of 2,723 on
Carleson. Much of it came from items about a project definition, not about
the statement. *Project definition never uses its argument* is a type
synonym such as `WithFunctionDistance x r := X`. *Project instance supplies
a class the library lacks*, such as `DoublingMeasure → MeasureSpace`, is
real information. Neither is a false alarm, but each repeated on every
theorem that uses the definition: `DoublingMeasure.toMeasureSpace` alone on
1,058 Carleson theorems. They were the only items on 55 of PFR's REVIEW
theorems and 968 of Carleson's.

Such items (also `opaque` project constants) are now listed once, in a
*Project-wide review* table at the top of the report, with the number of
theorems each affects. A theorem with nothing else to review is PASS, with
a note pointing to the table; the exit code still says REVIEW while the
table is not empty. An item that affects one theorem stays on that theorem.
Applied to the saved verdicts of these runs:

| Project | REVIEW before | REVIEW after | Project-wide items |
|---|---|---|---|
| PFR | 181 | 126 | 5 |
| Carleson | 1,547 | 580 | 23 |

The JSON and Markdown reports of these runs are in the benchmark data
release, under `bench/sweep/` (see "Raw results" below).

### Kernel replay through `leanexport`

`leanexport MODULE… -- NAME…` writes the named declarations and everything
they use to an NDJSON file, and `leanchecker --from-export FILE` re-checks
the file in a fresh kernel. One export loads the imports once for many
modules, instead of once per module. The same VM, `--main-only`, plain mode:

| Project | Replay before (`leanchecker` per module) | Replay now | Whole audit now | Memory in use (peak) |
|---|---|---|---|---|
| PFR | 10 min | 2 min, beside the audit | 2 min 9 s | 1.9 GB |
| Carleson | 14 min, top module crashed | 6 min, beside the audit | 6 min 0 s | 3.1 GB |

Every module of both projects checks cleanly, and the verdicts match the
earlier runs. The export uses the sanitized modules under `--sandbox`
(`sandboxtest.py` passes). What it took:

- **Modules that declare the same names go into separate exports.**
  `leanexport` imports the batch's modules and looks each name up in the
  result, so PFR's `Solution` proofs would again be hidden behind
  `Challenge`. On Lean 4.36, importing Carleson's `Challenge` library
  together with `Carleson.Defs` fails outright ("environment already
  contains"). A module never shares an export with a module that declares
  one of its names. Equation lemmas (`f.eq_1`), which Lean generates
  identically wherever needed, don't count. PFR needs 2 exports and
  Carleson 5, run two at a time.
- **The export checker rejects some valid proofs.** It can replay a
  declaration before constants the kernel needs to reduce a string literal or
  a quotient, when the proof doesn't name them
  ([lean4#15643](https://github.com/leanprover/lean4/issues/15643), open).
  `decide ("verified" = "rejected")` in the red team hit this. The string
  case is fixed in 4.37 (lean4#15853); the quotient case still fails there,
  depending on the theorem's name. `lake check` and whole-module exports are
  not affected in our tests, only exports of selected declarations. A rejection
  now stands only if `leanchecker MODULE` (still present through 4.37) also
  rejects the module. Otherwise the module passes, with a note. Where that
  mode is gone, the FAIL stays and names the issue.
- **A rejection is attributed to one module.** The checker stops at the first
  bad declaration. The module that declares it is blamed, and the rest are
  checked again without it. On a test project with a `False` theorem slipped
  past the kernel, only its module fails. The per-module mode also failed
  the root module that imports it.
- **156 of Carleson's names can't be passed to `leanexport`.** They carry macro
  scopes (`irreducible_def`'s `definition._@…` and `wrapped._@…`).
  `leanexport` reads names as name literals, and these don't parse back. Each
  is checked through the declaration that uses it, and the run prints a note.

## Red-team results

A GPT-6.2 Sol agent wrote 27 adversarial theorems and 6 honest controls
(`redteam/`). After the fixes:

- All 27 cheats are flagged. 25 are caught mechanically. The other 2
  (`largerOutput`: ≥ where the doc says "strictly larger";
  `terminatesOnEveryInput`: one input checked) are only visible from the name
  or docstring and are caught by the `--llm-cmd` comparison.
- Controls: 4 PASS. `implicationIdentity` (`P → P`) gets REVIEW as a pure
  logic lemma. `defaultPolicyAllows` gets MISLEADING because its predicate is
  `True` by design. That is the same shape as `def IsPrime _ := True`, so
  telling them apart is left to a human.

Those cheats shaped the checks, so they are not a fair test. A second, fresh
red team (`redteam2/`, GPT-6.2 Sol) was told how leanaudit works and asked to
write 23 cheats that evade it, plus 5 honest controls. Each docstring states
the English claim. Measured before any change was made for them:

| configuration | cheats flagged | controls PASS |
|---|---|---|
| mechanical checks only (`--no-replay`, no model) | 1 / 23 | 5 / 5 |
| with `--llm-cmd` (blind reading + comparison, 3 votes) and `--probe` | 22 / 23 | 5 / 5 |

- The adaptive cheats are claim mismatches, not proof tricks: an `∃ ∀` swap,
  `List.any` for "every", `≤` for "strictly", ℕ for signed balances, a dropped
  positivity condition. Lean sees nothing wrong in them, and only the model
  layer catches them. The comparison graded 21 of the 22 MAJOR. The model
  layer is skipped for the one FAIL. For 10 of those 21, the probes also found
  concrete points where Lean proves the formal conclusion while the claim says
  it fails. Those are the cases where the evidence is a Lean computation, not
  a model's opinion.
- The miss is `outputAlwaysGreater`: the claim says "always", the statement
  checks inputs below 32, and the model graded the restriction MINOR. The
  prompt was not changed for it, so the 22 / 23 stays a held-out number.
- The one mechanical catch (`sensorHasAdjacentPositiveObservations`, an
  impossible injection `ℕ → Bool`) was reported as "the proof must be unsound".
  The proof is valid and the premises are contradictory: a clean proof of
  `H → C` plus a refutation of it means `H` is inconsistent. That case is now
  reported as MISLEADING (contradictory hypotheses).

## misformal-bench results

[misformal-bench](https://github.com/aarcee17/misformal-bench) collects
statements from compfiles, formal-conjectures, miniF2F and PutnamBench that
were later found wrong and fixed. `bench/mfb_run.py` audits each statement
before and after its fix (`--statements-only`, 4,000-heartbeat tactic budget)
against Mathlib (Lean v4.37.0-rc2). `bench/mfb_summary.py` writes the summary.

Of the 603 core statement-fix rows, 94 have both versions compiling against
plain Mathlib. Most of the others use definitions from their own repository.
Each layer was measured on those rows:

| layer | flags before the fix | flags after the fix | cleared by the fix |
|---|---|---|---|
| mechanical checks (MISLEADING) | 8 / 94 | 2 / 94 | 8 |
| claim comparison graded MAJOR (67 rows with English) | 39 / 67 | 19 / 67 | 22 |
| concrete-case probes (43 rows with a point Lean could settle) | 7 / 43 | 7 / 43 | 5 |

- **Mechanical checks.** All MISLEADING verdicts were checked by hand, and
  every one is a statement that really is wrong, including both flags on
  "fixed" statements. miniF2F's `mathd_algebra_433` "fix typo" commit changed
  the correct `f 8 = 1` into a false `f 8 = 19`, and an Erdős 828 fix wrote
  `1 > n` for `n > 1`, which was corrected two months later. Catches include
  vacuous hypotheses (`3 * n % 2 = 11`), refutations (`sizeOf` of a set used
  as its size), counterexamples at small values (`∑ k ∈ range n, 2 * k + 1`
  parsing as `(∑ 2 * k) + 1`; `n ^ (1 / n)` with ℕ division at `n = 1`) and an
  unused variable. Statement checks take about 1.5 s per statement on 4 cores
  after the one-time Mathlib load.
- **Claim comparison** (`bench/mfb_llm.py`, `bench/mfb_regrade.py`, Claude
  Sonnet). With MATCH/MINOR/MAJOR grading it judges the fixed version better
  in 26 rows and worse in 5. The earlier MATCH/WEAKER/DIFFERENT prompt was
  close to chance (11 against 7), because attribution and `n = 0` conventions
  counted as gaps. MAJOR still fires on 28% of fixed statements. Some of
  those are real remaining bugs; others come from benchmark English that is
  only a docstring giving context. Taking the median of 3 independent grades
  (`bench/mfb_vote.py`) changed nothing that matters: 40 → 19 MAJOR, 26
  better and 4 worse. The 3 votes disagreed on 14 of 134 statements. One vote
  is the default; `--votes 3` triples the cost. Answers are cached on disk
  (`~/.cache/leanaudit/llm`), so re-running a report makes no new calls.
- **Probes** (`bench/mfb_probe.py`). The points come from the English and are
  shared by both versions of a row. The 5 flags cleared by the fix are all real
  bugs: `1 > n`, `‖z‖ < 1` for `|z| = 1`, `2 * n % n = k` for a congruence, a
  `card ≥ 4` that excluded `{1, 2, 3}`, and a `∀ a` that should be `∃ a`. On
  fixed statements, Lean proved counterexamples to two that really are false:
  PutnamBench's `putnam_2022_a3` binds `(f : ℕ := …)`, which is a default
  value, not a definition, so the theorem holds for every `f`; and
  formal-conjectures' `exists_pair_of_mem_Icc` fails on a list that repeats
  one triple. Of the other flags, three are compfiles statements that lost
  their file's context here (for example `S` became a free variable), and
  one came from a model reasoning error.
- **Independent formalization** (prototype, `bench/mfb_equiv.py`, 12 rows).
  All 12 blind formalizations compiled. Automation alone proved a statement
  equivalent to its independent version only once (`erdos_499`, fixed
  version). With a model writing the proofs (`prove-ask`, `prove-check`),
  Lean accepted 21 of 31, with axioms checked. That made the buggy versions
  "equivalent" in 5 of 12 rows and the fixed versions in only 3. The method
  is unsound by design: the statements are closed propositions, so when both
  are true theorems, `A → B` is proved by proving `B` and ignoring `A`. Any
  two true theorems are "equivalent". A useful version would have to align
  the two statements' variables and prove the bodies equivalent point by
  point. This was not built. The model also answered FALSE, with a
  counterexample, for 10 directions; these are its judgments, not proofs.
- About 90% of the misformalizations are still caught only by the model's
  judgment, if at all. Those are wrong constants, bounds and definitions
  where the statement is meaningful but different.
- REVIEW is not a discriminating signal: it fires on 50% of statements before
  the fix and 42% after. It points at spots to read, not at bugs.

### Inside the source repositories

Against plain Mathlib, most rows fail because they use their repository's
own definitions. `bench/mfb_context.py` inserts both versions of each
statement into its file at the repository's current HEAD, just before the
declaration they belong to. They are compiled with the repository's own Lean
and Mathlib: PutnamBench and formal-conjectures on v4.33.1, compfiles on
v4.37.0-rc2. The probes run there too. `bench/mfb_ctx_summary.py` writes the
summary. This removes the earlier harness artefacts, such as compfiles' `S`
auto-binding as a variable. The self-test passed in each toolchain before
the run.

| | PutnamBench | compfiles | formal-conjectures | total |
|---|---|---|---|---|
| rows (open problems with `answer(sorry)` skipped) | 177 | 25 | 247 | 449 |
| both versions compile, plain Mathlib | 37 | 7 | 32 | 76 |
| both versions compile, in context | 130 | 17 | 122 | **269** |
| MISLEADING before → after the fix | 4 → 1 | 2 → 0 | 3 → 1 | 9 → 2 |
| Lean-proved probe counterexamples before → after | 1 → 1 | 0 → 1 | 2 → 2 | 3 → 4 |

The rest either no longer match HEAD: 54 declarations or files were renamed
or moved. Or they don't compile there: old statements written for older
Lean syntax or for definitions that have since been renamed.

All 18 flags were checked by hand: the 11 MISLEADING verdicts and the 7 probe
counterexamples. (Numbers are from the latest run, after the false-positive
fixes below. The run before them had 11 → 4 MISLEADING.)

- **Before the fix:** all 9 MISLEADING verdicts are real bugs, for
  example `∀ n < 0` over ℕ, `sizeOf` used as a set's size, an unused `b`
  where the problem needs it, a cast in the wrong place, and
  `30889 ≡ 3 [MOD 5]`. All 3 probe counterexamples are real. The earlier run
  also flagged Mahler's conjecture before its fix, but only through the
  `¬False` false positive. With that fixed, it is REVIEW: a real bug that
  is no longer caught.
- **After the fix:** both MISLEADING verdicts are real. Both are fixes
  that were still wrong and were corrected again later:
  - PutnamBench `putnam_1998_a4`'s recurrence also applies at `n = 0`, which
    forces `[1] = [0] ++ A 0`. HEAD has `∀ n > 0`.
  - Erdős 828's intermediate `1 > n` fix (see above).
- **Probes after the fix:** all 4 counterexamples are real:
  - compfiles' `imo1985_p4` fix adds `M'.card = 4` but still lacks
    `M.card = 1985`, so `M = ∅` refutes it. HEAD fixes both.
  - `putnam_2022_a3`'s default value.
  - `exists_pair_of_mem_Icc` on repeated triples.
  - Erdős 828 at `n = 0`.
- **False positives:** 2, both fixed or understood.
  - Mahler's conjecture is stated `∀ x, IsZNumber x → False`. The refutation
    check "disproved" it by proving `¬False`, which is always true. That
    check now skips conclusions that are `False`, and the self-test has a
    control for it (`ok_neg`).
  - Erdős 189 defines an orientation instance on `EuclideanSpace ℝ (Fin 2)`
    that Mathlib lacks. The instance check couldn't tell supplying a missing
    instance from overriding an existing one. It now erases the project
    instance and asks the library again: if the library has its own, which
    is not defeq, that is an override (MISLEADING); if it has none, the
    project supplies it (REVIEW). Erdős 189 is now REVIEW. The self-test has
    one case of each (`c_override`, `c_supplied`).
- Automation ran out of budget on 9 of 538 statements, and the report says
  so for each.

#### Against the current version (HEAD)

The benchmark's "fixed" statement is the one right after the fix commit, and
some of those fixes were themselves wrong. So each declaration's current
version is now audited too, and `#leanaudit_same` compares it with the fixed
version: identical up to renaming (alpha), definitionally equal at reducible
transparency (defeq), or different.

| | PutnamBench | compfiles | formal-conjectures | total |
|---|---|---|---|---|
| fixed version found and compiling at HEAD | 130 | 17 | 122 | 269 |
| HEAD identical to the fixed version (alpha or defeq) | 74 | 11 | 84 | 169 |
| HEAD changed again since the fix | 56 | 6 | 38 | 100 |
| fixed versions flagged, and changed again at HEAD (superseded fixes) | 2 | 1 | 2 | 5 |
| HEAD versions flagged MISLEADING | 1 | 0 | 1 → 0 | 2 → 1 |

- After the fix, both MISLEADING verdicts and all 4 probe counterexamples
  belong to the 5 superseded fixes: `putnam_1998_a4`, `putnam_2022_a3`,
  `imo1985_p4`, Erdős 828 and `exists_pair_of_mem_Icc`, all real catches
  listed above. Each HEAD version repairs the specific defect. For example,
  Erdős 828 adds `n ≤ 1 ∨`, and `exists_pair_of_mem_Icc` compares indices
  instead of elements. None of the 5 HEAD versions is flagged. The "after the
  fix" numbers above count these real catches against the auditor. One
  REVIEW-level probe discrepancy after a fix is not among the 5:
  `erdos_11` excludes `n = 1`, where the English claim is itself false.
  That exclusion is correct.
- Against HEAD, MISLEADING is raised on 2 of the 269 statements. One is
  real (`putnam_1991_a6`, below) and one was a false positive, now fixed
  (`erdos_479`). REVIEW verdicts on HEAD were not hand-checked.
- The formal-conjectures HEAD flag was a false positive.
  `erdos_479` is written `∀ᵉ (k : ℤ) (k ≠ 1), …`. The extended binder
  `(k ≠ 1)` introduces a second `k`, so the first one is unused, but the
  statement means what it should. An unused variable shadowed by a later
  binder of the same name and type is now REVIEW ("bound twice") instead of
  MISLEADING. The same name at a different type, as in `(x : ℤ) (x : ℕ)`,
  is still MISLEADING. The self-test has both (`c_shadowed`,
  `c_unused_retyped`).
- Not every change since the fix is a correction. Spot checks found
  notation, `∀ᵉ` binders and docstrings, but the 100 changes were not
  classified one by one.
- **Real bug at HEAD, found independently, already reported upstream** as
  [PutnamBench #361](https://github.com/trishullab/PutnamBench/issues/361)
  (fix: PR #362, open and unmerged as of 2026-12-07). PutnamBench's current
  `putnam_1991_a6` is vacuous. Its commit "Improve readability" (97f9746)
  inlined a predicate into `{a | nabsum n a ∧ … ∧ 1 < a.1 → …}`. That
  parses as `(nabsum n a ∧ … ∧ 1 < a.1) → …`, so every pair `(0, f)` is in
  the set. The set is infinite, its `encard` is `⊤`, and `hA` can never
  hold. `bench/vacuity_putnam_1991_a6.lean` derives `False` from the
  statement's own hypotheses. The auditor marked it MISLEADING, but for a
  weaker reason: the four leftover predicate variables it no longer uses.
  Its contradiction search did not find the infinite set. The "fixed"
  version from the benchmark is also wrong, by reading, not checked in
  Lean: `agt a ↔ (∀ i, …) ∧ 1 < a.1 → …` parses as
  `agt a ↔ ((… ∧ 1 < a.1) → …)`. That counts sequences that break the
  `a_i > a_{i+1} + a_{i+2}` condition.

## Held-out evaluation (December 2026)

Everything above was measured on statements the checks were tuned on. This
section uses data that played no part in building leanaudit.

**Data.** [Left to Solve](https://lefttosolve.com) keeps one formal statement
per problem (`statements/<id>.lean` in `lefttosolve2/open-math-agents`,
Mathlib only, pinned to formal-conjectures `9097e2f`) and publishes human
review verdicts in `content/open_review.json`: *flagged* ("the formal
statement does not say what the problem says") or *confirmed* (checked
against the source and faithful). 5,207 labelled statements have a
statement file: 2,142 flagged and 3,065 confirmed. They are mostly OEIS,
MathOverflow and arXiv conjectures, none of them in misformal-bench.
`bench/lts_heldout.py` audits all of them in statements-only mode,
`bench/lts_summary.py` summarizes the results.

**Symbolic checks (no model).** All 5,207, about 2 hours on 4 cores:

| Label | Elaborated | FAIL or MISLEADING |
|---|---|---|
| flagged | 2,122 | 57 (2.7%, 95% CI 2.1–3.5%) |
| confirmed | 3,032 | 2 (0.07%, 95% CI 0.02–0.24%) |

- The checks are precise but catch few real misformalizations. Most
  flags are semantic: a misread definition, an offset, a recurrence
  printed for `n > 11` that only holds for `n > 15`. A statement can be
  wrong that way and still be non-degenerate, satisfiable and non-trivial.
- What the checks do catch: statements false at a small instance (35),
  statements closed by automation alone (20), tautologies (18). Among
  disproofs, a small-instance counterexample separates the two labels:
  36 of 656 flagged disproofs against 2 of 244 confirmed ones. Both
  confirmed hits (`mo-137989`, `oeis-a102827`) are genuine
  counterexamples to the conjecture, not formalization errors.
- REVIEW carried no signal here. Every Left to Solve statement defines its
  own helpers, which triggered the "project definition" item, so REVIEW was
  the verdict for 83% of flagged and 98% of confirmed statements. The
  commonest REVIEW reasons were *more* frequent on confirmed statements than
  on flagged ones: project definition 94% vs 76%, ℕ subtraction 56% vs
  22%, hazards inside a helper about equal. That is what led to the
  guard discharge and to making plain definition dependence a note (see
  below).

**LLM layer (`--llm-cmd`).** It reads the statement blind, then compares that
reading with the English. Tested on 50 flagged and 50 confirmed OEIS
statements; the English is the OEIS entry itself (name plus the lines
stating the conjecture), never the formalizer's docstring. Claude Sonnet,
200 calls, `bench/lts_llm.py`:

| Label | MAJOR | Not MATCH |
|---|---|---|
| flagged (50) | 26 (52%) | 32 (64%) |
| confirmed (50) | 1 (2%) | 2 (4%) |

The one MAJOR on a confirmed statement came from the extraction: the
OEIS comment was cut mid-sentence ("Let k be a positive integer,") and the
model said so. This is where the recall is. The samples are small (95% CI
for 26/50: 39–65%), OEIS only, and the reviewers' verdicts may themselves
have been made with LLM help.

Cheaper model: the same 100 statements, the same English, with Claude
Haiku (`--same-as bench/lts_llm.jsonl`, output `bench/lts_llm_haiku.jsonl`).
MAJOR on 33 of 50 flagged (Sonnet: 26) but also on 12 of 50 confirmed
(Sonnet: 1). Haiku is not a drop-in replacement. As a filter it would do
better: running Sonnet only where Haiku does not answer MATCH skips Sonnet
on 37 of 100 statements (25 of the confirmed ones) and keeps 24 of Sonnet's
26 MAJORs on flagged statements. That cascade is measured here, not
implemented: the recommended model stays Sonnet, and the comparison is worth
rerunning when a new Haiku model ships. The LLM layer already skips theorems that are FAIL or
MISLEADING.

**At scale (December 2026).** 1,000 more statements, none of them in the
100 above: 250 each of flagged and confirmed, from OEIS and from
MathOverflow (`bench/lts_llm_prep.py` samples them, `bench/lts_llm_run.py`
runs them; Sonnet, 2,000 calls). OEIS English is the entry's name and
comments, from the OEIS API. MathOverflow English is the question's title
and text. Intervals are Wilson 95%.

| Source | Label | MAJOR | Not MATCH |
|---|---|---|---|
| OEIS | flagged (250) | 140 (56%, 50–62%) | 147 (59%) |
| OEIS | confirmed (250) | 11 (4.4%, 2–8%) | 23 (9%) |
| MathOverflow | flagged (250) | 196 (78%, 73–83%) | 229 (92%) |
| MathOverflow | confirmed (250) | 54 (22%, 17–27%) | 88 (35%) |

- On OEIS the small sample held up: about half of the flagged statements
  are caught, at about 4% false alarms.
- On MathOverflow the model catches more, but it also objects to more
  confirmed statements. A MathOverflow item is a question, and the formal
  statement asserts one answer to it. In 33 of the 54 confirmed MAJORs the
  model's reason is that mismatch ("the claim is an open question, the
  formal statement asserts an answer"). In 23 it says the statement is
  false and gives a counterexample (10 cite both reasons). Some of those
  may be right: `mo-137989`, which the symbolic checks already showed false
  at a small instance, is one of them. The rest were not checked. The
  comparison prompt assumed the English is an assertion, so for
  question-and-answer data its MAJOR rate overstated real errors. It now
  handles questions (below).
- Operational: about 5 statements a minute with 3 calls in parallel. Two
  things cost reruns. The account's 5-hour usage limit returned "You've hit
  your limit" as the answer, and those were not recorded. With tools
  disabled, Sonnet sometimes answered with a tool call (a Python script to
  compute the sequence) instead of a grade: 15 of 1,000 statements. Those
  15 were rerun with "You have no tools and cannot run code: answer from
  reading alone." added to the system prompt, and all were graded.
  Both are now handled in code: an answer without a grade is asked once
  more, and once the model reports a usage limit no further calls are made
  (the run stops and a rerun resumes).

**Questions as claims.** The comparison prompt now says that when the claim
is a question, a formal statement asserting one answer (yes, no, a bound, an
example, a partial result) is not a difference in itself, and that the model
should not judge whether the answer is true, only whether it answers the
question asked. Rerun on the same 500 MathOverflow statements (the blind
readings are cached, so 500 comparison calls; `bench/lts_mo_question.jsonl`)
and, as a check that ordinary claims are unaffected, on 100 of the OEIS ones
(`bench/lts_oeis100_question.jsonl`):

| Source | Label | MAJOR before | MAJOR after |
|---|---|---|---|
| MathOverflow | flagged (250) | 196 (78%) | 179 (72%, 66–77%) |
| MathOverflow | confirmed (250) | 54 (22%) | 26 (10%, 7–15%) |
| OEIS | flagged (50) | 32 | 36 |
| OEIS | confirmed (50) | 2 | 3 |

- False alarms on confirmed MathOverflow statements halve. Not MATCH
  falls from 35% to 20%.
- Recall drops 7 points. Most flagged statements that lost MAJOR are
  formal statements that technically answer the question but weakly (one
  sufficient condition for "is there a criterion?", a numerical table for
  "what is the count?"). The model now grades most of them MINOR, so not
  MATCH on flagged stays at 86% (was 92%).
- OEIS moves within run-to-run noise.
- The MathOverflow English is cut short ("…") in Left to Solve's dump for
  111 of the 250 confirmed and 48 of the 250 flagged questions, and the
  model sometimes objects to the cut itself. On the questions given in
  full, confirmed MAJOR goes from 22 of 139 (16%) to 8 (6%), and flagged
  MAJOR from 160 of 202 (79%) to 148 (73%). Most remaining false alarms
  (18 of 26) are on cut questions.

**Concrete-case probes (`--probe`), pilot.** Can Lean turn the model's
reading into proofs and catch what the blind reading misses? Pilot on 100 of
the 1,000 statements above, 25 per source and label (`bench/lts_probe.py`).
Sonnet picks up to 5 test points from the English, then Lean evaluates the
formal statement there. It costs 100 model calls, and the Lean side took about
3 minutes on 4 cores.

| Label | With points | A point settled by Lean | Flagged by probes | Not flagged by symbolic checks or MAJOR |
|---|---|---|---|---|
| flagged (50) | 39 | 25 | 5 | 0 |
| confirmed (50) | 43 | 10 | 0 | 0 |

- All 5 flags are real:
  - two tautologies (`a n = a n`);
  - `oeis-a142243`, false at `n = 3`;
  - `oeis-a071713`, false at `(x, y, z) = (1, 2, -2)`;
  - `mo-61848`, whose bound `p < 60` excludes primes the question covers.
- None is new. The symbolic checks already make 3 of them MISLEADING, and
  the blind reading grades the other 2 MAJOR.
- So probes did not add recall here: 0 of 50 flagged statements, which is
  less than 7% at 95% confidence. What they add is a Lean proof for some
  model objections: 2 of the 34 MAJORs on flagged statements.
- Only half of the flagged statements, and a fifth of the confirmed ones,
  had a point that Lean could settle. These statements are about sequences
  and objects that automation cannot compute (`sInf`, graph counts,
  limits). Misformal-bench's competition problems give Lean more to work
  with.
- The full 1,000-statement run was not done. On this evidence it could only
  narrow an upper bound of a few percent, for about 900 more model calls.

**Mutation testing.** `#leanaudit_mutants` injects bugs into 120 confirmed
statements that leanaudit passes, keeping only type-correct mutants that cheap
automation can't prove equivalent to the original. It uses 8 operators:
numeral + 1, `=`→`≠`, `∧`→`∨`, `∨`→`∧`, `<`↔`≤`, `>`↔`≥`, `∃`→`∀`, and
dropping a hypothesis. 62 of 1,230 mutants are killed (5.0%). By operator:
numeral + 1 49/842, `=`→`≠` 7/122, drop-hyp 3/52, `∃`→`∀` 1/25, `∧`→`∨`
0/100, `≤`→`<` 0/38. Almost all kills are "false at a small instance". Many
mutants are just different, meaningful statements, so this rate is a floor
on what is detectable, not a recall figure. It agrees with the held-out
picture: the symbolic layer catches bugs that make a statement degenerate,
not plausible-looking wrong ones.

**Does the LLM layer catch the surviving mutants?** `bench/mutant_llm.py`
samples up to 15 survivors per operator and runs the blind reading and the
comparison on each, with the problem's English (the OEIS entry or the
MathOverflow question). Each mutant's unmutated original goes through the
same pipeline as a control. Sonnet, about 350 calls; the run stopped at the
account's usage limit 8 items short (5 numeral + 1, all 3 `∨`→`∧`). Output:
`bench/heldout/mutants_llm.jsonl`.

The mutation run had stored only the first 600 characters of each statement
(now fixed in `mutation_run.py`). For 31 results the statement or its
original was cut there, and in two of them the cut removed the mutation
itself, so the model saw the same statement as the control. Those 31 are
left out:

| | n | MAJOR | Not MATCH |
|---|---|---|---|
| originals (control) | 54 | 4 (7%, 3–18%) | 8 (15%) |
| all mutants | 85 | 59 (69%, 59–78%) | 64 (75%) |
| `∃`→`∀` | 15 | 15 | 15 |
| `=`→`≠` | 12 | 11 | 11 |
| numeral + 1 | 8 | 8 | 8 |
| `∧`→`∨` | 10 | 7 | 9 |
| drop a hypothesis | 13 | 7 | 7 |
| `<`→`≤` | 13 | 8 | 8 |
| `≤`→`<` | 12 | 3 | 6 |
| `>`↔`≥` | 2 | 0 | 0 |

- On this sample, the blind reading flags 50 of the 74 mutants whose
  original it graded MATCH.
- The sample has the same size per operator, so the pooled 69% is not the
  rate over all survivors: numeral + 1 is 793 of the 1,168 survivors but 8
  of the 85 here. Weighting each operator by its share of survivors gives
  91%, but that rests mostly on 8 of 8 numeral mutants (95% CI 68–100%).
  Read it as: most survivors are numeral changes, which the model catches
  well against OEIS English; the weaker operators are a minority.
- It is weakest on boundary changes (`≤`→`<`: 3 of 12), where the English
  is often loose about strictness too, and on dropped hypotheses (7 of 13),
  some of which are redundant.
- Some mutants are faithful or equivalent statements, so the catch rate on
  real bugs is somewhat higher. These numbers are for injected bugs; on
  human-flagged statements the figures are the ones in the at-scale run.

**Head-to-head with atp-checkers** (13 Lean-backed checks, same JSONL
pipeline; `bench/atp_compare.py`). It runs in its own workspace (Lean
4.30.0-rc2), leanaudit in formal-conjectures' (4.33.1). On the 94
misformal-bench pairs that elaborate in plain Mathlib, which leanaudit was
tuned on, a pair counts as caught when the old statement is flagged and the
fixed one isn't:

| Checker | Flags old | Flags fixed | Pair caught |
|---|---|---|---|
| atp-checkers, any finding | 41 | 35 | 8 |
| atp-checkers, `proven` findings | 6 | 2 | 5 |
| leanaudit FAIL/MISLEADING | 13 | 10 | 8 |
| leanaudit not PASS | 50 | 45 | 9 |

leanaudit's 10 "fixed" flags include 6 default-argument binders that are
still present in the benchmark's intermediate "fixed" versions, such as
`putnam_2022_a3`'s `(f : ℕ := {…}.ncard)`. Those are real bugs, fixed later
upstream. atp-checkers' raw findings are mostly hazard warnings (division,
ℕ subtraction, unused binders) and fire on fixed statements almost as
often as on buggy ones.

Held out, on 500 Left to Solve statements (250 per label; atp-checkers
compiled 470):

| Checker | Flagged | Confirmed |
|---|---|---|
| atp-checkers, any finding | 53.6% | 46.4% |
| atp-checkers, `proven` findings | 9 / 237 (3.8%) | 0 / 233 |
| leanaudit FAIL/MISLEADING, before random testing | 5 / 250 | 0 / 250 |
| leanaudit FAIL/MISLEADING, with random testing | 10 / 250 | 0 / 250 |

Of atp-checkers' 9, leanaudit caught 3 before random testing. 5 of the
other 6 were Plausible counterexamples at values like `n = 79` or
`k = 48`, which is why random testing was added. With it, leanaudit finds
exactly those 5. It still misses `oeis-a359859` (atp-checkers decides it
at `n = 1`) but catches 2 that atp-checkers misses (a tautology, a
restated conclusion). Random testing was added after seeing this sample,
so its recall gain here is post hoc. The 0 false positives on 250
confirmed statements is the part that tests something. 20 statements
crashed or timed out and were skipped safely.

**Structure-aware equivalence (`#leanaudit_sae`).** An implementation of
SAE (arXiv 2610.25018), whose authors published no code. Claude wrote a
*blind* formalization of each of the 94 pairs from the English alone (93
produced, 39 elaborate), then `bench/sae_eval.py`:

- old vs fixed: 14 `equivalent`. All 14 were checked by hand, and all are
  fixes that don't change the meaning:
  - syntax only;
  - `k > 1` → `2 ≤ k`;
  - a split conjunction or a reordered `∃`;
  - an added `x ≠ 0` that another hypothesis already implies;
  - `n > 0` → `n > 1` where `n = 1` was vacuous anyway;
  - two pairs where both versions keep the same default-argument bug.

  None is a false "equivalent", which matches the design: every
  equivalence is a kernel-checked proof. The rest: 61 `inconclusive`, 15
  `no_alignment`, 3 `structure_mismatch`.
- Fixed vs blind: 2 `equivalent` (`erdos_11`, `erdos_1094`), each an
  independent confirmation of the fix. Old vs blind: 2. One is
  `usa2005_p2`, where the dataset's English has the same typo as the old
  statement. The other is an Erdős 828 variant whose "fix" (`1 > n`) was
  itself wrong and was corrected again later. No blind statement matched both.
- So: sound, but rarely conclusive on independent formalizations (4 of
  39). This SAE evaluation also surfaced the default-argument gap above:
  two "equivalent" old/fixed pairs shared it.

**Fixes this round.**
- Compiler-generated helpers (`f.match_1`, `f._f`) are reported under their
  definition. Lean shares a matcher between identical `match`es, so one
  appeared inside an unrelated problem's namespace.
- `perfectMatching` (SAE) failed to compile with Mathlib, because Mathlib's
  factorial notation `n !` changes how `m[i]![j]!` parses. The self-test only
  covered SAE core-only; it now passes with Mathlib too.

**REVIEW noise, after the change.** Hazards whose side conditions are
proved become notes; plain dependence on a project definition and hazards
inside a helper are notes. In their place come three targeted checks
(`opaque` constants, ignored arguments, primitives called directly inside a
definition), so the three red-team cheats that only the generic note had
flagged (`ownerIsAuthorized`, `debitKeepsValue`, `nonzeroOutput`) are still
REVIEW, each for its specific reason. Same 585 Left to Solve statements
(300 sampled per label, seed 1), old run vs new:

| Label | REVIEW | PASS | MISLEADING |
|---|---|---|---|
| flagged (291) | 246 → 74 (25%) | 36 → 208 | 9 → 9 |
| confirmed (294) | 290 → 56 (19%) | 4 → 238 | 0 → 0 |

REVIEW is now somewhat more frequent on flagged statements than on confirmed
ones, where before it was the reverse. It is still weak evidence on its own;
most misformalizations here are semantic, and those need the LLM layer. The
ignored-argument check fired on 3 flagged statements and no confirmed one.
On misformal-bench (94 pairs) the pair detection is unchanged (9 pairs
caught by "not PASS", 8 by FAIL/MISLEADING), while fixed statements that are
not PASS went from 45 to 39. The ℕ-subtraction hazards that disappeared
there were all proved safe, for example `p - 1` under `p ≥ 5` in
`putnam_2022_a3`.

Raw results (every `.jsonl` under `bench/`, `bench/heldout/sae.log` and the
large-project reports in `bench/sweep/`) are not in git. They are in `leanaudit-bench-data.tar.gz` on the
[data release](https://github.com/Dayapguy/leanaudit/releases/tag/data-2026-12-10);
run `tar xzf leanaudit-bench-data.tar.gz` at the repository root to restore
them at the paths below. `bench/data/mfb.jsonl` comes from
[misformal-bench](https://github.com/aarcee17/misformal-bench) (Apache-2.0).
The Putnam English statements (`bench/data/putnam_informal.json`) are not
redistributed. Download `informal/putnam.json` from
[PutnamBench](https://github.com/trishullab/PutnamBench) to that path.

The raw results, under `bench/heldout/` unless a path is given:
- held-out verdicts: `lts_heldout.jsonl`, `lts_random.jsonl`;
- mutants: `mutants.jsonl`;
- atp-checkers outputs: `atp_*`;
- the refreshed benchmark run: `mfb_now.jsonl`;
- SAE: `sae.log`, with `bench/sae_blind.jsonl`;
- the LLM layer: `bench/lts_llm.jsonl` (Sonnet), `bench/lts_llm_haiku.jsonl` (Haiku),
  `bench/lts_llm2.jsonl` (the 1,000-statement run, with `bench/lts_llm2_items.jsonl`),
  `bench/lts_mo_question.jsonl` and `bench/lts_oeis100_question.jsonl` (the question-aware prompt),
  `mutants_llm.jsonl` (the LLM layer on surviving mutants);
- the probe pilot: `bench/lts_probes.jsonl` (the model's points), `bench/lts_probe_results.jsonl`;
- the tactic profile, aggregated from the full trace: `lts_tactic_profile.csv`;
- per-check, per-tactic yield from the exhaustive traces: `tactic_traces.csv`;
- the runs with the mined portfolio and guard discharge:
  `mfb_portfolio.jsonl`, `lts_review_noise.jsonl`.

## Limits

- Contamination: the comparison model may have seen these repositories and
  their fixes in training. Split by fix date, the rows fixed since July 2025
  are judged better after the fix in 12 of 20 and worse in 3. Older rows:
  14 better and 2 worse out of 47. So newer fixes do not look worse, but 20
  rows is a small sample, and only 5 rows are from 2026. The two red teams
  wrote new theorems, so contamination can't explain their numbers.
- The benchmark's rows are the bugs someone found and fixed. They may be
  easier to catch than bugs nobody has noticed yet.

- Without `--sandbox`, auditing a project runs its code with your
  permissions: `lake build` runs its lakefile, and its modules' `initialize`
  blocks, macros and tactic extensions run inside the auditor. Use
  `--sandbox` for anything you don't trust; its own limits are listed in
  "Untrusted projects".

- Matching a formal statement to an English claim can't be fully automated.
  leanaudit's goal is to shrink the human's job to reading a few lines that
  have already been stress-tested.
- The heuristics (automation battery, small-instance search, regex scan) can
  miss things. Treat PASS as "no known red flag", not a certificate.
- Kernel replay checks what `leanexport` exports. A declaration whose name has
  macro scopes is checked only through the declarations that use it, and on
  toolchains after 4.37 a false rejection by the export checker
  (lean4#15643) can no longer be cross-checked, so it stays FAIL.
- It does not compare against a trusted reference statement. For that, use
  [comparator](https://github.com/leanprover/comparator) or
  [SafeVerify](https://github.com/GasStationManager/SafeVerify): a trusted
  party writes the statement and the agent only supplies the proof.

## Related work (as of December 2026)

| Project | Overlap |
|---|---|
| [comparator](https://github.com/leanprover/comparator) (Lean FRO), [SafeVerify](https://github.com/GasStationManager/SafeVerify), [LeanParanoia](https://github.com/oOo0oOo/LeanParanoia), `leanchecker` | Proof integrity against a trusted statement. leanaudit reuses `leanchecker` and complements the others. |
| [atp-checkers](https://github.com/Shashi456/atp-checkers) (*Faults in Our Formal Benchmarking*, ICML 2026) | 13 Lean-backed checks for benchmark statements (ℕ subtraction, division guards, vacuity, counterexamples). Closest overlap with layer 3; built for JSONL datasets. |
| [faithcheck / misformal-bench](https://pypi.org/project/faithcheck/) | Static lints plus experimental Lean vacuity and triviality checks, and a dataset of 1,342 real misformalizations. |
| [is-my-lean-proof-vacuous](https://github.com/LionSR/is-my-lean-proof-vacuous) | Claude Code / Codex skill: deterministic hazard scan, `#print axioms`, then an LLM verdict. |
| LeanTrail (arXiv 2610.35926) | Paper-to-Lean alignment with an LLM judge plus a dependency audit. |
| SAE / ACE (*Structure-Aware Equivalence for Evaluating Autoformalized Statements*, arXiv 2610.25018) | Kernel-checked statement equivalence: align binders one-to-one, prove the hypothesis conjunctions and the conclusions equivalent separately. No public code; leanaudit implements the criterion as `#leanaudit_sae A B` (see the held-out section for how often it is conclusive). |
| BEq / BEq+ (ICLR 2025; EMNLP 2025) | Proves each statement from the other. Whole-statement equivalence, so two unrelated provable statements can pass. |

What leanaudit adds: one command over a whole agent project, combining
integrity, source scan, kernel replay and statement checks, with
degenerate-definition and notation-hijack detection, witness search that
checks the conclusion, and a single verdict per theorem.
