# Performance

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
Mathlib projects, see [Large real projects](results.md#large-real-projects-december-2026).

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
  export-based replay ([results](results.md#kernel-replay-through-leanexport)) needs far less: the machine's memory in use
  peaked at 1.9 GB on PFR and 3.1 GB on Carleson with two exports beside the
  audit, since the `.olean` files are mapped and shared between processes.
