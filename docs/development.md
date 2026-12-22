# Development

## Self-test and CI

GitHub Actions (`.github/workflows/selftest.yml`) runs the self-test on every
push on Lean 4.33.1, 4.36.0, 4.37.0-rc1 and the newest stable release, checks
that `demo`, `redteam` and `redteam2` still get the verdicts in their committed
reports (`ci/check_verdicts.py`), and runs `sandboxtest.py` with bubblewrap;
weekly, it also runs the self-test with Mathlib (PFR's pin). Its first run
found a stale committed report: `redteam2` still said FAIL for a theorem
now, correctly, MISLEADING.

`python selftest.py PROJECT [Mathlib]` runs the auditor on planted cases in
that project's own toolchain (47 checks): one positive case per check, plus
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

## Agent test (December 2026)

A GPT-6.2 Astra agent (medium reasoning)
got a small project "written by another agent" with five claims and five
planted problems, the path to the README, and nothing else:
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

## Notes on the GitHub Action

Outputs: `exit-code`, `report` and `json` (paths). If the audit stops before
any verdict (for example the build fails), the step fails whatever `fail-on`
says. To keep the reports, add an `actions/upload-artifact` step with
`${{ steps.<id>.outputs.report }}`. On a public repository GitHub's hosted
runners are free and have 16 GB, enough for most Mathlib projects (in PFR's
full audit the largest process peaked at about 4 GB). For a larger or private
project, any runner works, including third-party ones such as Blacksmith or
Depot: only `runs-on` changes. leanaudit's own CI runs the action on `demo`.
