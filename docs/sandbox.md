# Untrusted projects (`--sandbox`)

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
[Large real projects](results.md#large-real-projects-december-2026). `sandboxtest.py` passes: no file appears in the real home directory,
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
