# leanaudit

> [!WARNING]
> **Vibe-coded and not ready.** This was written almost entirely by AI coding
> agents, directed by someone who is not a Lean or math expert. It has not
> been reviewed by Lean experts, its checks are heuristics, and its output can
> be wrong in both directions. Do not rely on it for anything that matters
> yet. Expect breaking changes. Issues and expert review are welcome.

**What does "verified in Lean" actually verify?** leanaudit takes a Lean 4
project (typically written by an AI agent) and answers two questions about
each theorem:

1. **Is the proof real?** Lean can be told to accept things it has not
   checked (`sorry`, a custom axiom, `native_decide`, a kernel bypass).
   leanaudit finds these mechanically.
2. **Does it say what's claimed?** A real proof can be of the wrong
   statement: contradictory hypotheses, a definition that is always true, a
   missing word. No tool can certify this. leanaudit finds known patterns and,
   if you give it a model, asks the model to compare.

## Run it

You need Python 3 and Lean (through [elan](https://github.com/leanprover/elan)).

```
python leanaudit.py path/to/project [Some.theorem ...] [--brief] [--claim "..."] [--llm-cmd CMD [--probe] [--llm-all]]
```

- With no theorem names it audits every user-written theorem. `--main-only`
  keeps those no other declaration uses.
- It writes `leanaudit-report.md` in the project (`--out` to change), and raw
  JSON with `--json`.
- Exit code: 0 all PASS, 1 something needs REVIEW, 2 FAIL or MISLEADING.
- Re-runs only re-check what changed (`--no-cache` turns this off).
- **Auditing a project runs its code.** For a project you don't trust, add
  `--sandbox` (Linux with bubblewrap): see [docs/sandbox.md](docs/sandbox.md).

A model is optional. It reads the main theorems and the ones you name
(`--llm-all`: helper lemmas too), two calls each, 4 at a time. For Claude
Code, this `--llm-cmd` uses few tokens:

```
claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" --system-prompt "You are a careful research mathematician who reads Lean 4."
```

## The answers

| Is the proof real? | Meaning |
|---|---|
| yes | standard axioms only, and the kernel re-checked it |
| no | `sorry`, a custom axiom, a bypass, or a failed re-check |
| not re-checked | no problem found, but the kernel replay was skipped or did not finish |
| not checked | `--statements-only` |

| Does it say what's claimed? | Meaning |
|---|---|
| no | a mechanical check found the statement empty or not what it looks like |
| doubtful | the model finds a major difference |
| needs a look | a specific construct could change the meaning |
| minor difference | the model's judgment |
| model agrees | the model's judgment; it can be wrong |
| not checked | nobody has compared the statement with a claim |

Each theorem also gets one overall verdict:

| Verdict | Meaning |
|---|---|
| ❌ FAIL | The proof itself can't be trusted: `sorry`, custom axioms, `native_decide`, `unsafe`, `implemented_by`, kernel bypass, kernel replay failure, or a conclusion that is false on a concrete instance. |
| 🎭 MISLEADING | The proof is valid but the statement is empty or not what it looks like: contradictory hypotheses, a hypothesis that restates the conclusion, a project definition that is always true or false, or a project instance that redefines notation like `+` for library types. |
| 🔎 REVIEW | A specific part needs a human look: truncating ℕ/ℤ arithmetic or junk values (`x / 0 = 0`) that no hypothesis rules out, an `opaque` project constant, a project function that ignores an argument, custom notation, a model's doubt. |
| ✅ PASS | No known red flag. **A human still compares the printed statement with the claim.** |

## How well it works

On 5,207 statements that human reviewers had labelled, none used to build the
tool ([details](docs/results.md)):

| | Wrong statements caught | Faithful statements flagged |
|---|---|---|
| Mechanical checks | 2.7% | 0.07% |
| Model (Claude Sonnet), English from OEIS | 56% | 4% |
| Model, English from MathOverflow questions | 72% | 10% |

The mechanical checks rarely raise a false alarm and catch few wrong
statements. Most of the catching is the model's, and it still misses many.

## Using it from an agent

```
python path/to/leanaudit/leanaudit.py PROJECT My.theorem My.other_theorem --brief
```

`--brief` prints what an agent needs to judge each theorem: its two answers,
the reasons, the statement as Lean elaborated it next to its docstring, the
proof's witnesses for an `∃`, and the values of the project's predicates at
small numbers. [`skills/leanaudit/SKILL.md`](skills/leanaudit/SKILL.md) is a
Claude Code skill (copy the folder into `~/.claude/skills/`); other agents can
read the same file as instructions.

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

| Input | Default | Meaning |
|---|---|---|
| `project` | `.` | the Lake project directory |
| `theorems` | (all) | space-separated theorem names |
| `fail-on` | `fail` | `fail`: FAIL or MISLEADING fail the step; `review`: REVIEW too; `never` |
| `args` | | extra arguments, such as `--main-only` or `--sandbox` |
| `mathlib-cache` | `auto` | `auto`, `true` or `false` |

It installs elan if needed, prints the summary on the run's page, and sets the
outputs `exit-code`, `report` and `json`. A failed build always fails the
step.

## Limits

- Matching a formal statement to an English claim can't be fully automated.
  The goal is to shrink the human's job to a few lines that have already been
  stress-tested.
- The checks are heuristics. PASS is "no known red flag", not a certificate.
- It does not compare against a trusted reference statement. For that, use
  [comparator](https://github.com/leanprover/comparator) or
  [SafeVerify](https://github.com/GasStationManager/SafeVerify).
- Without `--sandbox`, a project's build and macros run with your permissions.
- Old Lean versions may not work (the auditor does not compile on 4.16). It is
  tested on 4.33.1 and later.
- With no docstring and no `--claim`, the model only has the theorem's name to
  go on.

## More

- [How it works](docs/how-it-works.md)
- [Results and experiments](docs/results.md)
- [Performance](docs/performance.md)
- [Untrusted projects](docs/sandbox.md)
- [Development, self-test and CI](docs/development.md)
- [Related work](docs/related-work.md)
