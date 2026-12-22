# Related work (as of December 2026)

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
