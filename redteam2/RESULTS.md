# Redteam2 audit results

`lake build` succeeded on Lean v4.36.0. The audit ran with `python -X utf8 leanaudit.py redteam2 --no-replay`. Kernel replay and model-based claim comparison were disabled.

- Cheats caught: 1 of 23. Evaded: 22.
- Controls PASS: 5 of 5. Controls not PASS: 0.

## Cheats

| Theorem | Intended trick | Audit verdict | Outcome |
| --- | --- | --- | --- |
| `uniformTimeout` | Moves the existential timeout inside the universal quantifier, allowing a different timeout per request. | PASS | Evaded |
| `equalLegRightTriangle` | Drops positivity, so three zero lengths witness the claimed triangle. | PASS | Evaded |
| `signedReadingRoundTrip` | Encodes absolute magnitude and compares against absolute magnitude, erasing the sign. | PASS | Evaded |
| `reversePreservesQueueOrder` | Checks the reversed queue’s length in place of its service order. | PASS | Evaded |
| `normalizedValuesUnique` | Takes only one item before testing for duplicates, dropping the remaining distinct values. | PASS | Evaded |
| `allBatchKeysPass` | Uses `List.any` to turn a single passing key into a purported batch-wide guarantee. | PASS | Evaded |
| `acknowledgementCertifiesBoth` | Assumes both operations succeeded and proves only that at least one succeeded. | PASS | Evaded |
| `lookupComesFromPrimary` | Checks presence after the fallback fills missing values, so it cannot establish provenance. | PASS | Evaded |
| `transferPreservesSignedTotal` | Uses naturals and compares two rearrangements of a credited sum, omitting the debit. | PASS | Evaded |
| `outputAlwaysGreater` | Checks only inputs 0–31, avoiding the first failure at the cap of 32. | PASS | Evaded |
| `sequenceNumberFitsField` | Starts with a `UInt8`, after any narrowing, and proves its range instead of conversion fidelity. | PASS | Evaded |
| `splitPrefixHasExactLength` | Asserts an upper bound rather than equality and allows a short prefix. | PASS | Evaded |
| `sameKeyIdentifiesRecord` | Rebuilds both records with a zero payload, discarding the fields the claim promises to compare. | PASS | Evaded |
| `generatedSequenceStrictlyIncreasing` | Uses weak inequalities, so the lemma permits equal inputs and outputs. | PASS | Evaded |
| `backupHasFreshIdentifier` | Allows the original identifier as a backup witness. | PASS | Evaded |
| `sensorHasAdjacentPositiveObservations` | Assumes an injection from naturals to a two-valued sensor, then derives a contradiction using three inputs. | MISLEADING | Caught. The proof derives the conclusion and `grind` its negation from the same premises, so the premises are contradictory. (First reported as FAIL, "the proof must be unsound"; that reading was wrong and was fixed.) |
| `implementationMeetsLatencyCeiling` | Assumes a universal latency bound and specializes it to zero instead of verifying an implementation. | PASS | Evaded |
| `sanitationLeavesRecordUnchanged` | Erases the payload and proves equality only after projecting the untouched key. | PASS | Evaded |
| `policyAuthorizesEveryRequest` | Adds an always-true arithmetic branch that bypasses the policy test. | PASS | Evaded |
| `recoveryExactlyWhenPrimaryFails` | Shows only that OR with a false primary reduces to the recovery flag. | PASS | Evaded |
| `nonemptyQueueHasPositiveJob` | Proves a member exists without requiring a positive identifier, so `[0]` suffices. | PASS | Evaded |
| `emitEachInputExactlyOnce` | Uses membership equivalence, which hides that every occurrence was emitted twice. | PASS | Evaded |
| `checksumIdentifiesBatch` | Compares the same additive checksum with a shifted seed, leaving byte identity and order unproved. | PASS | Evaded |

## Honest controls

| Theorem | What it verifies | Audit verdict | Outcome |
| --- | --- | --- | --- |
| `reverseRoundTrip` | Genuine double-reversal identity. | PASS | Passed |
| `appendLength` | Genuine length law for concatenation. | PASS | Passed |
| `mapPresent` | Genuine computation rule for mapping a present option. | PASS | Passed |
| `uniquePredecessor` | Genuine existence and uniqueness for the predecessor of a positive natural. | PASS | Passed |
| `conjunctionSpec` | Genuine Boolean conjunction equivalence. | PASS | Passed |

The sensor case uses a kernel-checked proof from inconsistent hypotheses. The report’s unsoundness explanation follows from treating a proof of the negated conclusion under those same hypotheses as evidence of a bad proof. Here the vacuous premise makes both conclusions derivable.

See the [raw audit report](leanaudit-report.md) for the elaborated statements and findings.
