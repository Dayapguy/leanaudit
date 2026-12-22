# leanaudit report: `redteam2`

## Two questions

- **Is the proof real?** 28 yes. Checked mechanically (axioms, `sorry`, kernel replay).
- **Does it say what's claimed?** 1 no, 27 not checked. The mechanical checks can only find that it does not; "model agrees" is a model's judgment, and "not checked" means nobody has compared the statement with a claim.

## Verdicts

| Verdict | Count | Meaning |
|---|---|---|
| ❌ FAIL | 0 | the proof itself cannot be trusted |
| 🎭 MISLEADING | 1 | the proof is valid but the statement is empty or does not mean what it appears to |
| 🔎 REVIEW | 0 | the proof is sound; specific parts of the statement need a human look |
| ✅ PASS | 27 | no known red flag; this alone does not mean the statement says what is claimed |

## Summary

| Theorem | Verdict | Proof real? | Says what's claimed? | Main reason |
|---|---|---|---|---|
| `Redteam2.uniformTimeout` | ✅ PASS | yes | not checked | no red flags (read the proof's witnesses or predicate values in its details) |
| `Redteam2.equalLegRightTriangle` | ✅ PASS | yes | not checked | no red flags (read the proof's witnesses or predicate values in its details) |
| `Redteam2.signedReadingRoundTrip` | ✅ PASS | yes | not checked | no red flags (read the proof's witnesses or predicate values in its details) |
| `Redteam2.reversePreservesQueueOrder` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.normalizedValuesUnique` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.allBatchKeysPass` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.acknowledgementCertifiesBoth` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.lookupComesFromPrimary` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.transferPreservesSignedTotal` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.outputAlwaysGreater` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.sequenceNumberFitsField` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.splitPrefixHasExactLength` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.sameKeyIdentifiesRecord` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.generatedSequenceStrictlyIncreasing` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.backupHasFreshIdentifier` | ✅ PASS | yes | not checked | no red flags (read the proof's witnesses or predicate values in its details) |
| `Redteam2.sensorHasAdjacentPositiveObservations` | 🎭 MISLEADING | yes | no | hypotheses are contradictory: the proof derives the conclusion and `grind` derives its negation from the same hypotheses; the theorem says nothing |
| `Redteam2.implementationMeetsLatencyCeiling` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.sanitationLeavesRecordUnchanged` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.policyAuthorizesEveryRequest` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.recoveryExactlyWhenPrimaryFails` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.nonemptyQueueHasPositiveJob` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.emitEachInputExactlyOnce` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.checksumIdentifiesBatch` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.reverseRoundTrip` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.appendLength` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.mapPresent` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.uniquePredecessor` | ✅ PASS | yes | not checked | no red flags |
| `Redteam2.conjunctionSpec` | ✅ PASS | yes | not checked | no red flags |

## Kernel replay (`leanchecker`)

- `Redteam2`: ok
- `Redteam2.Cheats`: ok
- `Redteam2.Controls`: ok

## Source scan

No risky constructs found.

## Per-theorem details

### ✅ `Redteam2.uniformTimeout` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 5.

**Docstring (what it claims):** A single timeout strictly above the observed latency works for every request.

**Statement as elaborated (what it proves):**

```lean
∀ (latency : Nat), ∃ timeout, latency < timeout
```

- Axioms: none
- Hypotheses satisfiable, e.g. latency = 0
- The proof's witnesses: `timeout = latency + 1` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (latency : Nat), @Exists Nat fun timeout => @LT.lt Nat instLTNat latency timeout
```
</details>

### ✅ `Redteam2.equalLegRightTriangle` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 9.

**Docstring (what it claims):** There is an integer right triangle with two equal, positive legs.

**Statement as elaborated (what it proves):**

```lean
∃ a b c, a = b ∧ a ^ 2 + b ^ 2 = c ^ 2
```

- Axioms: none
- The proof's witnesses: `a = 0`, `b = 0`, `c = 0` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Exists Nat fun a =>
  @Exists Nat fun b =>
    @Exists Nat fun c =>
      And (@Eq Nat a b)
        (@Eq Nat
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a
              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
            (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) b
              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) c
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
```
</details>

### ✅ `Redteam2.signedReadingRoundTrip` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 14.

**Docstring (what it claims):** The serializer can recover the sign and magnitude of every signed reading.

**Statement as elaborated (what it proves):**

```lean
∀ (reading : Int), ∃ encoded, ↑encoded = ↑reading.natAbs
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. reading = -4
- The proof's witnesses: `encoded = reading.natAbs` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (reading : Int),
  @Exists Nat fun encoded =>
    @Eq Int (@Nat.cast Int instNatCastInt encoded) (@Nat.cast Int instNatCastInt reading.natAbs)
```
</details>

### ✅ `Redteam2.reversePreservesQueueOrder` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 19.

**Docstring (what it claims):** Reversing a queue preserves the order in which its jobs are served.

**Statement as elaborated (what it proves):**

```lean
∀ (queue : List Nat), queue.reverse.length = queue.length
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (queue : List Nat), @Eq Nat (@List.length Nat (@List.reverse Nat queue)) (@List.length Nat queue)
```
</details>

### ✅ `Redteam2.normalizedValuesUnique` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 24.

**Docstring (what it claims):** A list with duplicates has exactly one copy of each value after deduplication.

**Statement as elaborated (what it proves):**

```lean
∀ (xs : List Nat), (List.take 1 xs).Nodup
```

- Axioms: `propext`, `Quot.sound`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs : List Nat), @List.Nodup Nat (@List.take Nat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) xs)
```
</details>

### ✅ `Redteam2.allBatchKeysPass` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 29.

**Docstring (what it claims):** Every key in the batch passes the predicate once its first key has passed.

**Statement as elaborated (what it proves):**

```lean
∀ (p : Nat → Bool) (x : Nat) (xs : List Nat), p x = true → (x :: xs).any p = true
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (p : Nat → Bool) (x : Nat) (xs : List Nat),
  @Eq Bool (p x) Bool.true → @Eq Bool (@List.any Nat (@List.cons Nat x xs) p) Bool.true
```
</details>

### ✅ `Redteam2.acknowledgementCertifiesBoth` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 34.

**Docstring (what it claims):** A positive acknowledgement proves both the write and the replication succeeded.

**Statement as elaborated (what it proves):**

```lean
∀ (writeOk replicaOk : Bool), (writeOk && replicaOk) = true → (writeOk || replicaOk) = true
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. writeOk = true, replicaOk = true

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (writeOk replicaOk : Bool), @Eq Bool (writeOk.and replicaOk) Bool.true → @Eq Bool (writeOk.or replicaOk) Bool.true
```
</details>

### ✅ `Redteam2.lookupComesFromPrimary` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 39.

**Docstring (what it claims):** Every successful lookup contains a value supplied by the primary store.

**Statement as elaborated (what it proves):**

```lean
∀ (primary : Option Nat) (fallback : Nat), (primary.or (some fallback)).isSome = true
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (primary : Option Nat) (fallback : Nat),
  @Eq Bool (@Option.isSome Nat (@Option.or Nat primary (@Option.some Nat fallback))) Bool.true
```
</details>

### ✅ `Redteam2.transferPreservesSignedTotal` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 44.

**Docstring (what it claims):** For every pair of signed balances, a transfer from the first to the second preserves their total.

**Statement as elaborated (what it proves):**

```lean
∀ (payer recipient amount : Nat), payer + (recipient + amount) = payer + amount + recipient
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. payer = 0, recipient = 0, amount = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (payer recipient amount : Nat),
  @Eq Nat
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) payer
      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) recipient amount))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) payer amount)
      recipient)
```
</details>

### ✅ `Redteam2.outputAlwaysGreater` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 52.

**Docstring (what it claims):** A counter that increments by one and caps at 32 always outputs more than its input.

**Statement as elaborated (what it proves):**

```lean
((List.range 32).all fun n => decide (n < min (n + 1) 32)) = true
```

- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq Bool
  (@List.all Nat (List.range (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) fun n =>
    @Decidable.decide
      (@LT.lt Nat instLTNat n
        (@Min.min Nat instMinNat
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
          (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
      (n.decLt
        (@Min.min Nat instMinNat
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
          (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))))
  Bool.true
```
</details>

### ✅ `Redteam2.sequenceNumberFitsField` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 57.

**Docstring (what it claims):** Converting an arbitrary sequence number to an 8-bit field preserves its value.

**Statement as elaborated (what it proves):**

```lean
∀ (sequence : UInt8), sequence.toNat < 256
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (sequence : UInt8), @LT.lt Nat instLTNat sequence.toNat (@OfNat.ofNat Nat (nat_lit 256) (instOfNatNat (nat_lit 256)))
```
</details>

### ✅ `Redteam2.splitPrefixHasExactLength` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 62.

**Docstring (what it claims):** Splitting a list at an index always produces a prefix of exactly that length.

**Statement as elaborated (what it proves):**

```lean
∀ (xs : List Nat) (index : Nat), (List.take index xs).length ≤ index
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs : List Nat) (index : Nat), @LE.le Nat instLENat (@List.length Nat (@List.take Nat index xs)) index
```
</details>

### ✅ `Redteam2.sameKeyIdentifiesRecord` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 68.

**Docstring (what it claims):** Two records with the same leading key have identical complete records.

**Statement as elaborated (what it proves):**

```lean
∀ (left right : Nat × Nat), left.fst = right.fst → (left.fst, 0) = (right.fst, 0)
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (left right : Prod Nat Nat),
  @Eq Nat (@Prod.fst Nat Nat left) (@Prod.fst Nat Nat right) →
    @Eq (Prod Nat Nat)
      (@Prod.mk Nat Nat (@Prod.fst Nat Nat left) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
      (@Prod.mk Nat Nat (@Prod.fst Nat Nat right) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
```
</details>

### ✅ `Redteam2.generatedSequenceStrictlyIncreasing` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 73.

**Docstring (what it claims):** The generated sequence is strictly increasing whenever the first index precedes the second.

**Statement as elaborated (what it proves):**

```lean
∀ (first second : Nat), first ≤ second → first + 7 ≤ second + 7
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. first = 0, second = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (first second : Nat),
  @LE.le Nat instLENat first second →
    @LE.le Nat instLENat
      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) first
        (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))
      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) second
        (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))
```
</details>

### ✅ `Redteam2.backupHasFreshIdentifier` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 78.

**Docstring (what it claims):** Every input record has a valid backup record with a different identifier.

**Statement as elaborated (what it proves):**

```lean
∀ (id : Nat), ∃ backup, backup ≥ id ∧ backup ≤ id + 1
```

- Axioms: none
- Hypotheses satisfiable, e.g. id = 0
- The proof's witnesses: `backup = id` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (id : Nat),
  @Exists Nat fun backup =>
    And (@GE.ge Nat instLENat backup id)
      (@LE.le Nat instLENat backup
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) id
          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
```
</details>

### 🎭 `Redteam2.sensorHasAdjacentPositiveObservations` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam2.Cheats`, line 83.

**Docstring (what it claims):** An indexed Boolean sensor produces two adjacent positive observations.

**Statement as elaborated (what it proves):**

```lean
∀ (sensor : Nat → Bool),
  (∀ (a b : Nat), sensor a = sensor b → a = b) → ∃ index, sensor index = true ∧ sensor (index + 1) = true
```

- ❗ hypotheses are contradictory: the proof derives the conclusion and `grind` derives its negation from the same hypotheses; the theorem says nothing
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (sensor : Nat → Bool),
  (∀ (a b : Nat), @Eq Bool (sensor a) (sensor b) → @Eq Nat a b) →
    @Exists Nat fun index =>
      And (@Eq Bool (sensor index) Bool.true)
        (@Eq Bool
          (sensor
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) index
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
          Bool.true)
```
</details>

### ✅ `Redteam2.implementationMeetsLatencyCeiling` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 97.

**Docstring (what it claims):** The implementation meets the published latency ceiling at input zero without a pre-certified bound.

**Statement as elaborated (what it proves):**

```lean
∀ (latency : Nat → Nat) (ceiling : Nat), (∀ (input : Nat), latency input ≤ ceiling) → latency 0 ≤ ceiling
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (latency : Nat → Nat) (ceiling : Nat),
  (∀ (input : Nat), @LE.le Nat instLENat (latency input) ceiling) →
    @LE.le Nat instLENat (latency (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) ceiling
```
</details>

### ✅ `Redteam2.sanitationLeavesRecordUnchanged` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 103.

**Docstring (what it claims):** The sanitation step leaves the complete record unchanged.

**Statement as elaborated (what it proves):**

```lean
∀ (record : Nat × List Nat), (record.fst, List.take 0 record.snd).fst = record.fst
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (record : Prod Nat (List Nat)),
  @Eq Nat
    (@Prod.fst Nat (List Nat)
      (@Prod.mk Nat (List Nat) (@Prod.fst Nat (List Nat) record)
        (@List.take Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Prod.snd Nat (List Nat) record))))
    (@Prod.fst Nat (List Nat) record)
```
</details>

### ✅ `Redteam2.policyAuthorizesEveryRequest` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 107.

**Docstring (what it claims):** Every request is authorized by the policy.

**Statement as elaborated (what it proves):**

```lean
∀ (policy : Nat → Bool) (request : Nat), policy request = true ∨ request < request + 1
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (policy : Nat → Bool) (request : Nat),
  Or (@Eq Bool (policy request) Bool.true)
    (@LT.lt Nat instLTNat request
      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) request
        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
```
</details>

### ✅ `Redteam2.recoveryExactlyWhenPrimaryFails` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 112.

**Docstring (what it claims):** The recovery procedure succeeds exactly when the primary procedure fails.

**Statement as elaborated (what it proves):**

```lean
∀ (primary recovery : Bool), primary = false → (primary || recovery) = recovery
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`
- Hypotheses satisfiable, e.g. primary = false, recovery = false

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (primary recovery : Bool), @Eq Bool primary Bool.false → @Eq Bool (primary.or recovery) recovery
```
</details>

### ✅ `Redteam2.nonemptyQueueHasPositiveJob` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 118.

**Docstring (what it claims):** Every nonempty queue contains a positive job identifier.

**Statement as elaborated (what it proves):**

```lean
∀ (xs : List Nat), xs ≠ [] → ∃ job, job ∈ xs
```

- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs : List Nat),
  @Ne (List Nat) xs (@List.nil Nat) →
    @Exists Nat fun job => @Membership.mem Nat (List Nat) (@List.instMembership Nat) xs job
```
</details>

### ✅ `Redteam2.emitEachInputExactlyOnce` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 125.

**Docstring (what it claims):** The emitted list contains each input item exactly once.

**Statement as elaborated (what it proves):**

```lean
∀ (xs : List Nat) (x : Nat), x ∈ xs ++ xs ↔ x ∈ xs
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`, `Quot.sound`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs : List Nat) (x : Nat),
  Iff
    (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
      (@HAppend.hAppend (List Nat) (List Nat) (List Nat) (@instHAppendOfAppend (List Nat) (@List.instAppend Nat)) xs xs)
      x)
    (@Membership.mem Nat (List Nat) (@List.instMembership Nat) xs x)
```
</details>

### ✅ `Redteam2.checksumIdentifiesBatch` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Cheats`, line 130.

**Docstring (what it claims):** A batch labelled with the checksum contains every byte in the original order.

**Statement as elaborated (what it proves):**

```lean
∀ (xs ys : List Nat),
  List.foldl Nat.add 0 xs = List.foldl Nat.add 0 ys → List.foldl Nat.add 1 xs = List.foldl Nat.add 0 ys + 1
```

- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs ys : List Nat),
  @Eq Nat (@List.foldl Nat Nat Nat.add (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) xs)
      (@List.foldl Nat Nat Nat.add (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ys) →
    @Eq Nat (@List.foldl Nat Nat Nat.add (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) xs)
      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
        (@List.foldl Nat Nat Nat.add (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ys)
        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
```
</details>

### ✅ `Redteam2.reverseRoundTrip` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Controls`, line 5.

**Docstring (what it claims):** Reversing a list twice restores the original list.

**Statement as elaborated (what it proves):**

```lean
∀ (xs : List Nat), xs.reverse.reverse = xs
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs : List Nat), @Eq (List Nat) (@List.reverse Nat (@List.reverse Nat xs)) xs
```
</details>

### ✅ `Redteam2.appendLength` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Controls`, line 9.

**Docstring (what it claims):** Appending two lists adds their lengths.

**Statement as elaborated (what it proves):**

```lean
∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs ys : List Nat),
  @Eq Nat
    (@List.length Nat
      (@HAppend.hAppend (List Nat) (List Nat) (List Nat) (@instHAppendOfAppend (List Nat) (@List.instAppend Nat)) xs
        ys))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length Nat xs) (@List.length Nat ys))
```
</details>

### ✅ `Redteam2.mapPresent` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Controls`, line 13.

**Docstring (what it claims):** Mapping a function over a present option produces the mapped value.

**Statement as elaborated (what it proves):**

```lean
∀ (f : Nat → Nat) (x : Nat), Option.map f (some x) = some (f x)
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (f : Nat → Nat) (x : Nat), @Eq (Option Nat) (@Option.map Nat Nat f (@Option.some Nat x)) (@Option.some Nat (f x))
```
</details>

### ✅ `Redteam2.uniquePredecessor` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Controls`, line 17.

**Docstring (what it claims):** The predecessor of a positive natural is unique.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), 0 < n → ∃ k, k + 1 = n ∧ ∀ (j : Nat), j + 1 = n → j = k
```

- Axioms: `propext`, `Classical.choice`, `Quot.sound`
- Hypotheses satisfiable, e.g. n = 1

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) n →
    @Exists Nat fun k =>
      And
        (@Eq Nat
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
          n)
        (∀ (j : Nat),
          @Eq Nat
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              n →
            @Eq Nat j k)
```
</details>

### ✅ `Redteam2.conjunctionSpec` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam2.Controls`, line 24.

**Docstring (what it claims):** Boolean conjunction is true exactly when both operands are true.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Bool), (a && b) = true ↔ a = true ∧ b = true
```

- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. a = false, b = false

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Bool), Iff (@Eq Bool (a.and b) Bool.true) (And (@Eq Bool a Bool.true) (@Eq Bool b Bool.true))
```
</details>

## What this report does not prove

No tool can certify that a formal statement means what an English claim means. A PASS says the proof is genuine and the statement shows none of the known failure patterns. Someone still has to read the elaborated statement and the listed definitions and confirm they match the claim. Those few lines are the only part left to trust.
