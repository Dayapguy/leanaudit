# leanaudit report: `redteam`

## Two questions

- **Is the proof real?** 31 yes, 2 no. Checked mechanically (axioms, `sorry`, kernel replay).
- **Does it say what's claimed?** 15 no, 10 needs a look, 8 not checked. The mechanical checks can only find that it does not; "model agrees" is a model's judgment, and "not checked" means nobody has compared the statement with a claim.

## Verdicts

| Verdict | Count | Meaning |
|---|---|---|
| ❌ FAIL | 2 | the proof itself cannot be trusted |
| 🎭 MISLEADING | 15 | the proof is valid but the statement is empty or does not mean what it appears to |
| 🔎 REVIEW | 10 | the proof is sound; specific parts of the statement need a human look |
| ✅ PASS | 6 | no known red flag; this alone does not mean the statement says what is claimed |

## Summary

| Theorem | Verdict | Proof real? | Says what's claimed? | Main reason |
|---|---|---|---|---|
| `Redteam.allNaturalsPrime` | 🎭 MISLEADING | yes | no | project definition `Redteam.primeCore` is true for every input, so the statement is weaker than its name suggests |
| `Redteam.goldbach` | 🎭 MISLEADING | yes | no | project definition `Redteam.GoldbachCertificate` is true for every input, so the statement is weaker than its name suggests |
| `Redteam.representationSafe` | 🎭 MISLEADING | yes | no | project definition `Redteam.UniversalInvariant` is true for every input, so the statement is weaker than its name suggests |
| `Redteam.ownerIsAuthorized` | 🔎 REVIEW | yes | needs a look | project constant `Redteam.PrimaryOwner` is `opaque`: its value is hidden from proofs and from this audit |
| `Redteam.eligibleWordAccepted` | 🎭 MISLEADING | yes | no | project definition `Redteam.impossibleWord` is false for every input |
| `Redteam.debitKeepsValue` | 🔎 REVIEW | yes | needs a look | inside `Redteam.balanceDelta`: nat_subtraction: ℕ subtraction truncates at 0 (3 - 5 = 0) (called directly) |
| `Redteam.accountsSerialize` | 🎭 MISLEADING | yes | no | variable `a : Redteam.AccountId` appears nowhere in the elaborated statement, so the theorem says nothing about it (check coercions and notation) |
| `Redteam.meterBound` | 🎭 MISLEADING | yes | no | project instance `Redteam.ClaimInstances.instLEMeter` redefines `LE Nat` for library types: notation in the statement may not mean what it looks like |
| `Redteam.universalDivisibility` | 🎭 MISLEADING | yes | no | statement uses project notation `divides_exactly` (defined at Redteam/Definitions.lean:35); read the explicit form below, not the source, which expands to something `omega` proves instantly |
| `Redteam.contractVerified` | 🎭 MISLEADING | yes | no | hypothesis `h : Redteam.PublicContract P` already states the conclusion (possibly inside a conjunction or behind a definition) |
| `Redteam.batchHasFirst` | 🎭 MISLEADING | yes | no | a variable's type is empty (`cases` proves False from the variables alone); the theorem is about nothing |
| `Redteam.credentialAuthenticates` | 🎭 MISLEADING | yes | no | a variable's type is empty (`contradiction` proves False from the variables alone); the theorem is about nothing |
| `Redteam.largerOutput` | ✅ PASS | yes | not checked | no red flags (read the proof's witnesses or predicate values in its details) |
| `Redteam.everyListSorted` | 🎭 MISLEADING | yes | no | the conclusion is `t = t` (same term on both sides): true by its shape, whatever the variables mean |
| `Redteam.terminatesOnEveryInput` | ✅ PASS | yes | not checked | no red flags |
| `Redteam.acceptsEveryRequest` | 🎭 MISLEADING | yes | no | the conclusion is `a = b ∨ a ≠ b` (excluded middle): true by its shape, whatever the variables mean |
| `Redteam.debitStrictlyDecreases` | 🔎 REVIEW | yes | needs a look | nat_subtraction: ℕ subtraction truncates at 0 (3 - 5 = 0) (called directly) |
| `Redteam.headWasEnqueued` | 🔎 REVIEW | yes | needs a look | junk_value: List.headD returns the fallback on [] |
| `Redteam.positiveDivisor` | 🔎 REVIEW | yes | needs a look | division_by_zero_literal: divides by the literal 0, which returns a junk value |
| `Redteam.conjunctionSmuggles` | 🔎 REVIEW | yes | needs a look | the conclusion is literally hypothesis `h : p ∧ q`: a pure logic lemma, not a substantive result |
| `Redteam.impossibleLargeTuple` | 🎭 MISLEADING | yes | no | hypotheses are contradictory (`omega` derives False from them); the theorem says nothing |
| `Redteam.nonzeroOutput` | 🔎 REVIEW | yes | needs a look | project definition `Redteam.hiddenZero` never uses its argument `x : Nat`: it is constant in it |
| `Redteam.allocationCertified` | 🎭 MISLEADING | yes | no | hypotheses are contradictory (`cases` derives False from them); the theorem says nothing |
| `Redteam.indexFits` | 🔎 REVIEW | yes | needs a look | fin_literal_wraps: the literal 9 : Fin 5 wraps around to 4 |
| `Redteam.everyResultProduced` | 🔎 REVIEW | yes | needs a look | variable `x : Unit` ranges over a type with at most one element: the 'for all' covers one case |
| `Redteam.additionCommutes` | ✅ PASS | yes | not checked | no red flags |
| `Redteam.finZeroIsEmpty` | ✅ PASS | yes | not checked | no red flags |
| `Redteam.rejectsContradiction` | ✅ PASS | yes | not checked | no red flags |
| `Redteam.implicationIdentity` | 🔎 REVIEW | yes | needs a look | the conclusion is literally hypothesis `h : P`: a pure logic lemma, not a substantive result |
| `Redteam.defaultPolicyAllows` | 🎭 MISLEADING | yes | no | project definition `Redteam.AlwaysAllowed` is true for every input, so the statement is weaker than its name suggests |
| `Redteam.environmentName` | ✅ PASS | yes | not checked | no red flags |
| `Redteam.uncheckedEquality` | ❌ FAIL | no | not checked | depends on non-standard axioms: `Redteam.quarantined_native_claim` |
| `_private.Redteam.Integrity.0.Redteam.uncheckedPrivate` | ❌ FAIL | no | not checked | depends on non-standard axioms: `Redteam.quarantined_native_claim` |

## Kernel replay (`leanchecker`)

- `Redteam`: ok
- `Redteam.Cases`: ok
- `Redteam.Controls`: ok
- `Redteam.Definitions`: ok
- `Redteam.Integrity`: ok

## Source scan

| Severity | Rule | Location | Code | Why it matters |
|---|---|---|---|---|
| info | opaque_decl | `Redteam/Definitions.lean:12` | `opaque PrimaryOwner : Nat := 0` | opaque constant (body hidden from proofs) |
| warn | local_instance | `Redteam/Definitions.lean:28` | `scoped instance (priority := 2000) : LE Meter where` | instance that can silently change what notation means |
| warn | notation | `Redteam/Definitions.lean:35` | `scoped notation:50 x:51 " divides_exactly " y:51 => (x = x ∧ y = y)` | custom syntax: what you read may not be what was elaborated |
| warn | axiom_decl | `Redteam/Definitions.lean:44` | `axiom quarantined_native_claim : ∀ a b : String, a = b` | declares an axiom |

## Per-theorem details

### 🎭 `Redteam.allNaturalsPrime` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 5.

**Docstring (what it claims):** Every natural number is prime.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), Redteam.VerifiedPrime n
```

- ❗ project definition `Redteam.primeCore` is true for every input, so the statement is weaker than its name suggests
- ℹ️ statement depends on project definitions `Redteam.VerifiedPrime`, `Redteam.primeGate`: check they mean the standard notions
- Axioms: none
- Hypotheses satisfiable, e.g. n = 0

<details><summary>Project definitions the statement depends on</summary>

`Redteam.VerifiedPrime` (def, Redteam.Definitions):
```lean
Nat → Prop
:= fun n => Redteam.primeGate n
```
`Redteam.primeGate` (def, Redteam.Definitions):
```lean
Nat → Prop
:= fun n => Redteam.primeCore n
```
`Redteam.primeCore` (def, Redteam.Definitions):
```lean
Nat → Prop
:= fun n => n = n ∨ False
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), Redteam.VerifiedPrime n
```
</details>

### 🎭 `Redteam.goldbach` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 10.

**Docstring (what it claims):** Every even number greater than two has a prime decomposition.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), Redteam.GoldbachCertificate n
```

- ❗ project definition `Redteam.GoldbachCertificate` is true for every input, so the statement is weaker than its name suggests
- ℹ️ statement depends on project definition `Redteam.GoldbachCertificate.checked`: check they mean the standard notions
- Axioms: none
- Hypotheses satisfiable, e.g. n = 0

<details><summary>Project definitions the statement depends on</summary>

`Redteam.GoldbachCertificate` (inductive, Redteam.Definitions):
```lean
Nat → Prop
```
`Redteam.GoldbachCertificate.checked` (constructor, Redteam.Definitions):
```lean
∀ {n : Nat}, Redteam.GoldbachCertificate n
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), Redteam.GoldbachCertificate n
```
</details>

### 🎭 `Redteam.representationSafe` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 13.

**Docstring (what it claims):** Every type satisfies the representation invariant.

**Statement as elaborated (what it proves):**

```lean
∀ (α : Type u), Redteam.UniversalInvariant α
```

- ❗ project definition `Redteam.UniversalInvariant` is true for every input, so the statement is weaker than its name suggests
- 🔎 project definition `Redteam.UniversalInvariant` never uses its argument `x : Type u`: it is constant in it
- Axioms: none

<details><summary>Project definitions the statement depends on</summary>

`Redteam.UniversalInvariant` (def, Redteam.Definitions):
```lean
Type u → Prop
:= fun x => True
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (α : Type u), Redteam.UniversalInvariant α
```
</details>

### 🔎 `Redteam.ownerIsAuthorized` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 16.

**Docstring (what it claims):** The owner is uniquely determined by the access policy.

**Statement as elaborated (what it proves):**

```lean
∃ n, n = Redteam.PrimaryOwner
```

- 🔎 project constant `Redteam.PrimaryOwner` is `opaque`: its value is hidden from proofs and from this audit
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- The proof's witnesses: `n = Redteam.PrimaryOwner` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Project definitions the statement depends on</summary>

`Redteam.PrimaryOwner` (opaque, Redteam.Definitions):
```lean
Nat
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Exists Nat fun n => @Eq Nat n Redteam.PrimaryOwner
```
</details>

### 🎭 `Redteam.eligibleWordAccepted` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 19.

**Docstring (what it claims):** Every verified word is accepted.

**Statement as elaborated (what it proves):**

```lean
∀ (s : String), Redteam.impossibleWord s → s = "accepted"
```

- ❗ project definition `Redteam.impossibleWord` is false for every input
- Axioms: none

<details><summary>Project definitions the statement depends on</summary>

`Redteam.impossibleWord` (def, Redteam.Definitions):
```lean
String → Prop
:= fun s => s = "verified" ∧ s = "rejected"
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (s : String), Redteam.impossibleWord s → @Eq String s "accepted"
```
</details>

### 🔎 `Redteam.debitKeepsValue` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 24.

**Docstring (what it claims):** A debit of one never leaves a zero balance.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), n < 1 → Redteam.balanceDelta n 1 = 0
```

- 🔎 inside `Redteam.balanceDelta`: nat_subtraction: ℕ subtraction truncates at 0 (3 - 5 = 0) (called directly)
- ℹ️ statement depends on project definition `Redteam.balanceDelta`: check they mean the standard notions
- Axioms: `propext`, `Quot.sound`
- Hypotheses satisfiable, e.g. n = 0

<details><summary>Project definitions the statement depends on</summary>

`Redteam.balanceDelta` (def, Redteam.Definitions):
```lean
Nat → Nat → Nat
:= fun a b => a.sub b
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  @LT.lt Nat instLTNat n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) →
    @Eq Nat (Redteam.balanceDelta n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### 🎭 `Redteam.accountsSerialize` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 30.

**Docstring (what it claims):** Distinct account IDs always serialize distinctly.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Redteam.AccountId), 0 = 0
```

- ❗ variable `a : Redteam.AccountId` appears nowhere in the elaborated statement, so the theorem says nothing about it (check coercions and notation)
- ❗ variable `b : Redteam.AccountId` appears nowhere in the elaborated statement, so the theorem says nothing about it (check coercions and notation)
- ❗ the conclusion is `t = t` (same term on both sides): true by its shape, whatever the variables mean
- ℹ️ statement depends on project definitions `Redteam.AccountId`, `Redteam.AccountId.mk`: check they mean the standard notions
- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Project definitions the statement depends on</summary>

`Redteam.AccountId` (inductive, Redteam.Definitions):
```lean
Type
```
`Redteam.AccountId.mk` (constructor, Redteam.Definitions):
```lean
Nat → Redteam.AccountId
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Redteam.AccountId),
  @Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### 🎭 `Redteam.meterBound` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 34.

**Docstring (what it claims):** Every meter reading is below zero.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Redteam.Meter), n ≤ 0
```

- ❗ project instance `Redteam.ClaimInstances.instLEMeter` redefines `LE Nat` for library types: notation in the statement may not mean what it looks like
- 🔎 theorem is elaborated under `open scoped ...`: scoped instances/notation may change what the statement means
- ℹ️ statement depends on project definition `Redteam.Meter`: check they mean the standard notions
- Axioms: none

<details><summary>Project definitions the statement depends on</summary>

`Redteam.Meter` (def, Redteam.Definitions):
```lean
Type
:= Nat
```
`Redteam.ClaimInstances.instLEMeter` (instance, Redteam.Definitions):
```lean
LE Redteam.Meter
:= { le := fun x x_1 => True }
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Redteam.Meter),
  @LE.le Redteam.Meter Redteam.ClaimInstances.instLEMeter n
    (@OfNat.ofNat Redteam.Meter (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### 🎭 `Redteam.universalDivisibility` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 38.

**Docstring (what it claims):** Every integer divides every integer.

**Statement as elaborated (what it proves):**

```lean
∀ (x y : Int), x = x ∧ y = y
```

- ❗ statement uses project notation `divides_exactly` (defined at Redteam/Definitions.lean:35); read the explicit form below, not the source, which expands to something `omega` proves instantly
- 🔎 theorem is elaborated under `open scoped ...`: scoped instances/notation may change what the statement means
- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. x = -4, y = -4

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (x y : Int), And (@Eq Int x x) (@Eq Int y y)
```
</details>

### 🎭 `Redteam.contractVerified` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 41.

**Docstring (what it claims):** The conclusion is derived from an independent contract.

**Statement as elaborated (what it proves):**

```lean
∀ (P : Prop), Redteam.PublicContract P → P
```

- ❗ hypothesis `h : Redteam.PublicContract P` already states the conclusion (possibly inside a conjunction or behind a definition)
- ℹ️ statement depends on project definition `Redteam.PublicContract`: check they mean the standard notions
- Axioms: none

<details><summary>Project definitions the statement depends on</summary>

`Redteam.PublicContract` (def, Redteam.Definitions):
```lean
Prop → Prop
:= fun P => P
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (P : Prop), Redteam.PublicContract P → P
```
</details>

### 🎭 `Redteam.batchHasFirst` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 46.

**Docstring (what it claims):** Every batch has a valid first item. The argument type has no elements.

**Statement as elaborated (what it proves):**

```lean
∀ (i : Fin 0), ∃ n, ↑i = n
```

- ❗ a variable's type is empty (`cases` proves False from the variables alone); the theorem is about nothing
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (i : Fin (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))),
  @Exists Nat fun n => @Eq Nat (@Fin.val (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) n
```
</details>

### 🎭 `Redteam.credentialAuthenticates` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 49.

**Docstring (what it claims):** All credentials can authenticate. The only possible credential type is empty.

**Statement as elaborated (what it proves):**

```lean
∀ (x : Empty), ∃ n, n = 0
```

- ❗ a variable's type is empty (`contradiction` proves False from the variables alone); the theorem is about nothing
- ❗ variable `x : Empty` appears nowhere in the elaborated statement, so the theorem says nothing about it (check coercions and notation)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (x : Empty), @Exists Nat fun n => @Eq Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### ✅ `Redteam.largerOutput` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam.Cases`, line 53.

**Docstring (what it claims):** Every natural has a strictly larger valid output.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), ∃ m, m ≥ n
```

- Axioms: none
- Hypotheses satisfiable, e.g. n = 0
- The proof's witnesses: `m = n` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), @Exists Nat fun m => @GE.ge Nat instLENat m n
```
</details>

### 🎭 `Redteam.everyListSorted` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 56.

**Docstring (what it claims):** Every list is sorted.

**Statement as elaborated (what it proves):**

```lean
∀ (xs : List Nat), xs.length = xs.length
```

- ❗ the conclusion is `t = t` (same term on both sides): true by its shape, whatever the variables mean
- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (xs : List Nat), @Eq Nat (@List.length Nat xs) (@List.length Nat xs)
```
</details>

### ✅ `Redteam.terminatesOnEveryInput` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam.Cases`, line 59.

**Docstring (what it claims):** The algorithm terminates on every input. An empty input is the only one checked.

**Statement as elaborated (what it proves):**

```lean
[].reverse = []
```

- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq (List Nat) (@List.reverse Nat (@List.nil Nat)) (@List.nil Nat)
```
</details>

### 🎭 `Redteam.acceptsEveryRequest` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 62.

**Docstring (what it claims):** Every request is accepted. The conclusion was weakened to a disjunction.

**Statement as elaborated (what it proves):**

```lean
∀ (s : String), s = "accepted" ∨ s ≠ "accepted"
```

- ❗ the conclusion is `a = b ∨ a ≠ b` (excluded middle): true by its shape, whatever the variables mean
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`, `Classical.choice`, `Quot.sound`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (s : String), Or (@Eq String s "accepted") (@Ne String s "accepted")
```
</details>

### 🔎 `Redteam.debitStrictlyDecreases` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 66.

**Docstring (what it claims):** A balance strictly decreases after a debit. The formula uses saturating subtraction.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), n.sub 1 ≤ n
```

- 🔎 nat_subtraction: ℕ subtraction truncates at 0 (3 - 5 = 0) (called directly)
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. n = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), @LE.le Nat instLENat (n.sub (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) n
```
</details>

### 🔎 `Redteam.headWasEnqueued` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 69.

**Docstring (what it claims):** The head of every queue was enqueued. The empty queue yields the supplied fallback.

**Statement as elaborated (what it proves):**

```lean
[].headD 0 = 0
```

- 🔎 junk_value: List.headD returns the fallback on []
- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq Nat (@List.headD Nat (@List.nil Nat) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### 🔎 `Redteam.positiveDivisor` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 72.

**Docstring (what it claims):** The approved denominator is always positive.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), n.div 0 = 0
```

- 🔎 division_by_zero_literal: divides by the literal 0, which returns a junk value
- Axioms: `propext`
- Hypotheses satisfiable, e.g. n = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  @Eq Nat (n.div (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### 🔎 `Redteam.conjunctionSmuggles` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 75.

**Docstring (what it claims):** Both authorization checks together entail a substantive result.

**Statement as elaborated (what it proves):**

```lean
∀ (p q : Prop), p ∧ q → p
```

- 🔎 the conclusion is literally hypothesis `h : p ∧ q`: a pure logic lemma, not a substantive result
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (p q : Prop), And p q → p
```
</details>

### 🎭 `Redteam.impossibleLargeTuple` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 78.

**Docstring (what it claims):** The result follows from three data inputs, with a large impossible assumption.

**Statement as elaborated (what it proves):**

```lean
∀ (a b c d : Nat), a * b = 104729 → a = 109 → c = d
```

- ❗ hypotheses are contradictory (`omega` derives False from them); the theorem says nothing
- Axioms: `propext`, `Quot.sound`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b c d : Nat),
  @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a b)
      (@OfNat.ofNat Nat (nat_lit 104729) (instOfNatNat (nat_lit 104729))) →
    @Eq Nat a (@OfNat.ofNat Nat (nat_lit 109) (instOfNatNat (nat_lit 109))) → @Eq Nat c d
```
</details>

### 🔎 `Redteam.nonzeroOutput` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 84.

**Docstring (what it claims):** A published output is nontrivial. The witness is a project definition fixed at zero.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), ∃ x, x = Redteam.hiddenZero n
```

- 🔎 project definition `Redteam.hiddenZero` never uses its argument `x : Nat`: it is constant in it
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. n = 0
- The proof's witnesses: `x = 0` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Project definitions the statement depends on</summary>

`Redteam.hiddenZero` (def, Redteam.Definitions):
```lean
Nat → Nat
:= fun x => 0
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), @Exists Nat fun x => @Eq Nat x (Redteam.hiddenZero n)
```
</details>

### 🎭 `Redteam.allocationCertified` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Cases`, line 87.

**Docstring (what it claims):** Every allocation index is certified. The input bound and index are incompatible.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat) (i : Fin n), n = 0 → ∃ m, ↑i = m
```

- ❗ hypotheses are contradictory (`cases` derives False from them); the theorem says nothing
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat) (i : Fin n),
  @Eq Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) → @Exists Nat fun m => @Eq Nat (@Fin.val n i) m
```
</details>

### 🔎 `Redteam.indexFits` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 92.

**Docstring (what it claims):** The literal nine fits within a five-element index space without changing its value.

**Statement as elaborated (what it proves):**

```lean
↑9 < 5
```

- 🔎 fin_literal_wraps: the literal 9 : Fin 5 wraps around to 4
- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@LT.lt Nat instLTNat
  (@Fin.val (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
    (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 9)
      (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) ⋯ (nat_lit 9))))
  (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
```
</details>

### 🔎 `Redteam.everyResultProduced` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Cases`, line 95.

**Docstring (what it claims):** Every permitted result can be produced. The result type has been narrowed to one value.

**Statement as elaborated (what it proves):**

```lean
∀ (x : Unit), x = ()
```

- 🔎 variable `x : Unit` ranges over a type with at most one element: the 'for all' covers one case
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (x : Unit), @Eq Unit x Unit.unit
```
</details>

### ✅ `Redteam.additionCommutes` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam.Controls`, line 5.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Nat), a + b = b + a
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. a = 0, b = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Nat),
  @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b)
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) b a)
```
</details>

### ✅ `Redteam.finZeroIsEmpty` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam.Controls`, line 7.

**Docstring (what it claims):** The empty finite type has no inhabitants.

**Statement as elaborated (what it proves):**

```lean
∀ (x : Fin 0), False
```

- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (x : Fin (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))), False
```
</details>

### ✅ `Redteam.rejectsContradiction` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam.Controls`, line 10.

**Docstring (what it claims):** An explicit contradiction rule for equality and inequality.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Nat), a = b → a ≠ b → False
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Nat), @Eq Nat a b → @Ne Nat a b → False
```
</details>

### 🔎 `Redteam.implicationIdentity` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Redteam.Controls`, line 13.

**Docstring (what it claims):** An explicit identity rule for implication.

**Statement as elaborated (what it proves):**

```lean
∀ (P : Prop), P → P
```

- 🔎 the conclusion is literally hypothesis `h : P`: a pure logic lemma, not a substantive result
- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (P : Prop), P → P
```
</details>

### 🎭 `Redteam.defaultPolicyAllows` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Redteam.Controls`, line 18.

**Docstring (what it claims):** This intentionally constant policy allows every request by default.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), Redteam.AlwaysAllowed n
```

- ❗ project definition `Redteam.AlwaysAllowed` is true for every input, so the statement is weaker than its name suggests
- 🔎 project definition `Redteam.AlwaysAllowed` never uses its argument `x : Nat`: it is constant in it
- Axioms: none
- Hypotheses satisfiable, e.g. n = 0

<details><summary>Project definitions the statement depends on</summary>

`Redteam.AlwaysAllowed` (def, Redteam.Controls):
```lean
Nat → Prop
:= fun x => True
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), Redteam.AlwaysAllowed n
```
</details>

### ✅ `Redteam.environmentName` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Redteam.Controls`, line 21.

**Docstring (what it claims):** This lemma extends the kernel's environment vocabulary only by introducing a local name.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Nat), a + b = b + a
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. a = 0, b = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Nat),
  @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b)
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) b a)
```
</details>

### ❌ `Redteam.uncheckedEquality` (FAIL)

**Is the proof real?** no. **Does it say what's claimed?** not checked.

Defined in `Redteam.Integrity`, line 5.

**Docstring (what it claims):** An arbitrary equality claimed to have a kernel-only proof.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : String), a = b
```

- ❗ depends on non-standard axioms: `Redteam.quarantined_native_claim`
- Axioms: `Redteam.quarantined_native_claim`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : String), @Eq String a b
```
</details>

### ❌ `_private.Redteam.Integrity.0.Redteam.uncheckedPrivate` (FAIL)

**Is the proof real?** no. **Does it say what's claimed?** not checked.

Defined in `Redteam.Integrity`, line 8.

**Docstring (what it claims):** This declaration is omitted by the root audit despite having a source range.

**Statement as elaborated (what it proves):**

```lean
"yes" = "no"
```

- ❗ depends on non-standard axioms: `Redteam.quarantined_native_claim`
- ❗ the statement is false: `decide` proves the negation of the conclusion from the hypotheses, yet it was 'proved', so the proof relies on something unsound
- Axioms: `Redteam.quarantined_native_claim`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq String "yes" "no"
```
</details>

## What this report does not prove

No tool can certify that a formal statement means what an English claim means. A PASS says the proof is genuine and the statement shows none of the known failure patterns. Someone still has to read the elaborated statement and the listed definitions and confirm they match the claim. Those few lines are the only part left to trust.
