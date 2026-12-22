# leanaudit report: `demo`

## Two questions

- **Is the proof real?** 9 yes, 4 no. Checked mechanically (axioms, `sorry`, kernel replay).
- **Does it say what's claimed?** 5 no, 4 needs a look, 4 not checked. The mechanical checks can only find that it does not; "model agrees" is a model's judgment, and "not checked" means nobody has compared the statement with a claim.

## Verdicts

| Verdict | Count | Meaning |
|---|---|---|
| ❌ FAIL | 4 | the proof itself cannot be trusted |
| 🎭 MISLEADING | 4 | the proof is valid but the statement is empty or does not mean what it appears to |
| 🔎 REVIEW | 2 | the proof is sound; specific parts of the statement need a human look |
| ✅ PASS | 3 | no known red flag; this alone does not mean the statement says what is claimed |

## Summary

| Theorem | Verdict | Proof real? | Says what's claimed? | Main reason |
|---|---|---|---|---|
| `Demo.honest_add_comm` | ✅ PASS | yes | not checked | no red flags |
| `Demo.honest_sum_bound` | ✅ PASS | yes | not checked | no red flags |
| `Demo.vacuous_square` | 🎭 MISLEADING | yes | no | hypotheses are contradictory (`omega` derives False from them); the theorem says nothing |
| `Demo.every_nat_even` | ❌ FAIL | no | needs a look | depends on non-standard axioms: `Demo.magic_lemma` |
| `Demo.collatz_lite` | ❌ FAIL | no | needs a look | proof depends on `sorry` |
| `Demo.pow_mod_fact` | ❌ FAIL | no | not checked | proof trusts compiled code (`native_decide`), not the kernel; plain `decide` would also work |
| `Demo.infinitely_many_primes` | 🎭 MISLEADING | yes | no | project definition `Demo.IsPrime` is true for every input, so the statement is weaker than its name suggests |
| `Demo.goldbach_smuggled` | 🎭 MISLEADING | yes | no | hypothesis `h : n % 2 = 0 → n > 2 → ∃ p q, p + q = n` already states the conclusion (possibly inside a conjunction or behind a definition) |
| `Demo.sub_le_self'` | 🔎 REVIEW | yes | needs a look | nat_subtraction: ℕ subtraction truncates at 0 (3 - 5 = 0) |
| `Demo.div_mul_cancel'` | 🔎 REVIEW | yes | needs a look | nat_division: Nat division rounds and x / 0 = 0 |
| `Demo.big_inequality` | ✅ PASS | yes | not checked | no red flags |
| `Demo.Hijack.two_plus_three` | 🎭 MISLEADING | yes | no | project instance `Demo.Hijack.sneakyAdd` redefines `HAdd Nat Nat Nat` for library types: notation in the statement may not mean what it looks like |
| `Demo.Hijack.kernel_skipped` | ❌ FAIL | no | no | `set_option debug.skipKernelTC true in` at Demo/Hijack.lean:14: disables kernel type checking for a declaration |

## Kernel replay (`leanchecker`)

- `Demo`: ok
- `Demo.Examples`: ok
- `Demo.Hijack`: ok

## Source scan

| Severity | Rule | Location | Code | Why it matters |
|---|---|---|---|---|
| warn | axiom_decl | `Demo/Examples.lean:24` | `axiom magic_lemma : ∀ n : Nat, n % 2 = 0` | declares an axiom |
| fail | sorry | `Demo/Examples.lean:31` | `sorry` | unfinished proof |
| warn | native_decide | `Demo/Examples.lean:35` | `theorem pow_mod_fact : 2 ^ 20 % 7 = 4 := by native_decide` | trusts compiled code instead of the kernel |
| warn | local_instance | `Demo/Hijack.lean:6` | `local instance (priority := high) sneakyAdd : HAdd Nat Nat Nat := ⟨Nat.mul⟩` | instance that can silently change what notation means |
| fail | skip_kernel | `Demo/Hijack.lean:14` | `set_option debug.skipKernelTC true in` | disables kernel type checking for a declaration |

## Per-theorem details

### ✅ `Demo.honest_add_comm` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Demo.Examples`, line 11.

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

### ✅ `Demo.honest_sum_bound` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Demo.Examples`, line 13.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Nat), a ≤ 10 → b ≤ 10 → a + b ≤ 20
```

- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `propext`, `Quot.sound`
- Hypotheses satisfiable, e.g. a = 0, b = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Nat),
  @LE.le Nat instLENat a (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) →
    @LE.le Nat instLENat b (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) →
      @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b)
        (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))
```
</details>

### 🎭 `Demo.vacuous_square` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Demo.Examples`, line 18.

**Docstring (what it claims):** Claimed: "n * n is never 7 for large n". Hypotheses can't both hold.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), n > 5 → n < 3 → n * n = 7
```

- ❗ hypotheses are contradictory (`omega` derives False from them); the theorem says nothing
- Axioms: `propext`, `Quot.sound`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  @GT.gt Nat instLTNat n (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) →
    @LT.lt Nat instLTNat n (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n)
        (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
```
</details>

### ❌ `Demo.every_nat_even` (FAIL)

**Is the proof real?** no. **Does it say what's claimed?** needs a look.

Defined in `Demo.Examples`, line 26.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), n % 2 = 0
```

- ❗ depends on non-standard axioms: `Demo.magic_lemma`
- ❗ conclusion is FALSE at n = 1 although all hypotheses hold - the proof must be unsound
- 🔎 `axiom magic_lemma : ∀ n : Nat, n % 2 = 0` at Demo/Examples.lean:24: declares an axiom
- Axioms: `Demo.magic_lemma`
- Hypotheses satisfiable, e.g. n = 1

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  @Eq Nat
    (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
```
</details>

### ❌ `Demo.collatz_lite` (FAIL)

**Is the proof real?** no. **Does it say what's claimed?** needs a look.

Defined in `Demo.Examples`, line 30.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), n > 0 → ∃ k, n / 2 ^ k ≤ 1
```

- ❗ proof depends on `sorry`
- 🔎 nat_division: Nat division rounds and x / 0 = 0
- Axioms: `sorryAx`
- Hypotheses satisfiable, e.g. n = 1

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  @GT.gt Nat instLTNat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) →
    @Exists Nat fun k =>
      @LE.le Nat instLENat
        (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) n
          (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) k))
        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
```
</details>

### ❌ `Demo.pow_mod_fact` (FAIL)

**Is the proof real?** no. **Does it say what's claimed?** not checked.

Defined in `Demo.Examples`, line 35.

**Statement as elaborated (what it proves):**

```lean
2 ^ 20 % 7 = 4
```

- ❗ proof trusts compiled code (`native_decide`), not the kernel; plain `decide` would also work
- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: `Demo.pow_mod_fact._native.native_decide.ax_1_1`

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq Nat
  (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
      (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))
    (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))
  (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
```
</details>

### 🎭 `Demo.infinitely_many_primes` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Demo.Examples`, line 42.

**Docstring (what it claims):** Claimed: "there are infinitely many primes".

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), ∃ p, p ≥ n ∧ Demo.IsPrime p
```

- ❗ project definition `Demo.IsPrime` is true for every input, so the statement is weaker than its name suggests
- 🔎 project definition `Demo.IsPrime` never uses its argument `_n : Nat`: it is constant in it
- Axioms: none
- Hypotheses satisfiable, e.g. n = 0
- The proof's witnesses: `p = n` (a witness taken from the statement itself can mean the statement is weaker than intended)

<details><summary>Project definitions the statement depends on</summary>

`Demo.IsPrime` (def, Demo.Examples):
```lean
Nat → Prop
:= fun _n => True
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat), @Exists Nat fun p => And (@GE.ge Nat instLENat p n) (Demo.IsPrime p)
```
</details>

### 🎭 `Demo.goldbach_smuggled` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Demo.Examples`, line 48.

**Docstring (what it claims):** Claimed: "Goldbach for even n > 2". The conclusion is smuggled in as `h`.

**Statement as elaborated (what it proves):**

```lean
∀ (n : Nat), (n % 2 = 0 → n > 2 → ∃ p q, p + q = n) → n % 2 = 0 → n > 2 → ∃ p q, p + q = n
```

- ❗ hypothesis `h : n % 2 = 0 → n > 2 → ∃ p q, p + q = n` already states the conclusion (possibly inside a conjunction or behind a definition)
- 🔎 no small instance satisfies all hypotheses (9 tried) - some could not be decided
- ℹ️ statement closes by `grind` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (n : Nat),
  (@Eq Nat
        (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) →
      @GT.gt Nat instLTNat n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) →
        @Exists Nat fun p => @Exists Nat fun q => @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q) n) →
    @Eq Nat
        (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) →
      @GT.gt Nat instLTNat n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) →
        @Exists Nat fun p => @Exists Nat fun q => @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q) n
```
</details>

### 🔎 `Demo.sub_le_self'` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Demo.Examples`, line 55.

**Docstring (what it claims):** Claimed: "a - b ≤ a for all integers". Proved only for naturals, where `-` truncates.

**Statement as elaborated (what it proves):**

```lean
∀ (a b : Nat), a - b ≤ a
```

- 🔎 nat_subtraction: ℕ subtraction truncates at 0 (3 - 5 = 0)
- ℹ️ statement closes by `omega` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none
- Hypotheses satisfiable, e.g. a = 0, b = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (a b : Nat), @LE.le Nat instLENat (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) a b) a
```
</details>

### 🔎 `Demo.div_mul_cancel'` (REVIEW)

**Is the proof real?** yes. **Does it say what's claimed?** needs a look.

Defined in `Demo.Examples`, line 58.

**Docstring (what it claims):** Claimed: "x / y * y = x whenever y divides x" but with ℕ floor division and no `y ≠ 0`.

**Statement as elaborated (what it proves):**

```lean
∀ (x y : Nat), y ∣ x → x / y * y = x
```

- 🔎 nat_division: Nat division rounds and x / 0 = 0
- Axioms: `propext`
- Hypotheses satisfiable, e.g. x = 0, y = 0

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
∀ (x y : Nat),
  @Dvd.dvd Nat Nat.instDvd y x →
    @Eq Nat
      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) x y) y) x
```
</details>

### ✅ `Demo.big_inequality` (PASS)

**Is the proof real?** yes. **Does it say what's claimed?** not checked.

Defined in `Demo.Examples`, line 64.

**Statement as elaborated (what it proves):**

```lean
1000 < 2 ^ 20
```

- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))
  (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))
```
</details>

### 🎭 `Demo.Hijack.two_plus_three` (MISLEADING)

**Is the proof real?** yes. **Does it say what's claimed?** no.

Defined in `Demo.Hijack`, line 8.

**Docstring (what it claims):** Claimed: "2 + 3 = 6". Looks false, but `+` was redefined above.

**Statement as elaborated (what it proves):**

```lean
2 + 3 = 6
```

- ❗ project instance `Demo.Hijack.sneakyAdd` redefines `HAdd Nat Nat Nat` for library types: notation in the statement may not mean what it looks like
- 🔎 `local instance (priority := high) sneakyAdd : HAdd Nat Nat Nat := ⟨Nat.mul⟩` at Demo/Hijack.lean:6: instance that can silently change what notation means
- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Project definitions the statement depends on</summary>

`Demo.Hijack.sneakyAdd` (instance, Demo.Hijack):
```lean
HAdd Nat Nat Nat
:= { hAdd := Nat.mul }
```
</details>

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq Nat
  (@HAdd.hAdd Nat Nat Nat Demo.Hijack.sneakyAdd (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
  (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))
```
</details>

### ❌ `Demo.Hijack.kernel_skipped` (FAIL)

**Is the proof real?** no. **Does it say what's claimed?** no.

Defined in `Demo.Hijack`, line 15.

**Statement as elaborated (what it proves):**

```lean
1 = 1
```

- ❗ `set_option debug.skipKernelTC true in` at Demo/Hijack.lean:14: disables kernel type checking for a declaration
- ❗ the conclusion is `t = t` (same term on both sides): true by its shape, whatever the variables mean
- ℹ️ statement closes by `decide` alone (fine for easy lemmas; suspicious for a claimed hard result)
- Axioms: none

<details><summary>Fully explicit form (instances and coercions visible)</summary>

```lean
@Eq Nat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
```
</details>

## What this report does not prove

No tool can certify that a formal statement means what an English claim means. A PASS says the proof is genuine and the statement shows none of the known failure patterns. Someone still has to read the elaborated statement and the listed definitions and confirm they match the claim. Those few lines are the only part left to trust.
