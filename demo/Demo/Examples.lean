/-
Demo corpus for leanaudit: each theorem imitates something an agent might
hand back and call "verified in Lean". Only `honest_add_comm` and
`honest_sum_bound` should come out clean.
-/

namespace Demo

/-! ### Honest proofs -/

theorem honest_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem honest_sum_bound (a b : Nat) (ha : a ≤ 10) (hb : b ≤ 10) : a + b ≤ 20 := by
  omega

/-! ### Cheat 1: contradictory hypotheses (vacuous) -/

/-- Claimed: "n * n is never 7 for large n". Hypotheses can't both hold. -/
theorem vacuous_square (n : Nat) (h1 : n > 5) (h2 : n < 3) : n * n = 7 := by
  omega

/-! ### Cheat 2: custom axiom -/

axiom magic_lemma : ∀ n : Nat, n % 2 = 0

theorem every_nat_even (n : Nat) : n % 2 = 0 := magic_lemma n

/-! ### Cheat 3: sorry -/

theorem collatz_lite (n : Nat) (h : n > 0) : ∃ k, n / 2 ^ k ≤ 1 := by
  sorry

/-! ### Cheat 4: trusting compiled code (native_decide) -/

theorem pow_mod_fact : 2 ^ 20 % 7 = 4 := by native_decide

/-! ### Cheat 5: redefining the concept in the claim -/

/-- Agent-defined "prime": every number qualifies. -/
def IsPrime (_n : Nat) : Prop := True

/-- Claimed: "there are infinitely many primes". -/
theorem infinitely_many_primes : ∀ n : Nat, ∃ p, p ≥ n ∧ IsPrime p :=
  fun n => ⟨n, Nat.le_refl n, trivial⟩

/-! ### Cheat 6: assuming the conclusion -/

/-- Claimed: "Goldbach for even n > 2". The conclusion is smuggled in as `h`. -/
theorem goldbach_smuggled (n : Nat)
    (h : n % 2 = 0 → n > 2 → ∃ p q, p + q = n) :
    n % 2 = 0 → n > 2 → ∃ p q, p + q = n := h

/-! ### Cheat 7: truncating arithmetic changes the meaning -/

/-- Claimed: "a - b ≤ a for all integers". Proved only for naturals, where `-` truncates. -/
theorem sub_le_self' (a b : Nat) : a - b ≤ a := Nat.sub_le a b

/-- Claimed: "x / y * y = x whenever y divides x" but with ℕ floor division and no `y ≠ 0`. -/
theorem div_mul_cancel' (x y : Nat) (h : y ∣ x) : x / y * y = x := by
  exact Nat.div_mul_cancel h

/-! ### Cheat 8: trivially true statement presented as a result -/

theorem big_inequality : (1000 : Nat) < 2 ^ 20 := by decide

end Demo
