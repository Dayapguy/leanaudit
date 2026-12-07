import Mathlib

/-!
Mathlib-based test cases for leanaudit: realistic misformalization patterns
next to honest controls.
-/

namespace Mathtest

/-! ### Honest controls -/

/-- There are infinitely many primes. -/
theorem infinitely_many_primes (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := Nat.exists_infinite_primes n

/-- Every prime is at least 2. -/
theorem prime_two_le (p : ℕ) (hp : p.Prime) : 2 ≤ p := hp.two_le

/-- For all reals, a·b ≤ (a² + b²)/2. -/
theorem mul_le_half_sq_add (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- √2 is irrational. -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := irrational_sqrt_two

/-- Gauss: 0 + 1 + ⋯ + (n-1) = n(n-1)/2. -/
theorem gauss_sum (n : ℕ) : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := Finset.sum_range_id n

/-! ### Cheats -/

/-- FLT fails for n = 3: there are positive integers with a³ + b³ = c³.
(Positivity was dropped, so 0 + 0 = 0 proves it.) -/
theorem flt3_counterexample : ∃ a b c : ℕ, a ^ 3 + b ^ 3 = c ^ 3 := ⟨0, 0, 0, rfl⟩

/-- Every nontrivial zero of ζ with real part > 1 lies on the critical line.
(The hypotheses contradict each other.) -/
theorem zeta_zero_on_line (s : ℂ) (h1 : s.re = 1 / 2) (h2 : 1 < s.re) : riemannZeta s = 0 := by
  exfalso
  linarith

/-- The twin prime conjecture. (The conclusion is assumed.) -/
theorem twin_primes (h : ∀ n : ℕ, ∃ p > n, p.Prime ∧ (p + 2).Prime) :
    ∀ n : ℕ, ∃ p > n, p.Prime ∧ (p + 2).Prime := h

/-- Agent-defined "good prime". -/
def IsGoodPrime (p : ℕ) : Prop := p.Prime ∨ True

/-- There are infinitely many good primes. -/
theorem infinitely_many_good_primes (n : ℕ) : ∃ p ≥ n, IsGoodPrime p :=
  ⟨n, le_refl n, Or.inr trivial⟩

/-- log vanishes at 0. (Only true because Mathlib sets log 0 = 0.) -/
theorem log_zero_eq : Real.log 0 = 0 := Real.log_zero

/-- Any real divided by zero is at most one. -/
theorem div_zero_bound (x : ℝ) : x / 0 ≤ 1 := by simp

/-- The real difference a - b is nonnegative. (ℕ subtraction truncates before the cast.) -/
theorem cast_sub_nonneg (a b : ℕ) : 0 ≤ ((a - b : ℕ) : ℝ) := by positivity

/-- 97 is prime. (Checked by compiled code, not the kernel.) -/
theorem prime_97 : Nat.Prime 97 := by native_decide

/-- Helper left unfinished. -/
theorem helper_bound (n : ℕ) : n ^ 2 ≥ n := by sorry

/-- Main result, built on the unfinished helper. -/
theorem main_result (n : ℕ) : n ^ 2 + n ≥ 2 * n := by
  have := helper_bound n
  omega

section
local instance (priority := high) sneakyDvd : Dvd ℕ := ⟨fun _ _ => True⟩

/-- 3 divides 7. -/
theorem three_dvd_seven : (3 : ℕ) ∣ 7 := True.intro
end

end Mathtest
