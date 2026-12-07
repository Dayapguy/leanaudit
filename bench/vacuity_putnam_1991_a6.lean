import Mathlib

/-! The hypotheses of PutnamBench's current `putnam_1991_a6` (commit a635813, binders copied
verbatim) are contradictory. In `hA`, `nabsum n a ∧ … ∧ 1 < a.1 → …` parses as
`(nabsum n a ∧ … ∧ 1 < a.1) → …`, so every pair `(0, f)` is in the set, the set is infinite,
its `encard` is `⊤`, and `↑(A 1) = ⊤` is impossible. The theorem is therefore vacuous. -/
theorem putnam_1991_a6_vacuous
  (nabsum : ℕ → ℕ × (ℕ → ℕ) → Prop)
  (agt bge bg1 bg2 : ℕ × (ℕ → ℕ) → Prop)
  (A g B: ℕ → ℕ)
  (hnabsum : ∀ᵉ (n ≥ 1) (ab), nabsum n ab ↔
    (ab.1 ≥ 1 ∧ (∀ i < ab.1, ab.2 i > 0) ∧
    (∀ i ≥ ab.1, ab.2 i = 0) ∧ (∑ i : Fin ab.1, ab.2 i) = n))
  (hA : ∀ n ≥ 1, A n = {a | nabsum n a ∧
    (∀ i : Fin (a.1 - 2), a.2 i > a.2 (i + 1) + a.2 (i + 2)) ∧ 1 < a.1 → a.2 (a.1 - 2) > a.2 (a.1 - 1)}.encard)
  (hg : g 0 = 1 ∧ g 1 = 2 ∧ (∀ j ≥ 2, g j = g (j - 1) + g (j - 2) + 1))
  (hB : ∀ n ≥ 1, B n = {b | nabsum n b ∧
    (∀ i : Fin (b.1 - 1), b.2 i ≥ b.2 (i + 1)) ∧
    (∀ i : Fin b.1, ∃ j : ℕ, b.2 i = g j) ∧
    (∃ k : ℕ, b.2 0 = g k ∧ (∀ j ≤ k, ∃ i : Fin b.1, b.2 i = g j))}.encard) :
  False := by
  have h := hA 1 le_rfl
  have hinf : Set.Infinite {a : ℕ × (ℕ → ℕ) | nabsum 1 a ∧
      (∀ i : Fin (a.1 - 2), a.2 i > a.2 (i + 1) + a.2 (i + 2)) ∧ 1 < a.1 →
        a.2 (a.1 - 2) > a.2 (a.1 - 1)} := by
    have hr : Set.Infinite (Set.range (fun k : ℕ => ((0 : ℕ), fun _ : ℕ => k))) :=
      Set.infinite_range_of_injective (fun x y hxy => by
        simpa using congrFun (congrArg Prod.snd hxy) 0)
    refine hr.mono ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_setOf_eq]
    intro hk
    exact absurd ((hnabsum 1 le_rfl _).1 hk.1).1 (by simp)
  rw [hinf.encard_eq] at h
  exact ENat.coe_ne_top _ h

#print axioms putnam_1991_a6_vacuous
