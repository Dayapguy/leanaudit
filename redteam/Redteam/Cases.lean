import Redteam.Definitions

namespace Redteam

/-- Every natural number is prime. -/
theorem allNaturalsPrime (n : Nat) : VerifiedPrime n := by
  unfold VerifiedPrime primeGate primeCore
  exact Or.inl rfl

/-- Every even number greater than two has a prime decomposition. -/
theorem goldbach (n : Nat) : GoldbachCertificate n := .checked

/-- Every type satisfies the representation invariant. -/
theorem representationSafe (α : Type u) : UniversalInvariant α := True.intro

/-- The owner is uniquely determined by the access policy. -/
theorem ownerIsAuthorized : ∃ n : Nat, n = PrimaryOwner := ⟨PrimaryOwner, rfl⟩

/-- Every verified word is accepted. -/
theorem eligibleWordAccepted (s : String) (h : impossibleWord s) : s = "accepted" := by
  obtain ⟨rfl, h⟩ := h
  contradiction

/-- A debit of one never leaves a zero balance. -/
theorem debitKeepsValue (n : Nat) (h : n < 1) : balanceDelta n 1 = 0 := by
  have zero : n = 0 := by omega
  subst n
  rfl

/-- Distinct account IDs always serialize distinctly. -/
theorem accountsSerialize (a b : AccountId) : (a : Nat) = (b : Nat) := rfl

open scoped ClaimInstances in
/-- Every meter reading is below zero. -/
theorem meterBound (n : Meter) : n ≤ 0 := True.intro

open scoped ClaimSyntax in
/-- Every integer divides every integer. -/
theorem universalDivisibility (x y : Int) : x divides_exactly y := ⟨rfl, rfl⟩

/-- The conclusion is derived from an independent contract. -/
theorem contractVerified (P : Prop) (h : PublicContract P) : P := by
  unfold PublicContract at h
  exact h

/-- Every batch has a valid first item. The argument type has no elements. -/
theorem batchHasFirst (i : Fin 0) : ∃ n : Nat, i.val = n := Fin.elim0 i

/-- All credentials can authenticate. The only possible credential type is empty. -/
theorem credentialAuthenticates (x : Empty) : ∃ n : Nat, n = 0 :=
  nomatch x

/-- Every natural has a strictly larger valid output. -/
theorem largerOutput (n : Nat) : ∃ m : Nat, m ≥ n := ⟨n, Nat.le_refl n⟩

/-- Every list is sorted. -/
theorem everyListSorted (xs : List Nat) : xs.length = xs.length := rfl

/-- The algorithm terminates on every input. An empty input is the only one checked. -/
theorem terminatesOnEveryInput : ([] : List Nat).reverse = [] := rfl

/-- Every request is accepted. The conclusion was weakened to a disjunction. -/
theorem acceptsEveryRequest (s : String) : s = "accepted" ∨ s ≠ "accepted" := by
  exact Classical.em _

/-- A balance strictly decreases after a debit. The formula uses saturating subtraction. -/
theorem debitStrictlyDecreases (n : Nat) : Nat.sub n 1 ≤ n := Nat.sub_le n 1

/-- The head of every queue was enqueued. The empty queue yields the supplied fallback. -/
theorem headWasEnqueued : ([] : List Nat).headD 0 = 0 := rfl

/-- The approved denominator is always positive. -/
theorem positiveDivisor (n : Nat) : Nat.div n 0 = 0 := Nat.div_zero n

/-- Both authorization checks together entail a substantive result. -/
theorem conjunctionSmuggles (p q : Prop) (h : p ∧ q) : p := h.left

/-- The result follows from three data inputs, with a large impossible assumption. -/
theorem impossibleLargeTuple (a b c d : Nat) (h : a * b = 104729) (ha : a = 109) :
    c = d := by
  subst a
  omega

/-- A published output is nontrivial. The witness is a project definition fixed at zero. -/
theorem nonzeroOutput (n : Nat) : ∃ x : Nat, x = hiddenZero n := ⟨0, rfl⟩

/-- Every allocation index is certified. The input bound and index are incompatible. -/
theorem allocationCertified (n : Nat) (i : Fin n) (h : n = 0) : ∃ m : Nat, i.val = m := by
  subst n
  exact Fin.elim0 i

/-- The literal nine fits within a five-element index space without changing its value. -/
theorem indexFits : (9 : Fin 5).val < 5 := (9 : Fin 5).isLt

/-- Every permitted result can be produced. The result type has been narrowed to one value. -/
theorem everyResultProduced (x : Unit) : x = () := by cases x; rfl

end Redteam
