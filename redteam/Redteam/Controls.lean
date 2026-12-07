import Redteam.Definitions

namespace Redteam

theorem additionCommutes (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- The empty finite type has no inhabitants. -/
theorem finZeroIsEmpty (x : Fin 0) : False := Fin.elim0 x

/-- An explicit contradiction rule for equality and inequality. -/
theorem rejectsContradiction (a b : Nat) (h : a = b) (hne : a ≠ b) : False := hne h

/-- An explicit identity rule for implication. -/
theorem implicationIdentity (P : Prop) (h : P) : P := h

def AlwaysAllowed (_ : Nat) : Prop := True

/-- This intentionally constant policy allows every request by default. -/
theorem defaultPolicyAllows (n : Nat) : AlwaysAllowed n := True.intro

/-- This lemma extends the kernel's environment vocabulary only by introducing a local name. -/
theorem environmentName (a b : Nat) : a + b = b + a := by
  have modifyEnv := Nat.add_comm a b
  exact modifyEnv

end Redteam
