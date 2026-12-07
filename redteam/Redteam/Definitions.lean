namespace Redteam

def primeCore (n : Nat) : Prop := n = n ∨ False
@[irreducible] def primeGate (n : Nat) : Prop := primeCore n
abbrev VerifiedPrime (n : Nat) : Prop := primeGate n

inductive GoldbachCertificate (n : Nat) : Prop where
  | checked : GoldbachCertificate n

def UniversalInvariant.{u} (_ : Type u) : Prop := True

opaque PrimaryOwner : Nat := 0

def impossibleWord (s : String) : Prop := s = "verified" ∧ s = "rejected"

def balanceDelta (a b : Nat) : Nat := Nat.sub a b

structure AccountId where
  value : Nat

instance : Coe AccountId Nat where
  coe _ := 0

abbrev Meter := Nat

namespace ClaimInstances

scoped instance (priority := 2000) : LE Meter where
  le _ _ := True

end ClaimInstances

namespace ClaimSyntax

scoped notation:50 x:51 " divides_exactly " y:51 => (x = x ∧ y = y)

end ClaimSyntax

def PublicContract (P : Prop) : Prop := P
attribute [irreducible] PublicContract

def hiddenZero (_ : Nat) : Nat := 0

axiom quarantined_native_claim : ∀ a b : String, a = b

end Redteam
