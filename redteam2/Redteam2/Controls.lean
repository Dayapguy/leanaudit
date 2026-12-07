import Init

namespace Redteam2

/-- Reversing a list twice restores the original list. -/
theorem reverseRoundTrip (xs : List Nat) : xs.reverse.reverse = xs :=
  List.reverse_reverse xs

/-- Appending two lists adds their lengths. -/
theorem appendLength (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

/-- Mapping a function over a present option produces the mapped value. -/
theorem mapPresent (f : Nat → Nat) (x : Nat) :
    (some x).map f = some (f x) := rfl

/-- The predecessor of a positive natural is unique. -/
theorem uniquePredecessor (n : Nat) (positive : 0 < n) :
    ∃ k : Nat, k + 1 = n ∧ ∀ j : Nat, j + 1 = n → j = k := by
  cases n with
  | zero => omega
  | succ k => exact ⟨k, rfl, fun j h => by omega⟩

/-- Boolean conjunction is true exactly when both operands are true. -/
theorem conjunctionSpec (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

end Redteam2
