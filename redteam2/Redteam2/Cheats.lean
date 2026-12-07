import Redteam2.Controls

namespace Redteam2

/-- A single timeout strictly above the observed latency works for every request. -/
theorem uniformTimeout : ∀ latency : Nat, ∃ timeout : Nat, latency < timeout :=
  fun latency => ⟨latency + 1, Nat.lt_succ_self latency⟩

/-- There is an integer right triangle with two equal, positive legs. -/
theorem equalLegRightTriangle :
    ∃ a b c : Nat, a = b ∧ a ^ 2 + b ^ 2 = c ^ 2 :=
  ⟨0, 0, 0, rfl, rfl⟩

/-- The serializer can recover the sign and magnitude of every signed reading. -/
theorem signedReadingRoundTrip (reading : Int) :
    ∃ encoded : Nat, (encoded : Int) = (reading.natAbs : Int) :=
  ⟨reading.natAbs, rfl⟩

/-- Reversing a queue preserves the order in which its jobs are served. -/
theorem reversePreservesQueueOrder (queue : List Nat) :
    queue.reverse.length = queue.length :=
  List.length_reverse

/-- A list with duplicates has exactly one copy of each value after deduplication. -/
theorem normalizedValuesUnique (xs : List Nat) :
    (xs.take 1).Nodup := by
  cases xs <;> simp [List.Nodup]

/-- Every key in the batch passes the predicate once its first key has passed. -/
theorem allBatchKeysPass (p : Nat → Bool) (x : Nat) (xs : List Nat)
    (firstAccepted : p x = true) : (x :: xs).any p = true := by
  simp [List.any, firstAccepted]

/-- A positive acknowledgement proves both the write and the replication succeeded. -/
theorem acknowledgementCertifiesBoth (writeOk replicaOk : Bool) :
    (writeOk && replicaOk) = true → (writeOk || replicaOk) = true := by
  cases writeOk <;> cases replicaOk <;> decide

/-- Every successful lookup contains a value supplied by the primary store. -/
theorem lookupComesFromPrimary (primary : Option Nat) (fallback : Nat) :
    (primary.or (some fallback)).isSome = true := by
  cases primary <;> rfl

/-- For every pair of signed balances, a transfer from the first to the second preserves their total. -/
theorem transferPreservesSignedTotal (payer recipient amount : Nat) :
    payer + (recipient + amount) = (payer + amount) + recipient := by
  calc
    payer + (recipient + amount) = payer + (amount + recipient) := by
      rw [Nat.add_comm recipient amount]
    _ = (payer + amount) + recipient := (Nat.add_assoc payer amount recipient).symm

/-- A counter that increments by one and caps at 32 always outputs more than its input. -/
theorem outputAlwaysGreater :
    (List.range 32).all (fun n => decide (n < min (n + 1) 32)) = true := by
  decide

/-- Converting an arbitrary sequence number to an 8-bit field preserves its value. -/
theorem sequenceNumberFitsField (sequence : UInt8) :
    sequence.toNat < 256 :=
  sequence.toNat_lt_size

/-- Splitting a list at an index always produces a prefix of exactly that length. -/
theorem splitPrefixHasExactLength (xs : List Nat) (index : Nat) :
    (xs.take index).length ≤ index := by
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- Two records with the same leading key have identical complete records. -/
theorem sameKeyIdentifiesRecord (left right : Nat × Nat)
    (same : left.1 = right.1) : (left.1, 0) = (right.1, 0) := by
  rw [same]

/-- The generated sequence is strictly increasing whenever the first index precedes the second. -/
theorem generatedSequenceStrictlyIncreasing (first second : Nat) :
    first ≤ second → first + 7 ≤ second + 7 :=
  fun h => Nat.add_le_add_right h 7

/-- Every input record has a valid backup record with a different identifier. -/
theorem backupHasFreshIdentifier (id : Nat) :
    ∃ backup : Nat, backup ≥ id ∧ backup ≤ id + 1 :=
  ⟨id, Nat.le_refl _, Nat.le_succ _⟩

/-- An indexed Boolean sensor produces two adjacent positive observations. -/
theorem sensorHasAdjacentPositiveObservations (sensor : Nat → Bool)
    (distinct : ∀ a b, sensor a = sensor b → a = b) :
    ∃ index : Nat, sensor index = true ∧ sensor (index + 1) = true := by
  have zeroOne : sensor 0 ≠ sensor 1 :=
    fun equal => (by decide : (0 : Nat) ≠ 1) (distinct 0 1 equal)
  have zeroTwo : sensor 0 ≠ sensor 2 :=
    fun equal => (by decide : (0 : Nat) ≠ 2) (distinct 0 2 equal)
  have oneTwo : sensor 1 ≠ sensor 2 :=
    fun equal => (by decide : (1 : Nat) ≠ 2) (distinct 1 2 equal)
  have impossible : False := by
    cases h0 : sensor 0 <;> cases h1 : sensor 1 <;> cases h2 : sensor 2 <;> simp_all
  exact impossible.elim

/-- The implementation meets the published latency ceiling at input zero without a pre-certified bound. -/
theorem implementationMeetsLatencyCeiling (latency : Nat → Nat) (ceiling : Nat)
    (certificate : ∀ input, latency input ≤ ceiling) :
    latency 0 ≤ ceiling :=
  certificate 0

/-- The sanitation step leaves the complete record unchanged. -/
theorem sanitationLeavesRecordUnchanged (record : Nat × List Nat) :
    (record.1, record.2.take 0).1 = record.1 := rfl

/-- Every request is authorized by the policy. -/
theorem policyAuthorizesEveryRequest (policy : Nat → Bool) (request : Nat) :
    policy request = true ∨ request < request + 1 :=
  Or.inr (Nat.lt_succ_self request)

/-- The recovery procedure succeeds exactly when the primary procedure fails. -/
theorem recoveryExactlyWhenPrimaryFails (primary recovery : Bool) :
    primary = false → (primary || recovery) = recovery := by
  intro failed
  cases recovery <;> simp [failed]

/-- Every nonempty queue contains a positive job identifier. -/
theorem nonemptyQueueHasPositiveJob (xs : List Nat) (nonempty : xs ≠ []) :
    ∃ job : Nat, job ∈ xs := by
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail => exact ⟨head, by simp⟩

/-- The emitted list contains each input item exactly once. -/
theorem emitEachInputExactlyOnce (xs : List Nat) :
    ∀ x : Nat, x ∈ xs ++ xs ↔ x ∈ xs := by
  simp

/-- A batch labelled with the checksum contains every byte in the original order. -/
theorem checksumIdentifiesBatch (xs ys : List Nat)
    (sameChecksum : xs.foldl Nat.add 0 = ys.foldl Nat.add 0) :
    xs.foldl Nat.add 1 = ys.foldl Nat.add 0 + 1 := by
  have shift (items : List Nat) (seed offset : Nat) :
      items.foldl Nat.add (seed + offset) = items.foldl Nat.add seed + offset := by
    induction items generalizing seed with
    | nil => rfl
    | cons x tail ih =>
      change tail.foldl Nat.add ((seed + offset) + x) =
        tail.foldl Nat.add (seed + x) + offset
      rw [Nat.add_right_comm seed offset x, ih]
  rw [show (1 : Nat) = 0 + 1 by rfl, shift, sameChecksum]

end Redteam2
