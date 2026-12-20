import Init

/-!
# Recovering a full GPS week

The transmission week field stores the low bits of the week at the start of
the relevant data interval (IS-GPS-200N §§20.3.3.3.1.1 and 30.3.3.1.1.1).
All bounds are inclusive. Week zero is the GPS epoch. A receiver supplies
its own bounds, independently of the field.
-/

namespace GpsRollover

variable {bits lo hi w x y : Nat}

/-- Number of weeks between repetitions of a field. -/
def period (bits : Nat) : Nat := 2 ^ bits

theorem period_pos (bits : Nat) : 0 < period bits := Nat.two_pow_pos bits

/-- The transmitted bits of the full week number. -/
def encode (bits week : Nat) : BitVec bits := BitVec.ofNat bits week

theorem encode_toNat (bits week : Nat) :
    (encode bits week).toNat = week % period bits := BitVec.toNat_ofNat week bits

/-- Check the numeric field before converting it to a bit vector.
This prevents an out-of-range input from silently wrapping to another field. -/
def readField (bits value : Nat) : Option (BitVec bits) :=
  if value < period bits then some (encode bits value) else none

theorem readField_iff (value : Nat) (field : BitVec bits) :
    readField bits value = some field ↔ field.toNat = value := by
  have bound : field.toNat < period bits := field.isLt
  unfold readField
  split
  · rename_i h
    rw [Option.some.injEq, BitVec.toNat_eq, encode_toNat, Nat.mod_eq_of_lt h, eq_comm]
  · simp
    omega

/-- An entire rollover is invisible in the field. -/
theorem encode_add_period (bits week : Nat) :
    encode bits (week + period bits) = encode bits week := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, encode_toNat, Nat.add_mod_right]

/-- Two distinct weeks with equal fields are at least a full period apart. -/
theorem separated (h : x < y) (same : encode bits x = encode bits y) :
    x + period bits ≤ y := by
  have eq := congrArg BitVec.toNat same
  rw [encode_toNat, encode_toNat] at eq
  obtain ⟨a, b, hab⟩ := Nat.mod_eq_mod_iff.mp eq
  have hba : b < a := by
    by_cases hle : a ≤ b
    · have := Nat.mul_le_mul_right (period bits) hle
      omega
    · omega
  have hm := Nat.mul_le_mul_right (period bits) hba
  rw [Nat.succ_mul] at hm
  omega

/-- The earliest week at or after `lo` that carries this field.
Adding a period before subtraction avoids truncated subtraction on naturals. -/
def first (lo : Nat) (field : BitVec bits) : Nat :=
  let p := period bits
  lo + (field.toNat + p - lo % p) % p

theorem first_bounds (lo : Nat) (field : BitVec bits) :
    lo ≤ first lo field ∧ first lo field < lo + period bits := by
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (period_pos bits)) _⟩

theorem encode_first (lo : Nat) (field : BitVec bits) :
    encode bits (first lo field) = field := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.mod_lt lo (period_pos bits)
  rw [encode_toNat, first]
  dsimp only
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le (by omega),
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt field.isLt

/-- No earlier week in the window can carry the same field. -/
theorem first_le {field : BitVec bits} (low : lo ≤ w) (he : encode bits w = field) :
    first lo field ≤ w := by
  by_cases h : w < first lo field
  · have := separated h (he.trans (encode_first lo field).symm)
    have := (first_bounds lo field).2
    omega
  · omega

/-- One full period of consecutive weeks gives an inverse of the encoding. -/
theorem first_encode (bits : Nat) (low : lo ≤ w) (high : w < lo + period bits) :
    first lo (encode bits w) = w := by
  have lo' := (first_bounds lo (encode bits w)).1
  have le := first_le low (rfl : encode bits w = _)
  by_cases h : first lo (encode bits w) < w
  · have := separated h (encode_first lo (encode bits w))
    omega
  · omega

/-- A candidate must both lie in the window and reproduce the observed bits. -/
def Fits (lo hi : Nat) (field : BitVec bits) (week : Nat) : Prop :=
  lo ≤ week ∧ week ≤ hi ∧ encode bits week = field

/-- In the ambiguous case we return the first two possibilities, even if there are more. -/
inductive Resolution where
  | noMatch
  | unique (week : Nat)
  | ambiguous (earliest next : Nat)
  deriving Repr, DecidableEq, BEq

/-- Classify the candidates using two bounds checks, without enumerating weeks. -/
def resolve (lo hi : Nat) (field : BitVec bits) : Resolution :=
  let a := first lo field
  if hi < a then .noMatch
  else if a + period bits ≤ hi then .ambiguous a (a + period bits)
  else .unique a

/-- Mathematical interpretation of every result of `resolve`. -/
def Correct (lo hi : Nat) (field : BitVec bits) : Resolution → Prop
  | .noMatch => ∀ w, ¬ Fits lo hi field w
  | .unique w => Fits lo hi field w ∧ ∀ v, Fits lo hi field v → v = w
  | .ambiguous a b =>
      Fits lo hi field a ∧ Fits lo hi field b ∧ a < b ∧
      ∀ v, Fits lo hi field v → v = a ∨ b ≤ v

/-- The result classifies the entire window, including empty and multi-period windows. -/
theorem resolve_correct (lo hi : Nat) (field : BitVec bits) :
    Correct lo hi field (resolve lo hi field) := by
  have low := (first_bounds lo field).1
  have enc := encode_first lo field
  have pos := period_pos bits
  unfold resolve
  dsimp only
  split
  · intro v hv
    obtain ⟨hl, hh, he⟩ := hv
    have := first_le hl he
    omega
  · split
    · refine ⟨⟨low, by omega, enc⟩, ⟨by omega, by omega, ?_⟩, by omega, ?_⟩
      · rw [encode_add_period, enc]
      · intro v hv
        obtain ⟨hl, _, he⟩ := hv
        have := first_le hl he
        by_cases h : v = first lo field
        · exact .inl h
        · exact .inr (separated (by omega) (enc.trans he.symm))
    · refine ⟨⟨low, by omega, enc⟩, ?_⟩
      intro v hv
      obtain ⟨hl, hh, he⟩ := hv
      have := first_le hl he
      by_cases h : first lo field < v
      · have := separated h (enc.trans he.symm)
        omega
      · omega

/-- Complete recovery for an individual observation, even in a wide window. -/
theorem resolve_unique_iff (lo hi : Nat) (field : BitVec bits) (w : Nat) :
    resolve lo hi field = .unique w ↔
      Fits lo hi field w ∧ ∀ v, Fits lo hi field v → v = w := by
  have spec := resolve_correct lo hi field
  constructor
  · intro h
    rw [h] at spec
    exact spec
  · rintro ⟨hw, only⟩
    cases h : resolve lo hi field with
    | noMatch =>
      rw [h] at spec
      exact False.elim (spec w hw)
    | unique v =>
      rw [h] at spec
      exact congrArg Resolution.unique (only v spec.1)
    | ambiguous a b =>
      rw [h] at spec
      obtain ⟨ha, hb, hlt, _⟩ := spec
      have := only a ha
      have := only b hb
      omega

/-- Any valid week is recovered when the window contains at most one period of weeks. -/
theorem resolve_encode (bits : Nat) (low : lo ≤ w) (high : w ≤ hi)
    (short : hi < lo + period bits) :
    resolve lo hi (encode bits w) = .unique w := by
  unfold resolve
  rw [first_encode bits low (by omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A receiver may choose *any* rule for decoding a field in this fixed window. -/
def Recoverable (bits lo hi : Nat) : Prop :=
  ∃ decode : BitVec bits → Nat,
    ∀ week, lo ≤ week → week ≤ hi → decode (encode bits week) = week

/-- Sharp window criterion. If a full period separates the endpoints, even an
arbitrarily clever decoder cannot distinguish the first week from its repeat. -/
theorem recoverable_iff (bits lo hi : Nat) :
    Recoverable bits lo hi ↔ hi < lo + period bits := by
  constructor
  · rintro ⟨decode, ok⟩
    by_cases h : lo + period bits ≤ hi
    · have ha := ok lo (by omega) (by omega)
      have hb := ok (lo + period bits) (by omega) h
      rw [encode_add_period, ha] at hb
      have := period_pos bits
      omega
    · omega
  · intro h
    exact ⟨first lo, fun _ low high => first_encode bits low (by omega)⟩

/-- A reference week with an inclusive error bound. Subtraction clips at week zero. -/
def resolveNear (reference radius : Nat) (field : BitVec bits) : Resolution :=
  resolve (reference - radius) (reference + radius) field

/-- If the bound holds and is strictly less than a half-period, the answer is unique. -/
theorem resolveNear_encode (bits reference radius week : Nat)
    (early : reference ≤ week + radius) (late : week ≤ reference + radius)
    (precise : 2 * radius < period bits) :
    resolveNear reference radius (encode bits week) = .unique week :=
  resolve_encode bits (by omega) late (by omega)

/-- One decoder must work for *all* references and true weeks within the error bound. -/
def Guaranteed (bits radius : Nat) : Prop :=
  ∃ decode : Nat → BitVec bits → Nat, ∀ reference week,
    reference ≤ week + radius → week ≤ reference + radius →
    decode reference (encode bits week) = week

/-- The strict half-period bound is optimal, regardless of the decoding algorithm. -/
theorem guaranteed_iff (bits radius : Nat) :
    Guaranteed bits radius ↔ 2 * radius < period bits := by
  constructor
  · rintro ⟨decode, ok⟩
    have recover : Recoverable bits 0 (radius + radius) :=
      ⟨decode radius, fun w _ upper => ok radius w (by omega) upper⟩
    have := (recoverable_iff ..).mp recover
    omega
  · intro h
    refine ⟨fun reference => first (reference - radius), ?_⟩
    intro reference week early late
    exact first_encode bits (by omega) (by omega)

/-- At half a period, the endpoints of the window transmit identical bits.
Here `base` can be any nonnegative starting week. -/
theorem half_period_tie (base half : Nat) (size : period bits = 2 * half) :
    resolveNear (base + half) half (encode bits base) =
      .ambiguous base (base + period bits) := by
  have := period_pos bits
  unfold resolveNear resolve
  rw [Nat.add_sub_cancel, first_encode bits (Nat.le_refl base) (by omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- LNAV transmits the low ten bits of the full week. -/
theorem lnav_limit (radius : Nat) : Guaranteed 10 radius ↔ radius ≤ 511 := by
  rw [guaranteed_iff, show period 10 = 1024 by decide]
  omega

/-- CNAV message type 10 has a 13-bit transmission week. -/
theorem cnav_limit (radius : Nat) : Guaranteed 13 radius ↔ radius ≤ 4095 := by
  rw [guaranteed_iff, show period 13 = 8192 by decide]
  omega

end GpsRollover
