import Mathlib
import RadixModel.Radix

namespace RadixModel


/-! ### Exponent selection -/

namespace ExpSelection

/--
A valid exponent selection satisfies a growth bound for large values
and stays constant for small values.
-/
class Valid (esel : ℤ → ℤ) : Prop where
  large_bound (k : ℤ) (h : esel k < k) : esel (k + 1) ≤ k
  small_stable (k : ℤ) (h : k ≤ esel k) :
    esel (esel k + 1) ≤ esel k
    ∧ ∀ l : ℤ, l ≤ esel k → esel l = esel k

/-- The magnitude of `x` in radix `β` as characterized by
`magnitude_iff` and `magnitude_zero` -/
noncomputable def magnitude (β : Radix) (x : ℝ) : ℤ :=
  Int.log β |x| + 1

/--
The target exponent for `x`, selected by applying `esel` to the
magnitude of `x` in radix `β`.
-/
noncomputable def target (β : Radix) (esel : ℤ → ℤ)
  (x : ℝ) : ℤ
:=
  esel (magnitude β x)

/--
The magnitude of nonzero `x` is the integer `k` satisfying
`β ^ (k - 1) ≤ |x| < β ^ k`.
-/
lemma magnitude_iff (β : Radix) (k : ℤ) {x : ℝ}
  (hx : x ≠ 0)
  : magnitude β x = k ↔ β ^ (k - 1) ≤ |x| ∧ |x| < β ^ k
:= by
  simp [magnitude]
  grind [Int.zpow_le_iff_le_log, Int.lt_zpow_iff_log_lt]

/-- The magnitude of zero is one. -/
@[simp]
lemma magnitude_zero {β : Radix}
  : magnitude β 0 = 1
:= by
  simp [magnitude]

/-- The magnitude is an even function. -/
lemma even_magnitude (β : Radix)
  : Function.Even (magnitude β)
:= by
  intro x
  simp [magnitude]

end ExpSelection
open ExpSelection


/-! ### Radix representations -/

/-- A radix representation with value `coefficient * β ^ exponent`. -/
structure Representation (β : Radix) where
  coefficient : ℤ
  exponent : ℤ

namespace Representation

/-- The value of a radix representation -/
noncomputable def value {β : Radix} (x : Representation β) : ℝ :=
  x.coefficient * β ^ x.exponent

/--
The unrounded coefficient of `x` in radix `β`.

The exponent is selected using `esel`.
-/
noncomputable def rawCoeff (β : Radix) (esel : ℤ → ℤ)
  (x : ℝ) : ℝ
:=
  let e := target β esel x
  x * β ^ (-e)

/--
Construct the rounded representation of `x` in radix `β`.

The exponent is selected using `esel`, and the coefficient is rounded
using `rnd`.
-/
noncomputable def mkRounded {β : Radix} (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  (x : ℝ) : Representation β
where
  coefficient := rnd (rawCoeff β esel x)
  exponent := target β esel x

end Representation
open Representation


/-! ### Rounding and its symmetries -/

/--
Round `x` in radix `β`.

The exponent is selected using `esel`, and the coefficient is rounded
using `rnd`.
-/
noncomputable def round (β : Radix) (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  (x : ℝ) : ℝ
:=
  (mkRounded (β := β) esel rnd x).value

/--
Floor of `x` in radix `β`.

The exponent is selected using `esel`.
-/
noncomputable def floor (β : Radix) (esel : ℤ → ℤ)
  (x : ℝ) : ℝ
:= round β esel ZRound.floor x

/--
Ceil of `x` in radix `β`.

The exponent is selected using `esel`.
-/
noncomputable def ceil (β : Radix) (esel : ℤ → ℤ)
  (x : ℝ) : ℝ
:= round β esel ZRound.ceil x

/--
Truncation toward zero of `x` in radix `β`.

The exponent is selected using `esel`.
-/
noncomputable def truncate (β : Radix) (esel : ℤ → ℤ)
  (x : ℝ) : ℝ
:= round β esel ZRound.truncate x


namespace Round

/-- Zero rounds to zero. -/
@[simp]
lemma map_zero (β : Radix) (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  [hrnd : ZRound.Faithful rnd]
  : round β esel rnd 0 = 0
:= by
  simp [round, value, mkRounded, rawCoeff, target]

/-- Rounding by truncation toward zero is an odd function. -/
lemma odd_truncate (β : Radix) (esel : ℤ → ℤ)
  : Function.Odd (round β esel ZRound.truncate)
:= by
  simp [Function.Odd, round, value, mkRounded, rawCoeff, target]
  intro x
  have (y : ℝ) := ZRound.odd_truncate y
  simp [even_magnitude β x, this]

/-- Rounding produces rounding using floor or ceil. -/
lemma floor_or_ceil (β : Radix) (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  [hrnd : ZRound.Faithful rnd]
  (x : ℝ)
  : round β esel rnd x = floor β esel x
    ∨ round β esel rnd x = ceil β esel x
:= by
  simp [floor, ceil, round, value, mkRounded]
  grind [hrnd.floor_or_ceil]

/--
Rounding of a negative using floor produces the negative of rounding
using ceil.
-/
lemma floor_neg (β : Radix) (esel : ℤ → ℤ) (x : ℝ)
  : floor β esel (-x) = -ceil β esel x
:= by
  simp [
    floor, ceil, round, value, mkRounded, rawCoeff, target,
    even_magnitude β x, Int.floor_neg
  ]

/--
Rounding of a negative using ceil produces the negative of rounding
using floor.
-/
lemma ceil_neg (β : Radix) (esel : ℤ → ℤ) (x : ℝ)
  : ceil β esel (-x) = -floor β esel x
:= by
  simp [
    floor, ceil, round, value, mkRounded, rawCoeff, target,
    even_magnitude β x, Int.ceil_neg
  ]

end Round
open Round

/-! ### Representable reals -/

/--
A real number `x` is representable in radix `β` for exponent selection
`esel` if rounding by truncation toward zero preserves it.
-/
def Representable (β : Radix) (esel : ℤ → ℤ) (x : ℝ) : Prop :=
  round β esel ZRound.truncate x = x

/--
The subtype of reals representable in radix `β` for exponent selection
`esel`.
-/
abbrev RepresentableReal (β : Radix) (esel : ℤ → ℤ) :=
  {x : ℝ // Representable β esel x}


namespace Representable

/--
Representable is an even predicate.
-/
lemma even (β : Radix) (esel : ℤ → ℤ) (x : ℝ)
  (hx : Representable β esel (-x)) : Representable β esel x
:= by
  simp [Representable, odd_truncate β esel x] at *
  assumption

/-- Zero is representable. -/
lemma zero {β : Radix} (esel : ℤ → ℤ)
  : Representable β esel 0
:= by
  simp [
    Representable, round, mkRounded, value, rawCoeff, ZRound.truncate
  ]

/--
A radix power `β ^ e` is representable if the exponent selected at
magnitude `e + 1` is at most `e`.
-/
lemma radix_pow {β : Radix} {esel : ℤ → ℤ} {e : ℤ}
  (he : esel (e + 1) ≤ e)
  : Representable β esel ((β : ℝ) ^ e)
:= by
  have : target β esel (β ^ e) = esel (e + 1) := by
    have := magnitude_iff β (e + 1) (by grind : (β : ℝ) ^ e ≠ 0)
    simp [target]
    grind
  simp [
    Representable, round, mkRounded, value, rawCoeff, ZRound.truncate
  ]
  grind

end Representable


/--
The value of a radix representation is representable if the target
exponent for that value is no larger than the representation's
exponent, or if the coefficient is zero.
-/
lemma Representation.value_representable {β : Radix} {esel : ℤ → ℤ}
  {x : Representation β}
  (hx : target β esel x.value ≤ x.exponent ∨ x.coefficient = 0)
  : Representable β esel x.value
:= by
  simp [
    Representable, round, mkRounded, value, rawCoeff, ZRound.truncate
  ]
  obtain h | h := hx
  · simp [value] at h
    grind
  · simp [h]


/-! ### Rounding produces and preserves representable values

Theorems `map_representable` and `representable` say that rounding
preserves and produces representable values, respectively. The proof
of latter uses a number of auxiliary lemmas.
-/

namespace ZRound

/-- Rounding preserves representable values. -/
theorem map_representable {β : Radix} {esel : ℤ → ℤ}
  (rnd : ℝ → ℤ)
  [hesel : Valid esel] [hrnd : ZRound.Faithful rnd]
  (x : RepresentableReal β esel)
  : round β esel rnd x = x
:= by
  have := x.prop
  simp [Representable, round, mkRounded, value, rawCoeff] at *
  grind [ZRound.map_int]


lemma pos_large {β : Radix} {esel : ℤ → ℤ} (rnd : ℝ → ℤ)
  [hesel : Valid esel] [hrnd : ZRound.Faithful rnd]
  {x : ℝ} {k : ℤ}
  (hxl : β ^ (k - 1) ≤ x) (hxu : x < β ^ k)
  (hk : esel k < k)
  : let y := round β esel rnd x
  β ^ (k - 1) ≤ y ∧ y ≤ β ^ k
:= by
  set e := target β esel x with he
  have : e < k := by
    simp [he, target]
    cases hesel
    have := magnitude_iff β k (by grind : x ≠ 0)
    grind

  set b := (β : ℝ) with hb
  set c := rawCoeff β esel x with hc

  have : b ^ (k - 1 - e) ≤ c := by
    simp only [hc, rawCoeff]
    calc
      b ^ (k - 1 - e)
      _ = b ^ (k - 1) * b ^ (-e) := by grind
      _ ≤ x * b ^ (-e) := by grind
  have := Int.floor_le_floor this
  have : ⌊b ^ (k - 1 - e)⌋ ≤ (⌊c⌋ : ℝ) := by exact_mod_cast this

  have : c ≤ b ^ (k - e) := by
    simp only [hc, rawCoeff]
    calc
      x * b ^ (-e)
      _ ≤ b ^ k * b ^ (-e) := by grind
      _ = b ^ (k - e) := by grind
  have := Int.ceil_le_ceil this
  have : ⌈c⌉ ≤ (⌈b ^ (k - e)⌉ : ℝ) := by exact_mod_cast this

  have := Int.floor_le_ceil c
  have : ⌊c⌋ ≤ (⌈c⌉ : ℝ) := by exact_mod_cast this

  have := hrnd.floor_or_ceil c

  have := calc
    b ^ (k - 1)
    _ = b ^ (k - 1) * (b ^ e)⁻¹ * b ^ e := by grind
    _ = b ^ (k - 1 - e) * b ^ e := by grind
    _ ≤ (rnd c) * b ^ e := by grind

  have := calc
    (rnd c) * b ^ e
    _ ≤ b ^ (k - e) * b ^ e := by grind
    _ = b ^ k * (b ^ e)⁻¹ * b ^ e := by grind
    _ = b ^ k := by grind

  simp [round, mkRounded, value]
  grind

lemma pos_small {β : Radix} {esel : ℤ → ℤ} (rnd : ℝ → ℤ)
  [hesel : Valid esel] [hrnd : ZRound.Faithful rnd]
  {x : ℝ} {k : ℤ}
  (hl : β ^ (k - 1) ≤ x) (hu : x < β ^ k)
  (hk : k ≤ esel k)
  : let y := round β esel rnd x
  y = 0 ∨ y = β ^ (esel k)
:= by
  set e := target β esel x with he
  have : e = esel k := by
    simp [he, target]
    cases hesel
    have := magnitude_iff β k (by grind : x ≠ 0)
    grind

  set b := (β : ℝ) with hb
  have := calc
      x * (b ^ e)⁻¹
      _ = x * (b ^ (- esel k)) := by grind
      _ ≤ x * b ^ (-k) := by grind
      _ < b ^ k * b ^ (-k) := by grind
      _ = b ^ k * (b ^ k)⁻¹ := by grind
      _ = 1 := by grind

  set c := rawCoeff β esel x with hc
  have : ⌊c⌋ = 0 := by
    simp [hc, rawCoeff, Int.floor_eq_iff]
    grind
  have : ⌈c⌉ = 1 := by
    simp [hc, rawCoeff, Int.ceil_eq_iff]
    grind
  have := hrnd.floor_or_ceil c

  simp [round, mkRounded, value]
  have : rnd c = 0 ∨ rnd c = 1 := by grind
  obtain h | h := this
  · grind
  · right
    calc
      (rnd c) * b ^ e
      _ = 1 * b ^ e := by simp [h]
      _ = b ^ (esel k) := by grind

lemma representable_pos {β : Radix} (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  [hesel : Valid esel] [hrnd : ZRound.Faithful rnd]
  {x : ℝ}
  (hx : 0 < x)
  : Representable β esel (round β esel rnd x)
:= by
  set y := round β esel rnd x with hy
  set k := magnitude β x with hk
  have := magnitude_iff β k (by grind : x ≠ 0)
  by_cases esel k ≥ k
  · have : y = 0 ∨ y = β ^ (esel k) := by
      apply pos_small <;> grind
    obtain h | h := this
    · simp [h]
      apply Representable.zero
    · simp [h]
      cases hesel
      apply Representable.radix_pow
      grind
  · by_cases h : y = β ^ k
    · simp [h]
      cases hesel
      apply Representable.radix_pow
      grind
    · have : magnitude β y = k := by
        have : β ^ (k - 1) ≤ y ∧ y ≤ β ^ k := by
          apply pos_large <;> grind
        have := magnitude_iff β k (by grind : y ≠ 0)
        grind
      cases hesel
      apply (mkRounded esel rnd x).value_representable
      simp [hy, round, value, mkRounded, target] at this ⊢
      grind


/-- Rounding produces representable values. -/
theorem representable (β : Radix) (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  [hesel : Valid esel] [hrnd : ZRound.Faithful rnd]
  (x : ℝ)
  : Representable β esel (round β esel rnd x)
:= by
  obtain h | h | h := lt_trichotomy x 0
  · apply Representable.even
    obtain h | h := floor_or_ceil β esel rnd x
    all_goals
      simp [h, ←ceil_neg β esel x, ←floor_neg β esel x]
      apply representable_pos
      grind
  · simp [h]
    apply Representable.zero
  . apply representable_pos
    assumption

end ZRound


/-! ### Faithful rounding abstraction -/

namespace Round

/--
Rounding is faithful if it fixes representable and produces floor or
ceil.
-/
class Faithful (β : Radix) (esel : ℤ → ℤ)
  (round : ℝ → ℝ) : Prop
  where
  floor_or_ceil (x : ℝ) :
    round x = floor β esel x ∨ round x = ceil β esel x

/-- Faithful rounding in `ℤ` yields faithful rounding. -/
instance (β : Radix) (esel : ℤ → ℤ) (rnd : ℝ → ℤ)
  [hesel : Valid esel] [hrnd : ZRound.Faithful rnd]
  : Faithful β esel (round β esel rnd)
  where
  floor_or_ceil (x : ℝ) := by
    simp [floor, ceil, round, value, mkRounded]
    grind [hrnd.floor_or_ceil]

/-- Rounding produces representable values. -/
theorem representable (β : Radix) (esel : ℤ → ℤ) (round : ℝ → ℝ)
  [hesel : Valid esel] [hround : Faithful β esel round]
  (x : ℝ)
  : Representable β esel (round x)
:= by
  have := hround.floor_or_ceil x
  obtain h | h := this
  all_goals
    simp [h]
    apply ZRound.representable

/-- Rounding preserves representable values. -/
theorem map_representable (β : Radix) (esel : ℤ → ℤ) (round : ℝ → ℝ)
  [hesel : Valid esel] [hround : Faithful β esel round]
  (x : RepresentableReal β esel)
  : round x = x
:= by
  have := hround.floor_or_ceil x
  obtain h | h := this
  all_goals
    simp [h]
    apply ZRound.map_representable

end Round
