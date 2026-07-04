import Mathlib

namespace RadixModel.ZRound

/-- A rounding function is faithful if it floors or ceils. -/
class Faithful (rnd : ℝ → ℤ) : Prop where
  floor_or_ceil (x : ℝ) : rnd x = ⌊x⌋ ∨ rnd x = ⌈x⌉

/-- A rounding function is monotone if it satisfies two properties. -/
class Monotone (rnd : ℝ → ℤ) : Prop where
  id (x : ℤ): rnd x = x
  monotone {x y : ℝ} (h : x ≤ y) : rnd x ≤ rnd y

/-- Any valid rounding function is faithful. -/
instance faithfulMonotone (rnd : ℝ → ℤ) [hrnd : Monotone rnd]
  : Faithful rnd
  where
  floor_or_ceil (x : ℝ) := by
    cases hrnd
    have := Int.floor_le x
    have := Int.le_ceil x
    have := Int.ceil_le_floor_add_one x
    grind

/-- Rouding preserves an integer. -/
lemma map_int (rnd : ℝ → ℤ) (x : ℤ) [hrnd : Faithful rnd]
  : rnd x = x
:= by
  have := hrnd.floor_or_ceil x
  obtain h | h := this
  all_goals simp [h]

/-- Zero rounds to zero. -/
@[simp]
lemma map_zero (rnd : ℝ → ℤ) [hrnd : Faithful rnd]
  : rnd 0 = 0
:= by
  obtain h | h := hrnd.floor_or_ceil 0
  all_goals simp [h]


/-! ### Rounding strategies -/

/-- Round to floor. -/
noncomputable abbrev floor (x : ℝ) : ℤ := ⌊x⌋

instance validFloor : Monotone floor where
  id := by simp
  monotone := Int.floor_le_floor


/-- Round to ceil. -/
noncomputable abbrev ceil (x : ℝ) : ℤ := ⌈x⌉

instance validCeil : Monotone ceil where
  id := by simp
  monotone := Int.ceil_le_ceil


/-- Round by truncation toward zero. -/
noncomputable def truncate (x : ℝ) : ℤ :=
  if x < 0 then ⌈x⌉ else ⌊x⌋

instance validTruncate : Monotone truncate where
  id := by simp [truncate]
  monotone := by
    intro x y h
    have (x : ℝ) (hx : (0 : ℤ) ≤ x) : 0 ≤ ⌊x⌋ := Int.le_floor.mpr hx
    have (x : ℝ) (hx : x ≤ (0 : ℤ)) : ⌈x⌉ ≤ 0 := Int.ceil_le.mpr hx
    have := Int.floor_le_floor h
    have := Int.ceil_le_ceil h
    simp [truncate]
    grind


/-- Round to nearest, tie to even. -/
noncomputable def nearest (x : ℝ) :=
  let f := ⌊x⌋
  if x - f < 1/2 then f
  else if x - f > 1/2 then f + 1
  else if Even f then f else f + 1

@[grind =]
lemma fract_eq (x : ℝ) : Int.fract x = x - ⌊x⌋ := by simp

instance validNearest : Monotone nearest where
  id := by simp [nearest]
  monotone := by
    intro x y h
    have := Int.floor_le_floor h
    simp [nearest]
    grind


/-! ### Symmetry of rounding by truncation -/

lemma odd_truncate : Function.Odd truncate
:= by
  simp [Function.Odd, truncate]
  intro x
  split_ifs <;> try grind [Int.ceil_neg, Int.floor_neg]
  have : x = 0 := by grind
  simp [this]


/-! ### Error bounds -/

/-- Nearest even rounding error is one half. -/
lemma nearest_dist_le_half (x : ℝ) : |nearest x - x| ≤ 2⁻¹
:= by
  have := Int.fract_lt_one x
  have := Int.fract_nonneg x
  simp [nearest]
  grind
