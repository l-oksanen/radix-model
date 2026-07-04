import Mathlib
import RadixModel.Core

namespace RadixModel

/-- Exponent function matching to the finite fragment of IEEE-754. -/
def eselFlt (emin prec e : ℤ) := max (e - prec) emin

instance validEselFlt (emin prec : ℤ)
  (hprec : 0 < prec)
  : ExpSelection.Valid (eselFlt emin prec)
:= by
  constructor
  all_goals
    intros
    simp [eselFlt] at *
    grind


/-
The basic rounding function of FLoPS is

```
noncomputable def round_fp_ne0 (rnd : ℤ → ℝ → ℤ) (x : ℝ) : float 2 :=
  let exp := @fexp_real' format x;
  let m := rnd exp (@scaled_mantissa format x);
  ...
```

where `fexp_real'` corresponds to `target 2 eselFlt` and
`scaled_mantissa` to `rawCoeff 2 eselFlt`.

The most interesting `rnd` is

```
noncomputable def rne_abs (x : ℝ) : float 2 :=
  @round_fp format (round_choice_abs (@to_even' format)) x
```

`round_fp` is `round_fp_ne0` together with handling of zero and

```
noncomputable def round_choice_abs (choice : ℤ → ℤ → ℤ) [ValidChoice choice] (e : ℤ) (x : ℝ)  :=
  if Int.fract x = 2⁻¹ then (if 0 < x then 1 else -1) * choice e ⌊|x|⌋ else round x

def round (x : α) : ℤ :=
  if 2 * fract x < 1 then ⌊x⌋ else ⌈x⌉

-- z is the absolute value, not a signed one
def to_even' (e z : ℤ) : ℤ :=
-- consider m = -0.5 and z = -1!!!
  if format.precision = 1 then
    if (Even (e + format.bias + 1) ∧ z ≠ 0) then z+1 else z
  else
  if ¬Even z then z+1 else z
```

This the usual "nearest, tie to even" apart from the case that
precision is 1.
-/

namespace Prec1

def β : Radix := ⟨2, by norm_num⟩

def to_even' (bias e z : ℤ) : ℤ :=
  if (Even (e + bias + 1) ∧ z ≠ 0) then z+1 else z

noncomputable def nearest (emin bias : ℤ)
  (x : ℝ) : ℝ
:=
  let esel := eselFlt emin 1
  let e := ExpSelection.target β esel x
  let rc := Representation.rawCoeff β esel x
  let f := ⌊rc⌋
  let c := if rc - f < 1/2 then f
    else if rc - f > 1/2 then f + 1
    else (if 0 < x then 1 else -1) * to_even' bias e ⌊|rc|⌋
  (Representation.mk (β := β) c e).value

instance (emin bias : ℤ)
  : Round.Faithful β (eselFlt emin 1) (nearest emin bias)
  where
  floor_or_ceil (x : ℝ) := by
    simp [nearest, Representation.rawCoeff, floor, ceil, round, ZRound.floor, ZRound.ceil, Representation.mkRounded, Representation.value, to_even']
    set e := ExpSelection.target β (eselFlt emin 1) x with he
    set b := (β : ℝ)
    split_ifs
    all_goals try grind
    all_goals try (
      have : Int.fract (x * (b ^ e)⁻¹) ≠ 0 := by grind
      have := (Int.ceil_eq_floor_add_one_iff_notMem (x * (b ^ e)⁻¹)).mpr  ((Int.fract_ne_zero_iff).mp this)
      simp [this]
    )
    · have : |x| = x := by grind
      grind
    · have : |x| = -x := by grind
      simp [this, Int.floor_neg]
      rify at *
      grind
    · have : |x| = -x := by grind
      simp [this, Int.floor_neg]
      rify at *
      grind
