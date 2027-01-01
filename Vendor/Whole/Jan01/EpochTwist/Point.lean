import Vendor.Whole.Dec25.CongruentNumbers.Triangle

/-!
# The Schwarzschild epoch over `ℚ(√21)` and its twist by `21`

Mined from OpenAI's release of 31 December 2026, paper XV ("Leading terms and arithmetic volumes for abelian varieties"),
§5 and §5.1. There, the curve `E : y² = x³ − x`, which is the tree's Schwarzschild epoch
(`Vendor/Whole/Dec22/HartnollAdelic/SchwarzschildSupersingular.lean`), has rank `0` over `ℚ` and gains the point
`P = (4/3, 2√21/9)` over `K = ℚ(√21)`. Under `(x, y) ↦ (21x, 21√21 y)` it becomes `P₂₁ = (28, 98)` on the twist
`E₂₁ : y² = x³ − 21²x`, whose legs `(x² − 21²)/y = 7/2`, `42x/y = 12` and hypotenuse `(x² + 21²)/y = 25/2` make a right
triangle of area `21`.

Proved here, all by exact arithmetic:
* `point_on_twist`, `isCongruent_twentyOne`: `(28, 98)` lies on `y² = x³ − 441x`, so `21` is congruent, through the tree's
  `RH.CongruentNumber.isCongruent_of_eq`, from the explicit point (the tree already had `21` congruent from `21 ≡ 5 mod 8`,
  `isCongruent_of_mod_eight`, with no point);
* `triangle_twentyOne`: the triangle `(7/2, 12, 25/2)`, area `21`, with its sides read off the point (`legs_from_point`);
* `point_on_epoch`, `epoch_to_twist`: `(4/3, 2√21/9)` lies on the Schwarzschild epoch over `ℝ`, and the twisting map sends it
  to `(28, 98)`;
* `double_twist`: on `E₂₁` the tangent at `P₂₁` has slope `39/4` and `x(2P₂₁) = (25/4)²`, the square of half the hypotenuse;
* `sum_twist`: `(−3, 36) + (−21, 0) = (28, −98) = −P₂₁` on `E₂₁`, so `P₂₁ = −(−3, 36) + (−21, 0)` (Cremona's generator of
  `14112x1` and a point of order two), by Mathlib's chord formulas.

What it teaches: base change to `ℚ(√21)` turns the congruent-number point of the twist into a new point of the Schwarzschild
epoch itself, so the rank one of the twist is the rank one of the epoch over the field. Doubling lands on a square,
`x(2P₂₁) = ((x² + n²)/2y)²`, the square of half the hypotenuse: the doubled point remembers the triangle.

Not proved here: that `P₂₁` generates `E₂₁(ℚ)` modulo torsion and that the rank is exactly `1` (XV's 2-descent and height
bound), the regulator, and anything over `K` beyond the coordinates.
-/

set_option autoImplicit false

namespace RH.EpochTwist

open RH.CongruentNumber WeierstrassCurve

/-- **`(28, 98)` lies on `y² = x³ − 21²x`.** -/
theorem point_on_twist : (98 : ℚ) ^ 2 = 28 ^ 3 - 21 ^ 2 * 28 := by norm_num

/-- **`21` is congruent, from the point `(28, 98)`.** -/
theorem isCongruent_twentyOne : IsCongruent 21 :=
  isCongruent_of_eq (by norm_num) (by norm_num) point_on_twist

/-- The sides read off `(x, y) = (28, 98)` with `n = 21`: `(x² − n²)/y = 7/2`, `2nx/y = 12`, `(x² + n²)/y = 25/2`. -/
theorem legs_from_point :
    ((28 : ℚ) ^ 2 - 21 ^ 2) / 98 = 7 / 2 ∧ (2 * 21 * 28 : ℚ) / 98 = 12 ∧ ((28 : ℚ) ^ 2 + 21 ^ 2) / 98 = 25 / 2 := by
  norm_num

/-- **The right triangle `(7/2, 12, 25/2)` has area `21`.** -/
theorem triangle_twentyOne :
    (7 / 2 : ℚ) ^ 2 + 12 ^ 2 = (25 / 2) ^ 2 ∧ (7 / 2 : ℚ) * 12 / 2 = 21 := by
  norm_num

/-- **`(4/3, 2√21/9)` lies on the Schwarzschild epoch `y² = x³ − x`.** -/
theorem point_on_epoch : (2 * √21 / 9 : ℝ) ^ 2 = (4 / 3) ^ 3 - 4 / 3 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The twist `(x, y) ↦ (21x, 21√21 y)` sends `(4/3, 2√21/9)` to `(28, 98)`.** -/
theorem epoch_to_twist : (21 * (4 / 3) : ℝ) = 28 ∧ (21 * √21 * (2 * √21 / 9) : ℝ) = 98 := by
  have h : √21 * √21 = (21 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨by norm_num, ?_⟩
  linear_combination (42 / 9 : ℝ) * h

/-- **Doubling `P₂₁ = (28, 98)` on `E₂₁`**: the tangent slope is `39/4` and `x(2P₂₁) = (25/4)²`. -/
theorem double_twist :
    (curve 21).toAffine.slope 28 28 98 98 = 39 / 4 ∧
      (curve 21).toAffine.addX 28 28 ((curve 21).toAffine.slope 28 28 98 98) = (25 / 4) ^ 2 := by
  have hs : (curve 21).toAffine.slope 28 28 98 98 = 39 / 4 := by
    rw [Affine.slope_of_Y_ne rfl (by simp [curve]; norm_num)]
    simp [curve]
    norm_num
  refine ⟨hs, ?_⟩
  rw [hs]
  simp [curve]
  norm_num

/-- **`(−3, 36) + (−21, 0) = (28, −98)` on `E₂₁`**, by the chord: slope `2`, so `P₂₁ = −(−3, 36) + (−21, 0)`. -/
theorem sum_twist :
    (curve 21).toAffine.slope (-3) (-21) 36 0 = 2 ∧
      (curve 21).toAffine.addX (-3) (-21) ((curve 21).toAffine.slope (-3) (-21) 36 0) = 28 ∧
      (curve 21).toAffine.addY (-3) (-21) 36 ((curve 21).toAffine.slope (-3) (-21) 36 0) = -98 := by
  have hs : (curve 21).toAffine.slope (-3) (-21) 36 0 = 2 := by
    rw [Affine.slope_of_X_ne (by norm_num)]
    norm_num
  refine ⟨hs, ?_, ?_⟩
  · rw [hs]; simp [curve]; norm_num
  · rw [hs]; simp [Affine.addY, curve]; norm_num

/-- Both summands lie on `E₂₁`: `36² = (−3)³ − 441·(−3)` and `0 = (−21)³ − 441·(−21)`. -/
theorem summands_on_twist :
    (36 : ℚ) ^ 2 = (-3) ^ 3 - 21 ^ 2 * (-3) ∧ (0 : ℚ) ^ 2 = (-21) ^ 3 - 21 ^ 2 * (-21) := by
  norm_num

end RH.EpochTwist

#print axioms RH.EpochTwist.isCongruent_twentyOne
#print axioms RH.EpochTwist.triangle_twentyOne
#print axioms RH.EpochTwist.legs_from_point
#print axioms RH.EpochTwist.point_on_epoch
#print axioms RH.EpochTwist.epoch_to_twist
#print axioms RH.EpochTwist.double_twist
#print axioms RH.EpochTwist.sum_twist
#print axioms RH.EpochTwist.summands_on_twist
