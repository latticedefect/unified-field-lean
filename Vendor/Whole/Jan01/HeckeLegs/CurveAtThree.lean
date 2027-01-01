import Mathlib

/-!
# OpenAI's curve at its exceptional prime 3 is supersingular, and its Frobenius has order 12

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper I (*The arithmetic tensor curve
and the zeros of Euler products*), Example 24.4: at `p = 3` they take `E : y² = x³ − x + 1`, count seven points over
`𝔽₃`, so `tr A₃ = −√3` and `tr A₃² = 1`, and the two factors `(1 − √3 u + u²)(1 − u² + u⁴)`.

Proved here, with no hypothesis:

* **`affine_count`**: `y² = x³ − x + 1` has six solutions in `𝔽₃²`, so seven points with the one at infinity, and
  `a₃ = 3 + 1 − 7 = −3` (**`a_three`**).
* **`supersingular_three`**: `a₃ ≡ 0 mod 3`: the curve is supersingular at 3, so its reduction is a vertex of the network at 3 (that `a_p ≡ 0` is supersingularity is the standard criterion, not proved here).
* **`frob_root`**, **`frob_six`**, **`frob_twelve`**: the Frobenius root `α = (−3 + i√3)/2` of `X² + 3X + 3` has
  `α⁶ = −27` and `α¹² = 3⁶`: normalised, Frobenius has finite order 12.
* **`normalised_traces`**: `tr A = −3/√3 = −√3` and `tr A² = (tr A)² − 2 = 1`, as in OpenAI's example.
* **`second_factor`**: `(1 − u² + u⁴)(1 + u²) = 1 + u⁶`: the second factor's roots are twelfth roots of unity.

**What it teaches.** The prime that OpenAI's elliptic marking leaves out, where they fill in the matrix by hand, is a
supersingular prime of that curve, a point of the tree's network at 3. There the normalised Frobenius is a rotation of
order 12 and not a generic angle.

**Not proved here.** That `E` has no complex multiplication (they cite its `j`-invariant); the connection to their
return law at the exceptional prime, which they leave open.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeLegs

open Complex

/-- **Six affine points over `𝔽₃`.** -/
theorem affine_count :
    ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun p => p.2 ^ 2 = p.1 ^ 3 - p.1 + 1).card = 6 := by
  decide

/-- **`a₃ = −3`.** -/
theorem a_three : (3 + 1 : ℤ) - ((((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
    fun p => p.2 ^ 2 = p.1 ^ 3 - p.1 + 1).card : ℤ) + 1) = -3 := by
  rw [affine_count]; norm_num

/-- **Supersingular at 3**: `a₃ ≡ 0 mod 3`. -/
theorem supersingular_three : ((-3 : ℤ) : ZMod 3) = 0 := by decide

/-- The Frobenius root. -/
def frob : ℂ := (-3 + Real.sqrt 3 * I) / 2

/-- **`α² + 3α + 3 = 0`**: the Hecke polynomial `X² − a₃X + 3`. -/
theorem frob_root : frob ^ 2 + 3 * frob + 3 = 0 := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold frob
  linear_combination (I ^ 2 / 4) * hs + (3 / 4) * I_sq

theorem frob_six : frob ^ 6 = -27 := by
  linear_combination (frob ^ 4 - 3 * frob ^ 3 + 6 * frob ^ 2 - 9 * frob + 9) * frob_root

/-- **`α¹² = 3⁶`**: normalised, Frobenius has order dividing 12. -/
theorem frob_twelve : frob ^ 12 = 3 ^ 6 := by
  rw [show frob ^ 12 = (frob ^ 6) ^ 2 by ring, frob_six]; norm_num

/-- **OpenAI's traces**: `−3/√3 = −√3`, and `(−√3)² − 2 = 1`. -/
theorem normalised_traces : (-3 : ℝ) / Real.sqrt 3 = -Real.sqrt 3 ∧ (-Real.sqrt 3) ^ 2 - 2 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · field_simp; linarith
  · rw [neg_sq, h3]; norm_num

/-- **The second factor divides `1 + u⁶`.** -/
theorem second_factor (u : ℂ) : (1 - u ^ 2 + u ^ 4) * (1 + u ^ 2) = 1 + u ^ 6 := by ring

end RH.HeckeLegs

#print axioms RH.HeckeLegs.affine_count
#print axioms RH.HeckeLegs.a_three
#print axioms RH.HeckeLegs.supersingular_three
#print axioms RH.HeckeLegs.frob_root
#print axioms RH.HeckeLegs.frob_six
#print axioms RH.HeckeLegs.frob_twelve
#print axioms RH.HeckeLegs.normalised_traces
#print axioms RH.HeckeLegs.second_factor
