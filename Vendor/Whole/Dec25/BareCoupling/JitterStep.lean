import Vendor.Whole.Dec25.BareCoupling.BareCoupling
import Vendor.Whole.Dec14.Jitterbug.Jitterbug

/-!
# The bare coupling of a prime is a twist of the jitterbug

Tom, 2026-12-25: "I thougth the em was the lattice going from 8-16-24 jitterbugging".

The jitterbug `P(t)` folds the cuboctahedron (`t = 1`, the twelve neighbours of the close packing, touching at `60°`) through the
icosahedron (`t = φ⁻¹`) to the octahedron (`t = 0`). The twist `t` is the boost at `q = t⁻²` (`RH.Jitterbug.rapidity_twist`), so the
step at the prime `q` is the twist `t = 1/√q`.

* **`bareInv_jitter`**: `1/α = 2πC / log(cos 60° / cos θ)`, `θ` the angle between two neighbours after the twist. The coupling of a
  prime is how far the twist opens the contact angle of the packing; with no twist there is no coupling.
* **`em_jitter`**: electromagnetism, the prime `2`, is the twist with `t² = ½`.
* **`golden_between`**: the icosahedron lies between the two twists, `1/√3 < φ⁻¹ < 1/√2`. The twist of the prime `2` stops short of
  it, the twist of the prime `3` goes past it.

* **`stepTension_euler`** (Tom: "also the phi exponents the eurler products its all sort of connected"): the tension of the step at `q` is its rapidity
  `½ log q`, less `log 2`, plus `log (1 + 1/q)`, the logarithm of the Euler factor at `q` of `ζ(s)/ζ(2s)` at `s = 1`.

**What is not here.** The rungs `8, 16, 24`: this is the jitterbug of the twelve neighbours in three dimensions. The tree's jitterbug on
`E8` (`RH.E8Jitterbug.jitter_eq`) is at odd primes, so it does not contain the step at `2`. No number changes: `bareInv` is the same.
-/

set_option autoImplicit false

namespace RH.BareCoupling

open Real RH.Jitterbug
open scoped goldenRatio

/-- **The coupling is the opening of the contact angle under the twist.** -/
theorem bareInv_jitter (C : ℝ) {t : ℝ} (ht : 0 < t) {e : V3} (he : Signs e) :
    bareInv C (t ^ 2)⁻¹ = 2 * π * C / log (cosine (tri 1 e 0) (tri 1 e 1) / cosine (tri t e 0) (tri t e 1)) := by
  have hc := cosh_pos (RH.BoostRotation.rapidity (t ^ 2)⁻¹)
  rw [bareInv, stepTension_eq_log_cosh (by positivity), cos_tri_one he, cos_tri_eq_sech ht he]
  congr 2
  field_simp

/-- **Electromagnetism is the twist with `t² = ½`.** -/
theorem em_jitter {t : ℝ} (ht : 0 < t) (h : t ^ 2 = 1 / 2) {e : V3} (he : Signs e) :
    bareInv 1 2 = 2 * π / log (cosine (tri 1 e 0) (tri 1 e 1) / cosine (tri t e 0) (tri t e 1)) := by
  have h2 := bareInv_jitter 1 ht he
  rwa [h, one_div, inv_inv, mul_one] at h2

/-- **The icosahedron lies between the twist of the prime `3` and the twist of the prime `2`.** -/
theorem golden_between : 1 / √3 < φ⁻¹ ∧ φ⁻¹ < 1 / √2 := by
  have hp := goldenRatio_pos
  have hs := goldenRatio_sq
  have h1 := one_lt_goldenRatio
  rw [one_div, one_div]
  constructor
  · refine (inv_lt_inv₀ (by positivity) hp).2 (lt_sqrt_of_sq_lt ?_)
    rw [hs]; linarith [goldenRatio_lt_two]
  · refine (inv_lt_inv₀ hp (by positivity)).2 ((sqrt_lt' hp).2 ?_)
    rw [hs]; linarith

/-- **The step at `q` is its rapidity, less `log 2`, plus the logarithm of the Euler factor `1 + 1/q`.** -/
theorem stepTension_euler {q : ℝ} (hq : 0 < q) :
    stepTension q = RH.BoostRotation.rapidity q - log 2 + log (1 + 1 / q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have h : (q + 1) / (2 * √q) = √q / 2 * (1 + 1 / q) := by
    have hss : √q * √q = q := mul_self_sqrt hq.le
    field_simp
    linear_combination -hss
  rw [stepTension, h, log_mul (by positivity) (by positivity), log_div hs.ne' two_ne_zero, log_sqrt hq.le]
  rfl

end RH.BareCoupling

#print axioms RH.BareCoupling.bareInv_jitter
#print axioms RH.BareCoupling.em_jitter
#print axioms RH.BareCoupling.golden_between
#print axioms RH.BareCoupling.stepTension_euler
