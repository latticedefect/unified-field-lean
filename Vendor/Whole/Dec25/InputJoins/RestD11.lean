import Vendor.Whole.Dec24.PlaneJoins.CascadeSpins
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentLadder
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine

/-!
# D11: the photon count on the exponent ladder

`dag/plans/2026-12-25_big_picture.md` §5 D11: `photonCount (2m+2) p = p^m Σ_{j ≤ m} pw p p⁻¹ j`.

**Used by name.**
* `RH.ShtukaFamily.photonCount` (`Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`): the number of isotropic lines mod `p`
  of the hyperbolic space of rank `n`, `Σ_{j < n−1} pʲ + p^{n/2−1}`.
* `RH.PlaneJoins.photonCount_boosts` (`Vendor/Whole/Dec24/PlaneJoins/CascadeSpins.lean`): at rank `2m + 2` the count is
  `pᵐ Σ_{j ≤ m} tr(boostMat pʲ)`; `RH.PlaneJoins.boostMat_trace` (`HoleStep.lean`): `tr(boostMat x) = x + x⁻¹`.
* `RH.ExponentLadder.pw` (`Vendor/Whole/Nov21/ClosedPolynomial/ExponentLadder.lean`): the exponent ladder's power sum
  `pw a b k = aᵏ + bᵏ`, and `pw_double` (its doubling law).
* `RH.LucasDiophantine.photonCount_factor` (`Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean`):
  `photonCount (2m+2) p = (1 + ⋯ + pᵐ)(pᵐ + 1)`.

**New here.** `photonCount_eq_pw`: the boost traces of `CascadeSpins` are the exponent ladder's rungs `pw p p⁻¹ j` at the
pair `(a, b) = (p, 1/p)`, `ab = 1`; so the neighbour count at every even rank is `pᵐ` times the sum of the first `m + 1` rungs of
the exponent ladder of the pair `(p, p⁻¹)`. `pw_inv_pair_double`: on that pair the ladder's doubling law is
`pw (2j) = (pw j)² − 2`, the Chebyshev step. `photonCount_pw_factor`: the same count is the Lucas product of
`LucasDiophantine`, so `pᵐ Σ_j pw p p⁻¹ j = (1 + ⋯ + pᵐ)(pᵐ + 1)`.

**Triviality check.** The identity is short once `photonCount_boosts` is used, and that is the point of a wiring: the two
sides are defined in files that do not name each other (`pw` on any commutative ring, the boosts as `2 × 2` matrices), and
the identity fixes that the exponent ladder's pair at a prime is `(p, p⁻¹)` and not `(√p, √p)` (the Satake pair of the
rungs). `photonCount_pw_factor` is not the same expression twice: its right side is a product, its left a sum.
-/

set_option autoImplicit false

namespace RH.InputJoins.Rest

open Finset

/-- On the pair `(x, x⁻¹)` the exponent ladder's rung `k` is `xᵏ + (xᵏ)⁻¹`, the trace of the boost by `xᵏ`. -/
theorem pw_inv_pair (x : ℝ) (k : ℕ) :
    RH.ExponentLadder.pw x x⁻¹ k = (RH.PlaneJoins.boostMat (x ^ k)).trace := by
  rw [RH.PlaneJoins.boostMat_trace, RH.ExponentLadder.pw, inv_pow]

/-- **D11. The photon count on the exponent ladder.** At every even rank `2m + 2` and every `p > 0`:
`photonCount (2m + 2) p = pᵐ Σ_{j ≤ m} pw p p⁻¹ j`. -/
theorem photonCount_eq_pw (m : ℕ) {p : ℕ} (hp : 0 < p) :
    (RH.ShtukaFamily.photonCount (2 * m + 2) p : ℝ) =
      (p : ℝ) ^ m * ∑ j ∈ range (m + 1), RH.ExponentLadder.pw (p : ℝ) (p : ℝ)⁻¹ j := by
  rw [RH.PlaneJoins.photonCount_boosts m hp]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (pw_inv_pair _ j).symm

/-- On the pair `(x, x⁻¹)`, `x ≠ 0`, the ladder's doubling law `pw_double` is the Chebyshev step `pw (2k) = (pw k)² − 2`. -/
theorem pw_inv_pair_double {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    RH.ExponentLadder.pw x x⁻¹ (2 * k) = RH.ExponentLadder.pw x x⁻¹ k ^ 2 - 2 := by
  rw [RH.ExponentLadder.pw_double, mul_inv_cancel₀ hx, one_pow, mul_one]

/-- **The same count as a Lucas product.** `pᵐ Σ_{j ≤ m} pw p p⁻¹ j = (1 + p + ⋯ + pᵐ)(pᵐ + 1)`, from
`RH.LucasDiophantine.photonCount_factor`. -/
theorem photonCount_pw_factor (m : ℕ) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) ^ m * ∑ j ∈ range (m + 1), RH.ExponentLadder.pw (p : ℝ) (p : ℝ)⁻¹ j =
      (∑ j ∈ range (m + 1), (p : ℝ) ^ j) * ((p : ℝ) ^ m + 1) := by
  rw [← photonCount_eq_pw m hp, RH.LucasDiophantine.photonCount_factor]
  push_cast
  rfl

end RH.InputJoins.Rest

#print axioms RH.InputJoins.Rest.pw_inv_pair
#print axioms RH.InputJoins.Rest.photonCount_eq_pw
#print axioms RH.InputJoins.Rest.pw_inv_pair_double
#print axioms RH.InputJoins.Rest.photonCount_pw_factor
#print axioms RH.PlaneJoins.photonCount_boosts
#print axioms RH.LucasDiophantine.photonCount_factor
#print axioms RH.ExponentLadder.pw_double
