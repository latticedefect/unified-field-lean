import Vendor.Whole.Dec31.SpinningTop.Rows
import Vendor.Whole.Dec14.FreyCollapse.FreyCollapse

/-!
# The holes of a cycle of the billiard lie over the primes its quadratic form represents

Tom, 2026-12-31: "do the cycles".

A cycle of the billiard near the bang is a hyperbolic matrix `M = (a b; c d)` of whole numbers (`RH.EraKnot`, `RH.DedekindSum`), and its Kasner parameter `u` is a fixed point, `u = (au + b)/(cu + d)`, a root of the cycle's quadratic form
`F_M(x, y) = c x² + (d − a) x y − b y²` (`fixed_root`), of discriminant `(a + d)² − 4 det M` (`cycForm_disc`). The epoch curve `y² = x(x − 1)(x + u)` is then a curve over the real quadratic field of `u`.

* **`epoch_handle_dvr`**, **`epoch_node_dvr`**: over every discrete valuation ring `R` of odd residue characteristic, for `u ∈ R`: where `1 + u` is in the maximal ideal the epoch curve has a split node, Mathlib's `localPolynomial` is `1 − X` (a handle,
  the Kerr hole of that prime); where `u` is, it is `1 − X` or `1 + X` as `−1` is or is not a square in the residue field. This is `epoch_ap` of `LocalSigns.lean` for every number field, the cycles' fields among them.
* **`hole_divides_form`**: where the epoch of a root `u` of `F_M(·, 1)` has a hole, the residue field sees `F_M(1, −1) = a − b + c − d = c · N(1 + u)`.
* **`cycForm_conj`**, **`conj_root`**: moving along the cycle, the epoch `u' = g⁻¹ u` is a root of the form of `adj(g) M g`, and that form at `(1, −1)` is `F_M` at `g (1, −1)`.
* **`cycle_holes`**: so at every epoch of the cycle, a hole lies over a prime dividing a value of the one form `F_M`.

**Checked in Sage.** For the one-era cycles `M = (n 1; 1 0)`, `u = (n + √(n² + 4))/2`, `N(1 + u) = n`, and the epoch curve is split multiplicative at every prime of `1 + u`, for `n = 3, 5, 7, 15, 21`.

**What it teaches.** A cycle carries one binary quadratic form, the same at each of its epochs up to equivalence. The holes the cycle opens, the Kerr holes of the primes, lie over the primes that form represents. Cycles of the billiard, classes of
quadratic forms, and holes of primes are one bookkeeping.

**Not here.** The converse (every represented prime gives a hole), which needs the primes of the quadratic field; what the cycle's length `2 log λ`, `a + d = λ + 1/λ` (`RH.DedekindSum.ghys_length`), says about which primes.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open RH.FreyCollapse (freyC)
open IsLocalRing Polynomial WeierstrassCurve

/-! ## 1. The epoch curve over any discrete valuation ring -/

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem epoch_dvr_eq (u : R) : epochCurve (algebraMap R K u) = freyAB (algebraMap R K 1) (algebraMap R K u) := by
  rw [integer_epoch_curve, map_one]

/-- **A handle at every prime of `1 + u`**, over any discrete valuation ring of odd residue characteristic. -/
theorem epoch_handle_dvr (u : R) (hk : ringChar (ResidueField R) ≠ 2) (hΔ : 1 * u * (1 + u) ≠ 0)
    (h : algebraMap R (ResidueField R) (1 + u) = 0) : (epochCurve (algebraMap R K u)).localPolynomial R = 1 - X := by
  have h1 : algebraMap R (ResidueField R) 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hu : algebraMap R (ResidueField R) u = -1 := by rw [map_add, map_one] at h; linear_combination h
  have hab : ¬(algebraMap R (ResidueField R) 1 = 0 ∧ algebraMap R (ResidueField R) u = 0) := fun h' => h1 h'.1
  have h0 : algebraMap R (ResidueField R) 1 * algebraMap R (ResidueField R) u * (algebraMap R (ResidueField R) 1 + algebraMap R (ResidueField R) u) = 0 := by
    rw [← map_add, h, mul_zero]
  rw [epoch_dvr_eq, RH.FreyCollapse.frey_localPolynomial (K := K) 1 u hab h0 hk hΔ]
  have hfc : freyC (algebraMap R (ResidueField R) 1) (algebraMap R (ResidueField R) u) = 1 := by
    unfold freyC; rw [if_neg h1, if_neg (by rw [hu]; exact neg_ne_zero.2 one_ne_zero), map_one]
  rw [if_pos (by rw [hfc]; exact ⟨1, by ring⟩)]

/-- **At every prime of `u`**, the sign is whether `−1` is a square in the residue field. -/
theorem epoch_node_dvr (u : R) (hk : ringChar (ResidueField R) ≠ 2) (hΔ : 1 * u * (1 + u) ≠ 0)
    (h : algebraMap R (ResidueField R) u = 0) :
    (epochCurve (algebraMap R K u)).localPolynomial R = if IsSquare (-1 : ResidueField R) then 1 - X else 1 + X := by
  have h1 : algebraMap R (ResidueField R) 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hab : ¬(algebraMap R (ResidueField R) 1 = 0 ∧ algebraMap R (ResidueField R) u = 0) := fun h' => h1 h'.1
  have h0 : algebraMap R (ResidueField R) 1 * algebraMap R (ResidueField R) u * (algebraMap R (ResidueField R) 1 + algebraMap R (ResidueField R) u) = 0 := by
    rw [h, mul_zero, zero_mul]
  rw [epoch_dvr_eq, RH.FreyCollapse.frey_localPolynomial (K := K) 1 u hab h0 hk hΔ]
  have hfc : freyC (algebraMap R (ResidueField R) 1) (algebraMap R (ResidueField R) u) = -1 := by
    unfold freyC; rw [if_neg h1, if_pos h, map_one]
  rw [hfc]

end DVR

/-! ## 2. The quadratic form of a cycle -/

/-- The quadratic form of the matrix `(a b; c d)`: `c x² + (d − a) x y − b y²`. Its root `x/y` is the fixed point. -/
def cycForm {S : Type*} [CommRing S] (a b c d x y : S) : S := c * x ^ 2 + (d - a) * x * y - b * y ^ 2

/-- **The fixed point of a cycle is a root of its form.** -/
theorem fixed_root {S : Type*} [Field S] {a b c d u : S} (hd : c * u + d ≠ 0) (h : u = (a * u + b) / (c * u + d)) : cycForm a b c d u 1 = 0 := by
  unfold cycForm; rw [eq_div_iff hd] at h; linear_combination h

/-- **The discriminant of the form is `(a + d)² − 4 det`.** -/
theorem cycForm_disc (a b c d : ℤ) : (d - a) ^ 2 + 4 * c * b = (a + d) ^ 2 - 4 * (a * d - b * c) := by ring

/-- **Conjugation moves the form by the same matrix**: the form of `adj(g) M g` at `v` is the form of `M` at `g v`. -/
theorem cycForm_conj {S : Type*} [CommRing S] (a b c d p q r s x y : S) :
    cycForm (s * (a * p + b * r) - q * (c * p + d * r)) (s * (a * q + b * s) - q * (c * q + d * s))
      (-r * (a * p + b * r) + p * (c * p + d * r)) (-r * (a * q + b * s) + p * (c * q + d * s)) x y =
      cycForm a b c d (p * x + q * y) (r * x + s * y) := by
  unfold cycForm; ring

/-- **The next epoch is a root of the conjugated form**: if `u = g u'`, `u (r u' + s) = p u' + q`, and `u` is a root of the form of `M`, then `u'` is a root of the form of `adj(g) M g`. -/
theorem conj_root {S : Type*} [CommRing S] {a b c d p q r s u u' : S} (hu : cycForm a b c d u 1 = 0) (hg : u * (r * u' + s) = p * u' + q) :
    cycForm (s * (a * p + b * r) - q * (c * p + d * r)) (s * (a * q + b * s) - q * (c * q + d * s))
      (-r * (a * p + b * r) + p * (c * p + d * r)) (-r * (a * q + b * s) + p * (c * q + d * s)) u' 1 = 0 := by
  rw [cycForm_conj]
  have : cycForm a b c d (p * u' + q * 1) (r * u' + s * 1) = (r * u' + s) ^ 2 * cycForm a b c d u 1 := by
    unfold cycForm; rw [mul_one, mul_one, ← hg]; ring
  rw [this, hu, mul_zero]

/-- **A hole sees the form at `(1, −1)`**: where `1 + u` is in the maximal ideal, so is `F_M(1, −1) = a − b + c − d`. -/
theorem hole_divides_form {R : Type*} [CommRing R] [IsLocalRing R] {a b c d u : R} (hu : cycForm a b c d u 1 = 0)
    (h : 1 + u ∈ maximalIdeal R) : cycForm a b c d 1 (-1) ∈ maximalIdeal R := by
  have e : cycForm a b c d 1 (-1) = -((1 + u) * (c * (1 + u) + d - a - 2 * c)) + cycForm a b c d u 1 := by unfold cycForm; ring
  rw [e, hu, add_zero]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ h)

/-- **The holes of a cycle.** At every epoch `u' = g⁻¹ u` of a cycle `M` (over any local ring containing `u'`), a hole lies over the maximal ideal containing `F_M(g (1, −1))`, a value of the one form of the cycle. -/
theorem cycle_holes {R : Type*} [CommRing R] [IsLocalRing R] {a b c d p q r s u u' : R} (hu : cycForm a b c d u 1 = 0)
    (hg : u * (r * u' + s) = p * u' + q) (h : 1 + u' ∈ maximalIdeal R) : cycForm a b c d (p - q) (r - s) ∈ maximalIdeal R := by
  have := hole_divides_form (conj_root hu hg) h
  rw [cycForm_conj] at this
  simpa [mul_neg, mul_one, sub_eq_add_neg] using this

/-- **The one-era cycles.** `M = (n 1; 1 0)`: the fixed point has `N(1 + u) = n`, and `F_M(1, −1) = n`. -/
theorem one_era (n : ℤ) : cycForm (n : ℤ) 1 1 0 1 (-1) = n := by unfold cycForm; ring

end RH.SpinningTop
