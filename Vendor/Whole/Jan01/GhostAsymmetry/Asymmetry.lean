import Vendor.Whole.Jan01.Pauli.Moving

/-!
# The ghost's time dilation: forward and backward in time differ at the fourth order, by `tr B⁻² = 2038/9`

Tom, 2027-01-01: "I think we want to use the idea of the ghost as the weak force", "and then figure out the coupling", "there is slight
different fwd backward in time dilation", "Lean the asymmetry".

`RH.Pauli` (`Pauli/Moving.lean`): gravity's field is a change of the vacuum's network `B = B₂(167)`; the same wave run backward in time is a
wave of `−B` (`back_in_time`), the ghost. Light steps forward in time and narrows the wave forward in time (`forward_spread`,
`(1/λ)(1 − sᵢ)`) and widens the ghost (`backward_spread`, `−(1/λ)(1 + sᵢ)`), `sᵢ = u²/((1 − uλᵢ)²λᵢ)`. To order `u²` the masses read from
the two are mirror images, `(1 ± 6u²)` times the rung's (`forward_mass`, `backward_mass`). Here the part that is not a mirror image:

* **`dilations_product`**: exactly, with `T = (1 − uB)² B` (`twice u`),
  `det (forward spread) · det (backward spread) = −(1/729) det (1 − u⁴ T⁻²)`.
* **`mass_product`**: so the two masses multiply to the rung's squared times `√|det (1 − u⁴ T⁻²)|`: the product of the forward and backward
  dilations is not `1`, and the defect starts at `u⁴`.
* **`vacuum_trace_sq`**, `twice_zero_sq`: at `u = 0`, `tr T⁻² = tr B⁻² = 2038/9` (by the kernel, from the tree's `vacInv`). With
  `det (1 − εM) = 1 − ε tr M + O(ε²)` the defect is `−½ u⁴ · 2038/9 = −(1019/9) u⁴` to leading order; that limit is not stated here.
  With `u = α` it is `−3.21 · 10⁻⁷` (numbers, outside Lean).

**What it is not.** The coupling of this asymmetry is `(1019/9) α⁴`. Compared with the weak force at the electron's mass (`G_F m_e² ≈ 3 · 10⁻¹²`,
`m_e²/M_W² ≈ 4 · 10⁻¹¹`, `α_W ≈ 1/30`): nothing matches, so this asymmetry is not the Fermi coupling. That reading is not in Lean.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhostAsymmetry

open Matrix Filter Topology RH.Pauli RH.Thesis.Framework.Brandt Complex
open RH.GapSurvival (spec167)

/-- `tr (3B⁻¹)² = 2038`, by the kernel. -/
theorem vacInv_sq_trace : (vacInv * vacInv).trace = 2038 := by decide +kernel

/-- **`tr B₂(167)⁻² = 2038/9`.** -/
theorem vacuum_trace_sq : (vac⁻¹ * vac⁻¹).trace = 2038 / 9 := by
  have e : ((vacInv * vacInv).map (Int.castRingHom ℝ)).trace = (((vacInv * vacInv).trace : ℤ) : ℝ) := by simp [Matrix.trace]
  rw [vac_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← Matrix.map_mul, e, vacInv_sq_trace]
  norm_num

theorem twice_zero_sq : ((twice 0)⁻¹ * (twice 0)⁻¹).trace = 2038 / 9 := by
  rw [twice, zero_smul, sub_zero, Matrix.one_mul, Matrix.one_mul, vacuum_trace_sq]

/-- The forward spread's determinant, as `spread_det` gives it. -/
theorem forward_det {u : ℝ} (hl : (1 - u • vac).det ≠ 0) (t : ℂ) :
    (spread u t forward).det = ((-(1 / 27) * (1 + -(u ^ 2) • (twice u)⁻¹).det : ℝ) : ℂ) := by
  have d := spread_det hl (-(u ^ 2))
  rw [forward_spread (light_waves hl), det_diagonal, ← d]
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

/-- The backward spread's determinant. -/
theorem backward_det {u : ℝ} (hl : (1 - u • vac).det ≠ 0) :
    (spread u 1 backward).det = ((1 / 27 * (1 + u ^ 2 • (twice u)⁻¹).det : ℝ) : ℂ) := by
  have d := spread_det hl (u ^ 2)
  rw [backward_spread (light_waves hl), det_diagonal]
  simp only [neg_mul]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have q : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [q, d]; push_cast; ring

/-- **The product of the two dilations**: `det F · det B = −(1/729) det (1 − u⁴ T⁻²)`. -/
theorem dilations_product {u : ℝ} (hl : (1 - u • vac).det ≠ 0) (t : ℂ) :
    (spread u t forward).det * (spread u 1 backward).det =
      ((-(1 / 729) * (1 - u ^ 4 • ((twice u)⁻¹ * (twice u)⁻¹)).det : ℝ) : ℂ) := by
  rw [forward_det hl, backward_det hl]
  have h : (1 + -(u ^ 2) • (twice u)⁻¹) * (1 + u ^ 2 • (twice u)⁻¹) = 1 - u ^ 4 • ((twice u)⁻¹ * (twice u)⁻¹) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [show -(u ^ 2) * u ^ 2 = -(u ^ 4) by ring, neg_smul, neg_smul]
    abel
  have hd : (1 + -(u ^ 2) • (twice u)⁻¹).det * (1 + u ^ 2 • (twice u)⁻¹).det = (1 - u ^ 4 • ((twice u)⁻¹ * (twice u)⁻¹)).det := by
    rw [← det_mul, h]
  push_cast
  rw [← hd]; push_cast; ring

/-- **The two masses multiply to the rung's squared times `√|det (1 − u⁴ T⁻²)|`.** -/
theorem mass_product (G : ℝ) {u : ℝ} (hl : (1 - u • vac).det ≠ 0) (t : ℂ) :
    spreadMass G (spread u t forward) * spreadMass G (spread u 1 backward) =
      rungMass G ^ 2 * √|(1 - u ^ 4 • ((twice u)⁻¹ * (twice u)⁻¹)).det| := by
  have hp := congrArg (‖·‖) (dilations_product hl t)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hp
  set D := |(1 - u ^ 4 • ((twice u)⁻¹ * (twice u)⁻¹)).det|
  have hAB : √‖(spread u t forward).det‖ * √‖(spread u 1 backward).det‖ = √D / 27 := by
    rw [← Real.sqrt_mul (norm_nonneg _), hp, show |(-(1 / 729) : ℝ)| = 1 / 729 by norm_num, Real.sqrt_mul (by norm_num),
      show (1 / 729 : ℝ) = (1 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [spreadMass, spreadMass, rungMass]
  calc (Real.goldenRatio ^ 107)⁻¹ * (5 * √‖(spread u t forward).det‖) / √G *
        ((Real.goldenRatio ^ 107)⁻¹ * (5 * √‖(spread u 1 backward).det‖) / √G)
      = (Real.goldenRatio ^ 107)⁻¹ ^ 2 * 25 * (√‖(spread u t forward).det‖ * √‖(spread u 1 backward).det‖) / √G ^ 2 := by ring
    _ = ((Real.goldenRatio ^ 107)⁻¹ * √(25 / 27) / √G) ^ 2 * √D := by
        have h25 : √(25 / 27 : ℝ) ^ 2 = 25 / 27 := Real.sq_sqrt (by norm_num)
        have sq : ∀ c g : ℝ, (c * √(25 / 27) / g) ^ 2 = c ^ 2 * √(25 / 27 : ℝ) ^ 2 / g ^ 2 := fun c g => by ring
        rw [hAB, sq, h25]; ring

end RH.GhostAsymmetry

#print axioms RH.GhostAsymmetry.vacuum_trace_sq
#print axioms RH.GhostAsymmetry.dilations_product
#print axioms RH.GhostAsymmetry.mass_product
