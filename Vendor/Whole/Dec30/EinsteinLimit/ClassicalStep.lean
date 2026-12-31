import Vendor.Whole.Dec30.EinsteinLimit.ClassicalForce
import Vendor.Whole.Dec30.EinsteinLimit.ClassicalOde

/-!
# The classical lattice as one complex equation of second order

* **`latticeWaveMap_of_complex`**: if `ζ_j' = w_j` and `w_j' = −(i/Im ζ_j) w_j² + e^{−2t} N² (lf ζ_j (ζ_{j+1} − ζ_j) + lf ζ_j (ζ_{j−1} − ζ_j))`, `N = (n + 1)/L`, and the
  heights are positive, then `ζ` with the velocity `w/Im ζ` in the frame `y∂_x`, `y∂_y` is a solution of `IsLatticeWaveMap` (`RootIILimit/ConeClassic.lean`).
* `Good.lf`: the force `lf z δ` of a good position and a good difference is a good field, so that the equations have solutions.

Used by name: `grad_lf` (`ClassicalForce.lean`), `rho_lip` (`Dist.lean`), the calculus of `Good` (`ClassicalOde.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set UpperHalfPlane RH.GravityLaw.RootIILimit

open scoped ComplexConjugate

/-! ## 1. The complex form -/

/-- The force in the two components of the gradient. -/
theorem lf_eq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    lf z (w - z) = -((z.im : ℂ) / 2) * ((gx (ofComplex z) (ofComplex w) : ℂ) + Complex.I * (gy (ofComplex z) (ofComplex w) : ℂ)) := by
  have h := grad_lf (ofComplex z) (ofComplex w)
  have e1 : ((ofComplex z : ℍ) : ℂ) = z := by rw [ofComplex_apply_of_im_pos hz]
  have e2 : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
  have e3 : (ofComplex z).im = z.im := by rw [← coe_im, e1]
  rw [e1, e2, e3] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The acceleration in its two components. -/
theorem accel_eq {w : ℂ} {y k g₁ g₂ h₁ h₂ : ℝ} (hy : y ≠ 0) :
    -(Complex.I / (y : ℂ)) * w ^ 2 + (k : ℂ) * (-((y : ℂ) / 2) * ((g₁ : ℂ) + Complex.I * (h₁ : ℂ)) + -((y : ℂ) / 2) * ((g₂ : ℂ) + Complex.I * (h₂ : ℂ))) =
      ((2 * w.re * w.im / y - k * (y / 2) * (g₁ + g₂) : ℝ) : ℂ) + ((-(w.re ^ 2 - w.im ^ 2) / y - k * (y / 2) * (h₁ + h₂) : ℝ) : ℂ) * Complex.I := by
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  have e : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  set p := w.re
  set q := w.im
  rw [e]
  push_cast
  linear_combination (-2 * p * q / y - q ^ 2 * Complex.I / y : ℂ) * Complex.I_sq

/-- **A solution of the complex equation is a lattice wave map.** -/
theorem latticeWaveMap_of_complex {L : ℝ} {n : ℕ} {σ τ : ℝ} {ζ w : ℝ → Fin (n + 1) → ℂ} (hpos : ∀ t ∈ Icc σ τ, ∀ j, 0 < (ζ t j).im)
    (hζ : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => ζ t j) (w t j) (Icc σ τ) t)
    (hw : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => w t j) (-(Complex.I / ((ζ t j).im : ℂ)) * w t j ^ 2 + ((Real.exp (-t) ^ 2 * (((n : ℝ) + 1) / L) ^ 2 : ℝ) : ℂ) *
      (lf (ζ t j) (ζ t (finRotate (n + 1) j) - ζ t j) + lf (ζ t j) (ζ t ((finRotate (n + 1)).symm j) - ζ t j))) (Icc σ τ) t) :
    IsLatticeWaveMap L n σ τ (fun t j => ofComplex (ζ t j)) (fun t j => (w t j).re / (ζ t j).im) (fun t j => (w t j).im / (ζ t j).im) := by
  have ec : ∀ t ∈ Icc σ τ, ∀ j, ((ofComplex (ζ t j) : ℍ) : ℂ) = ζ t j := fun t ht j => by rw [ofComplex_apply_of_im_pos (hpos t ht j)]
  have ei : ∀ t ∈ Icc σ τ, ∀ j, (ofComplex (ζ t j)).im = (ζ t j).im := fun t ht j => by rw [← coe_im, ec t ht j]
  have er : ∀ t ∈ Icc σ τ, ∀ j, (ofComplex (ζ t j)).re = (ζ t j).re := fun t ht j => by rw [← coe_re, ec t ht j]
  have dre : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => (ζ t j).re) (w t j).re (Icc σ τ) t := fun t ht j => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hζ t ht j)
  have dim : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => (ζ t j).im) (w t j).im (Icc σ τ) t := fun t ht j => Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hζ t ht j)
  have hw' : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => w t j) _ (Icc σ τ) t := fun t ht j => by
    have h1 := hw t ht j
    rw [lf_eq (hpos t ht j) (hpos t ht _), lf_eq (hpos t ht j) (hpos t ht _), accel_eq (hpos t ht j).ne'] at h1
    exact h1
  refine ⟨fun t ht j => ?_, fun t ht j => ?_, fun t ht j => ?_, fun t ht j => ?_⟩
  · have hy := (hpos t ht j).ne'
    refine ((dre t ht j).congr_deriv ?_).congr (fun r hr => er r hr j) (er t ht j)
    rw [ei t ht j]; field_simp
  · have hy := (hpos t ht j).ne'
    refine ((dim t ht j).congr_deriv ?_).congr (fun r hr => ei r hr j) (ei t ht j)
    rw [ei t ht j]; field_simp
  · have hy := (hpos t ht j).ne'
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hw' t ht j)).div (dim t ht j) hy
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    field_simp
    ring
  · have hy := (hpos t ht j).ne'
    have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hw' t ht j)).div (dim t ht j) hy
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    field_simp
    ring

/-! ## 2. The force is a good field -/

theorem Good.lf {ι : Type*} [Fintype ι] {S : Set ℝ} {R μ : ℝ} {z δ : ℝ → (ι → ℂ) → ℂ} (hz : Good S R z) (hδ : Good S R δ) (hμ : 0 < μ) (h1 : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → μ ≤ (z t x).im)
    (h2 : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → ‖δ t x‖ ≤ μ / 2) : Good S R fun t x => lf (z t x) (δ t x) := by
  have h3 : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → μ / 2 ≤ (z t x + δ t x).im := fun t ht x hx => im_ge (h1 t ht x hx) (h2 t ht x hx)
  have i1 := hz.invIm hμ h1
  have i2 := (hz.add hδ).invIm (half_pos hμ) h3
  have ecc : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → (1 + δ t x * conj (δ t x) * (2⁻¹ * ((((z t x).im : ℝ) : ℂ)⁻¹ * (((z t x + δ t x).im : ℝ) : ℂ)⁻¹)) : ℂ).re = cc (z t x,
      z t x + δ t x) := fun t _ x _ => by
    rw [cc_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (1 + ((‖δ t x‖ ^ 2 : ℝ) : ℂ) * (2⁻¹ * ((((z t x).im : ℝ) : ℂ)⁻¹ * (((z t x + δ t x).im : ℝ) : ℂ)⁻¹)) : ℂ) = ((1 + ‖δ t x‖ ^ 2 / (2 * (z t x).im *
        (z t x + δ t x).im) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  have g1 := ((Good.const 1).add ((hδ.mul hδ.conj).mul ((Good.const 2⁻¹).mul (i1.mul i2)))).compRe (r := rho) (fun c c' hc hc' => rho_lip hc hc') fun t ht x hx => by
    rw [ecc t ht x hx]
    exact one_le_cc ⟨hμ.trans_le (h1 t ht x hx), (half_pos hμ).trans_le (h3 t ht x hx)⟩
  refine (g1.mul (hδ.add (((Good.const (Complex.I / 2)).mul hδ.sq).mul i2))).congr fun t ht x hx => ?_
  rw [ecc t ht x hx, EinsteinLimit.lf]
  ring

end RH.GravityLaw.EinsteinLimit
