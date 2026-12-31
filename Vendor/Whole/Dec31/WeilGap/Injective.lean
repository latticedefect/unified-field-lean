import Vendor.Whole.Dec31.WeilGap.Statements
import Mathlib

/-!
# Injective: an even `L²` function on a bounded interval whose cosine transform vanishes is `0`

`PROOF.md` §3, last step.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis FourierTransform

namespace RH.WeilGap

/-- An `L²` function vanishing outside `[−a, a]` is integrable (as `RH.GroundExists.integrable_of_memLp_support`). -/
theorem integrable_of_memLp_box {a : ℝ} {θ : ℝ → ℝ} (h2 : MemLp θ 2 volume)
    (hs : ∀ w, a < |w| → θ w = 0) : Integrable θ := by
  have hon : IntegrableOn θ (Icc (-a) a) := (h2.restrict (Icc (-a) a)).integrable one_le_two
  refine hon.integrable_of_forall_notMem_eq_zero fun w hw => hs w ?_
  simp only [mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

/-- The Fourier transform of an even integrable `θ` is its cosine transform at `2πξ`: so it vanishes when the
cosine transform does. -/
theorem fourier_ofReal_eq_zero {θ : ℝ → ℝ} (hi : Integrable θ) (he : ∀ w, θ (-w) = θ w)
    (h0 : ∀ τ : ℝ, cosTransform θ τ = 0) (ξ : ℝ) :
    𝓕 (fun w => (θ w : ℂ)) ξ = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hc : Integrable (fun v => θ v * Real.cos (2 * Real.pi * ξ * v)) :=
    hi.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun v => by simpa using Real.abs_cos_le_one _)
  have hsn : Integrable (fun v => θ v * Real.sin (2 * Real.pi * ξ * v)) :=
    hi.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun v => by simpa using Real.abs_sin_le_one _)
  have hS : ∫ v, θ v * Real.sin (2 * Real.pi * ξ * v) = 0 := by
    have h := integral_neg_eq_self (fun v => θ v * Real.sin (2 * Real.pi * ξ * v)) volume
    simp only [he, mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (θ v : ℂ) =
      ((θ v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ) -
        Complex.I * ((θ v * Real.sin (2 * Real.pi * ξ * v) : ℝ) : ℂ) := by
    intro v
    rw [smul_eq_mul, Complex.exp_mul_I]
    push_cast
    rw [show -2 * (Real.pi : ℂ) * v * ξ = -(2 * Real.pi * ξ * v) by ring, Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [hpt]
  rw [integral_sub hc.ofReal (hsn.ofReal.const_mul _), integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hS]
  have := h0 (2 * Real.pi * ξ)
  simp only [cosTransform] at this
  simp [this]

/-- **The cosine transform is injective on even functions of a box.** An even `θ ∈ L²` vanishing outside `[−L, L]` with
`∫ θ(w) cos(τw) dw = 0` for every real `τ` has `∫ θ² = 0`. -/
theorem integral_sq_eq_zero_of_cosTransform {L : ℝ} {θ : ℝ → ℝ} (h2 : MemLp θ 2 volume)
    (he : ∀ w, θ (-w) = θ w) (hs : ∀ w, L < |w| → θ w = 0) (h0 : ∀ τ : ℝ, cosTransform θ τ = 0) :
    ∫ w, θ w ^ 2 = 0 := by
  have hi : Integrable θ := integrable_of_memLp_box h2 hs
  set Θ : ℝ → ℂ := fun w => (θ w : ℂ) with hΘdef
  have hΘ : Integrable Θ := hi.ofReal
  have hF : ∀ ξ, 𝓕 Θ ξ = 0 := fourier_ofReal_eq_zero hi he h0
  have hae : ∀ᵐ x ∂volume, Θ x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hΘ.locallyIntegrable
    intro g hg hgc
    let ψ : SchwartzMap ℝ ℂ :=
      (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have hψ : ∀ x, ψ x = (g x : ℂ) := fun x => rfl
    set φ : SchwartzMap ℝ ℂ := 𝓕⁻ ψ with hφ
    have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hΘ (φ.integrable (μ := volume))
    have h1 : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) Θ ξ = 0 := hF
    have h2' : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip
        (⇑φ) x = ψ x := by
      intro x
      have : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
      rw [this]
      change 𝓕 (⇑φ) x = ψ x
      rw [← SchwartzMap.fourier_coe, hφ, FourierInvPair.fourier_fourierInv_eq]
    simp only [h1, h2', hψ, smul_eq_mul, zero_mul, integral_zero] at key
    simp only [Complex.real_smul]
    rw [show (fun x => (g x : ℂ) * Θ x) = fun x => Θ x * (g x : ℂ) from funext fun x => mul_comm _ _]
    exact key.symm
  have hθ : ∀ᵐ x ∂volume, θ x ^ 2 = 0 := by
    filter_upwards [hae] with x hx
    have : θ x = 0 := by simpa [hΘdef] using hx
    simp [this]
  rw [integral_congr_ae hθ, integral_zero]

end RH.WeilGap
