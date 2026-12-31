import Vendor.Whole.Dec30.QueEisenstein.UnfoldLine

/-!
# The unfolded test on the line `Re w = σ`: Mellin inversion and Fubini

**`unfolded_eq_line`**: for a Hecke wave `ψ`, a smooth profile `h` and `σ > 1`,
`∫₀^∞ y⁻² h(y) F(y) dy = (1/2π) ∫ ĥ(σ + it) Ic(σ + it) dt`, `Ic(w) = ∫₀^∞ y^{w−2} F(y) dy`.

**Hits used by name.** `unfolded_toReal`, `Fr`, `Ic`, `continuousOn_Fr`, `integrableOn_rpow_Fr` (`UnfoldLine.lean`);
`profOf`, `h_inversion` (`MellinProfile.lean`); `RH.WaveSystem.TrackD2.integrable_hhat_line`, `differentiable_hhat`
(`TrackD2/Transform.lean`); the Fubini pattern of `RH.WaveSystem.TrackD1.inner_pseis` (`TrackD1/InnerLine.lean`). Mathlib:
`integral_integral_swap`, `Integrable.mul_prod`, `Measure.quasiMeasurePreserving_fst`.

**New.** `lineKernel`, `integrable_lineKernel`, **`unfolded_eq_line`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof RH.WaveSystem
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The integrand of the double integral: `y⁻² F(y) ĥ(σ + it) y^{σ+it}`. -/
def lineKernel (ψ : ℂ → ℂ) (P : Profile) (σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (((p.1 ^ 2)⁻¹ * Fr ψ p.1 : ℝ) : ℂ) * (hhat P ((σ : ℂ) + p.2 * I) * (p.1 : ℂ) ^ ((σ : ℂ) + p.2 * I))

theorem integrable_lineKernel (hw : HeckeWave ψ s lam) (P : Profile) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (lineKernel ψ P σ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hg : Integrable (fun p : ℝ × ℝ => (p.1 ^ (σ - 2) * Fr ψ p.1) * ‖hhat P ((σ : ℂ) + p.2 * I)‖)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (integrableOn_rpow_Fr hw hσ).mul_prod (TrackD2.integrable_hhat_line P σ).norm
  have hA : AEStronglyMeasurable (fun y : ℝ => (((y ^ 2)⁻¹ * Fr ψ y : ℝ) : ℂ)) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable measurableSet_Ioi
    exact (ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun y (hy : 0 < y) => by positivity).mul
      (continuousOn_Fr hw)
  have hB : Continuous fun t : ℝ => hhat P ((σ : ℂ) + t * I) :=
    (TrackD2.differentiable_hhat P).continuous.comp (by fun_prop)
  have hC : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ ((σ : ℂ) + p.2 * I) := by
    refine (Complex.measurable_ofReal.comp measurable_fst).pow ?_
    exact measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const)
  have hm : AEStronglyMeasurable (lineKernel ψ P σ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    hA.comp_fst.mul ((hB.aestronglyMeasurable.comp_snd).mul hC.aestronglyMeasurable)
  refine hg.mono' hm ?_
  have hpos : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), p.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with p hp
  have hp0 : 0 < p.1 := hp
  simp only [lineKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.2 (sq_nonneg p.1)) (Fr_nonneg p.1)), Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  have e : (p.1 ^ 2)⁻¹ * p.1 ^ ((σ : ℂ) + p.2 * I).re = p.1 ^ (σ - 2) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    rw [Real.rpow_sub hp0, Real.rpow_two]
    field_simp
  calc (p.1 ^ 2)⁻¹ * Fr ψ p.1 * (‖hhat P ((σ : ℂ) + p.2 * I)‖ * p.1 ^ ((σ : ℂ) + p.2 * I).re)
      = ((p.1 ^ 2)⁻¹ * p.1 ^ ((σ : ℂ) + p.2 * I).re) * Fr ψ p.1 * ‖hhat P ((σ : ℂ) + p.2 * I)‖ := by ring
    _ = p.1 ^ (σ - 2) * Fr ψ p.1 * ‖hhat P ((σ : ℂ) + p.2 * I)‖ := by rw [e]
    _ ≤ p.1 ^ (σ - 2) * Fr ψ p.1 * ‖hhat P ((σ : ℂ) + p.2 * I)‖ := le_rfl

/-- **The unfolded test is the line integral of `ĥ · Ic`** on every line `Re w = σ > 1`. -/
theorem unfolded_eq_line (hw : HeckeWave ψ s lam) {h : ℝ → ℝ} (hs : SmoothProfile h) {σ : ℝ} (hσ : 1 < σ) :
    (((unfolded ψ h).toReal : ℝ) : ℂ) =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat (profOf h hs) ((σ : ℂ) + t * I) * Ic ψ ((σ : ℂ) + t * I) := by
  set P := profOf h hs with hP
  rw [unfolded_toReal hw hs.test, ← integral_complex_ofReal]
  have h1 : ∀ y ∈ Ioi (0 : ℝ), ((((y ^ 2)⁻¹ * h y * Fr ψ y : ℝ)) : ℂ) =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, lineKernel ψ P σ (y, t) := by
    intro y hy
    rw [show ((((y ^ 2)⁻¹ * h y * Fr ψ y : ℝ)) : ℂ) = (((y ^ 2)⁻¹ * Fr ψ y : ℝ) : ℂ) * (h y : ℂ) by push_cast; ring,
      h_inversion hs σ hy, ← hP]
    simp only [lineKernel]
    rw [integral_const_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  congr 1
  rw [integral_integral_swap (f := fun y t => lineKernel ψ P σ (y, t)) (integrable_lineKernel hw P hσ)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [Ic, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [lineKernel]
  rw [Complex.cpow_sub _ _ hy0, Complex.cpow_two]
  push_cast
  field_simp

end RH.QueEisenstein
