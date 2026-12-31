import Vendor.Whole.Dec30.QueEisenstein.LineFubini
import Vendor.Whole.Dec30.WaveSystem.EisensteinLine

/-!
# The Rankin–Selberg unfolding at complex `w`: `∫₀^∞ y^{w−2} F(y) dy = 2 R(w)/Λ(2w)` on `Re w > 1`

The tree has the unfolding for real `σ > 1` (`HeckeWave.rsR_eq` with `shimura_unfold`). Both sides are holomorphic on the
half-plane `Re w > 1`: the left as a Mellin transform of `y⁻¹F(y)`, which is `O(y⁻¹)` at `0` (`|ψ| ≤ B`) and `O(e^{−2πy})` at
`∞` (cusp decay); the right because `R` is holomorphic off `0, 1` and `Λ(2w) ≠ 0` there. They agree on the real ray, so they
agree on the half-plane (identity theorem).

**Hits used by name.** `HeckeWave.rsR`, `HeckeWave.rsR_eq`, `HeckeWave.differentiableAt_rsR`, `completedZeta_two_mul_re`
(`Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean`); `shimura_unfold`; `RH.WaveSystem.completedZeta_ne_zero_of_one_le_re`
(`WaveSystem/EisensteinLine.lean`); `Fr`, `Ic`, `Fr_le`, `Fr_le_decay`, `continuousOn_Fr`, `ofReal_Fr`,
`integrableOn_rpow_Fr` (`UnfoldLine.lean`). Mathlib: `mellin_differentiableAt_of_isBigO_rpow_exp`,
`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `DifferentiableOn.analyticOnNhd`.

**New.** `Ic_real` (the real ray), `Ic_eq_mellin`, `differentiableAt_Ic`, **`Ic_eq_rsR`**: `Ic ψ w = 2 R(w)/Λ(2w)` for
`Re w > 1`; `norm_rsR_div_le`: `‖R(w)/Λ(2w)‖ ≤ ½ ∫₀^∞ y^{Re w − 2} F(y) dy` there.

**What it teaches.** The continued Rankin–Selberg function divided by `Λ(2w)` is, right of `Re w = 1`, the Mellin transform
of the wave's mean square `F(y) = ∫₀¹ |ψ(x + iy)|² dx` along horizontal lines: the symmetric square is read off the
distribution of the wave's mass in height, which is what the incomplete Eisenstein series test.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex Asymptotics RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- On the real ray, `Ic ψ σ = 2 R(σ)/Λ(2σ)`. -/
theorem Ic_real (hw : HeckeWave ψ s lam) {σ : ℝ} (hσ : 1 < σ) :
    Ic ψ σ = 2 * hw.rsR σ / completedRiemannZeta (2 * σ) := by
  obtain ⟨hc, hΛ⟩ := completedZeta_two_mul_re (σ := σ) (by linarith)
  have hne : completedRiemannZeta (2 * σ) ≠ 0 := by
    rw [hΛ]; exact_mod_cast hc.ne'
  rw [hw.rsR_eq hσ, show ∀ X : ℂ, 2 * (completedRiemannZeta (2 * σ) * X) / completedRiemannZeta (2 * σ) = 2 * X
    from fun X => by field_simp]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y : ℝ => y ^ (σ - 2) * Fr ψ y :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y (hy : 0 < y) =>
      mul_nonneg (Real.rpow_nonneg hy.le _) (Fr_nonneg y))
  have e1 : Ic ψ σ = ((∫ y in Ioi (0 : ℝ), y ^ (σ - 2) * Fr ψ y : ℝ) : ℂ) := by
    rw [Ic, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    push_cast
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hy.le]
  rw [e1, integral_eq_lintegral_of_nonneg_ae hnn (integrableOn_rpow_Fr hw hσ).aestronglyMeasurable]
  have e2 : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2) * Fr ψ y) =
      2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z := by
    rw [shimura_unfold hw.smooth hw.inv hw.odd σ]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), ofReal_Fr hw hy]
  rw [e2, ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  push_cast
  ring

/-- `Ic` is the Mellin transform of `y⁻¹ F(y)`. -/
theorem Ic_eq_mellin (w : ℂ) : Ic ψ w = mellin (fun y : ℝ => ((y⁻¹ * Fr ψ y : ℝ) : ℂ)) w := by
  rw [Ic, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [smul_eq_mul, show w - 2 = (w - 1) - 1 by ring, Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  push_cast
  field_simp

/-- **`Ic` is holomorphic on `Re w > 1`.** -/
theorem differentiableAt_Ic (hw : HeckeWave ψ s lam) {w : ℂ} (hw1 : 1 < w.re) : DifferentiableAt ℂ (Ic ψ) w := by
  obtain ⟨B, -, hB⟩ := Fr_le hw
  obtain ⟨D, -, hD⟩ := Fr_le_decay hw
  have e : Ic ψ = mellin (fun y : ℝ => ((y⁻¹ * Fr ψ y : ℝ) : ℂ)) := funext Ic_eq_mellin
  rw [e]
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 2 * π) (b := 1) (by positivity) ?_ ?_ ?_ hw1
  · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_inv₀.mono fun y (hy : 0 < y) => ne_of_gt hy).mul (continuousOn_Fr hw))
  · refine IsBigO.of_bound (D ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hy0.le) (Fr_nonneg y)),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc y⁻¹ * Fr ψ y ≤ y⁻¹ * (D ^ 2 * (y * Real.exp (-(2 * π) * y))) :=
          mul_le_mul_of_nonneg_left (hD y hy) (inv_nonneg.2 hy0.le)
      _ = D ^ 2 * Real.exp (-(2 * π) * y) := by field_simp
  · refine IsBigO.of_bound (B ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hy.le) (Fr_nonneg y)),
      Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.2 hy.le)]
    calc y⁻¹ * Fr ψ y ≤ y⁻¹ * B ^ 2 := mul_le_mul_of_nonneg_left (hB y hy) (inv_nonneg.2 hy.le)
      _ = B ^ 2 * y⁻¹ := mul_comm _ _

theorem completedZeta_two_mul_ne {w : ℂ} (hw : 1 / 2 ≤ w.re) : completedRiemannZeta (2 * w) ≠ 0 :=
  RH.WaveSystem.completedZeta_ne_zero_of_one_le_re (by simp; linarith)

/-- **The unfolding at complex `w`**: `∫₀^∞ y^{w−2} F(y) dy = 2 R(w)/Λ(2w)` on `Re w > 1`. -/
theorem Ic_eq_rsR (hw : HeckeWave ψ s lam) {w : ℂ} (hw1 : 1 < w.re) :
    Ic ψ w = 2 * hw.rsR w / completedRiemannZeta (2 * w) := by
  set U : Set ℂ := {c | 1 < c.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (Ic ψ) U :=
    DifferentiableOn.analyticOnNhd (fun c hc => (differentiableAt_Ic hw hc).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun c => 2 * hw.rsR c / completedRiemannZeta (2 * c)) U := by
    refine DifferentiableOn.analyticOnNhd (fun c (hc : 1 < c.re) => ?_) hUo
    have hc0 : c ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc; linarith
    have hc1 : c ≠ 1 := fun h => by rw [h, Complex.one_re] at hc; linarith
    have h2c0 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc0
    have h2c1 : 2 * c ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    refine (((hw.differentiableAt_rsR hc0 hc1).const_mul 2).div
      ((differentiableAt_completedZeta h2c0 h2c1).comp c ((differentiableAt_id).const_mul 2))
      (completedZeta_two_mul_ne (by linarith))).differentiableWithinAt
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ c in 𝓝[≠] (2 : ℂ), Ic ψ c = 2 * hw.rsR c / completedRiemannZeta (2 * c) := by
    set u : ℕ → ℂ := fun n => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
    have ht : Tendsto u atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
        have h1 := (Complex.continuous_ofReal.tendsto (2 : ℝ)).comp h0
        rw [Complex.ofReal_ofNat] at h1
        exact h1
      · simp only [hu, mem_compl_iff, mem_singleton_iff]
        intro h
        have h' : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by exact_mod_cast h
        have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hσ : 1 < 2 + 1 / ((n : ℝ) + 1) := by linarith
    exact Ic_real hw hσ
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hpre h2 hfreq hw1

/-- `‖R(w)/Λ(2w)‖ ≤ ½ ∫₀^∞ y^{Re w − 2} F(y) dy` on `Re w > 1`. -/
theorem norm_rsR_div_le (hw : HeckeWave ψ s lam) {w : ℂ} (hw1 : 1 < w.re) :
    ‖hw.rsR w / completedRiemannZeta (2 * w)‖ ≤ (∫ y in Ioi (0 : ℝ), y ^ (w.re - 2) * Fr ψ y) / 2 := by
  have e : hw.rsR w / completedRiemannZeta (2 * w) = Ic ψ w / 2 := by
    rw [Ic_eq_rsR hw hw1]; ring
  rw [e, norm_div, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_Ic_le w) (by norm_num)

end RH.QueEisenstein
