import Vendor.Whole.Dec30.QueEisenstein.MellinProfile

/-!
# The unfolded Eisenstein test as an integral over the vertical line `Re w = σ`

For a Hecke wave `ψ` with coefficients `a_n(y)` let `F(y) = Σ_n |a_n(y)|²` (`Fr`). The unfolded test
`∫₀^∞ y⁻² h(y) F(y) dy` (`unfolded`, `AfterSymSq.lean`) is, by Mellin inversion of `h` on the line `σ` and Fubini,
`(1/2π) ∫ ĥ(σ + it) Ic(σ + it) dt` with `Ic(w) = ∫₀^∞ y^{w−2} F(y) dy` (`unfolded_eq_line`, for every `σ > 1`).

**Hits used by name.**
* `RH.BilliardBound.HeckeWave.bounded` (`|ψ| ≤ B` on `ℍ`), `HeckeWave.cusp_decay` (`|ψ(x + iy)| ≤ D √y e^{−πy}` for
  `y ≥ 1`), `sum_fc_sq_le` (Parseval bound), `HeckeWave.lintegral_lt_top` (`2∫_tile |ψ|² E(·, σ) < ∞` for `σ > 1`)
  (`Vendor/Whole/Dec22/HartnollAdelic/RankinAverage.lean`); `shimura_unfold`, `two_mul_lintegral_half`, `slice_odd`
  (`ShimuraIntegral.lean`); `slice`, `fc`, `slice_periodic`, `contDiff_slice` (`Whittaker.lean`).
* `unfolded` (`AfterSymSq.lean`); `profOf`, `h_inversion` (`MellinProfile.lean`); `RH.WaveSystem.TrackD2.integrable_hhat_line`,
  `differentiable_hhat` (`TrackD2/Transform.lean`). Mathlib: `integral_integral_swap`, `Integrable.mul_prod`,
  `continuous_parametric_integral_of_continuous`.

**New.** `Fr`, `F_eq_ofReal` (Parseval on half a period), `Fr_le` (`F ≤ B²`), `Fr_le_decay` (`F ≤ D² y e^{−2πy}`, `y ≥ 1`),
`continuousOn_Fr` (through `u ↦ F(e^u)`, a parametric integral of a function continuous on all of `ℝ²`),
`integrableOn_rpow_Fr`, `Ic`, `norm_Ic_le`, `unfolded_toReal`, **`unfolded_eq_line`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof RH.WaveSystem
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- `F(y) = Σ_n |a_n(y)|²`, as a real number. -/
def Fr (ψ : ℂ → ℂ) (y : ℝ) : ℝ := (∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2).toReal

/-- `Ic(w) = ∫₀^∞ y^{w−2} F(y) dy`. -/
def Ic (ψ : ℂ → ℂ) (w : ℂ) : ℂ := ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (w - 2) * (Fr ψ y : ℂ)

/-- **Parseval on half a period**: `F(y) = 2 ∫₀^{½} |ψ(x + iy)|² dx`. -/
theorem F_eq_ofReal (hw : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 =
      ENNReal.ofReal (2 * ∫ x in Icc (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) := by
  have hslice : Continuous (slice ψ y) := (contDiff_slice hw.smooth hy).continuous
  have hev : ∀ x, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖ := fun x => by rw [slice_odd hw.odd hy, norm_neg]
  rw [← two_mul_lintegral_half hslice (slice_periodic hw.inv hy) hev]
  simp only [show ∀ x : ℝ, ψ ((x : ℂ) + (y : ℂ) * I) = slice ψ y x from fun x => rfl]
  have hc : Continuous fun x : ℝ => ‖slice ψ y x‖ ^ 2 := (continuous_norm.comp hslice).pow 2
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc) (ae_of_all _ fun x => by positivity),
    setLIntegral_congr Ioo_ae_eq_Icc.symm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem Fr_eq (hw : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) :
    Fr ψ y = 2 * ∫ x in Icc (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
  rw [Fr, F_eq_ofReal hw hy, ENNReal.toReal_ofReal]
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Icc fun x _ => by positivity)

theorem Fr_nonneg (y : ℝ) : 0 ≤ Fr ψ y := ENNReal.toReal_nonneg

theorem F_ne_top (hw : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) : ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 ≠ ⊤ := by
  rw [F_eq_ofReal hw hy]; exact ENNReal.ofReal_ne_top

theorem ofReal_Fr (hw : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (Fr ψ y) = ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 :=
  ENNReal.ofReal_toReal (F_ne_top hw hy)

/-- `F ≤ B²` on every line. -/
theorem Fr_le (hw : HeckeWave ψ s lam) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y → Fr ψ y ≤ B ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := hw.bounded
  refine ⟨B, hB0, fun y hy => ?_⟩
  have h := sum_fc_sq_le hw.smooth hw.inv hw.odd hy (M := B)
    (fun x => hB ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩)
  exact (ENNReal.toReal_le_toReal (F_ne_top hw hy) ENNReal.ofReal_ne_top).2 h |>.trans
    (by rw [ENNReal.toReal_ofReal (sq_nonneg B)])

/-- `F(y) ≤ D² y e^{−2πy}` for `y ≥ 1`. -/
theorem Fr_le_decay (hw : HeckeWave ψ s lam) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ, 1 ≤ y → Fr ψ y ≤ D ^ 2 * (y * Real.exp (-(2 * π) * y)) := by
  obtain ⟨D, hD0, hD⟩ := hw.cusp_decay
  refine ⟨D, hD0, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have h := sum_fc_sq_le hw.smooth hw.inv hw.odd hy0 (M := D * (√y * Real.exp (-π * y))) (fun x => hD x y hy)
  have e1 : Real.exp (-π * y) ^ 2 = Real.exp (-(2 * π) * y) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e : (D * (√y * Real.exp (-π * y))) ^ 2 = D ^ 2 * (y * Real.exp (-(2 * π) * y)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hy0.le, e1]
  rw [← e]
  exact (ENNReal.toReal_le_toReal (F_ne_top hw hy0) ENNReal.ofReal_ne_top).2 h |>.trans
    (by rw [ENNReal.toReal_ofReal (sq_nonneg _)])

/-- **`F` is continuous on `(0, ∞)`**: `u ↦ F(e^u)` is a parametric integral of a function continuous on `ℝ²`. -/
theorem continuousOn_Fr (hw : HeckeWave ψ s lam) : ContinuousOn (Fr ψ) (Ioi 0) := by
  have hψ : ContinuousOn ψ upper := (contDiffOn_infty.2 hw.smooth).continuousOn
  have hf : Continuous fun p : ℝ × ℝ => ‖ψ ((p.2 : ℂ) + ((Real.exp p.1 : ℝ) : ℂ) * I)‖ ^ 2 := by
    refine (continuous_norm.comp (hψ.comp_continuous (by fun_prop) fun p => ?_)).pow 2
    show 0 < ((p.2 : ℂ) + ((Real.exp p.1 : ℝ) : ℂ) * I).im
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact Real.exp_pos _
  have hG : Continuous fun u : ℝ => 2 * ∫ x in Icc (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + ((Real.exp u : ℝ) : ℂ) * I)‖ ^ 2 :=
    continuous_const.mul (continuous_parametric_integral_of_continuous (f := fun (u x : ℝ) =>
      ‖ψ ((x : ℂ) + ((Real.exp u : ℝ) : ℂ) * I)‖ ^ 2) hf isCompact_Icc)
  refine (hG.comp_continuousOn (Real.continuousOn_log.mono fun y (hy : 0 < y) => ne_of_gt hy)).congr fun y hy => ?_
  simp only [Function.comp, Real.exp_log (show (0 : ℝ) < y from hy)]
  exact Fr_eq hw hy

/-- `y^{σ−2} F(y)` is integrable on `(0, ∞)` for `σ > 1`. -/
theorem integrableOn_rpow_Fr (hw : HeckeWave ψ s lam) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun y : ℝ => y ^ (σ - 2) * Fr ψ y) (Ioi 0) := by
  have hfin := hw.lintegral_lt_top hσ
  rw [shimura_unfold hw.smooth hw.inv hw.odd σ] at hfin
  refine ⟨((continuous_id.continuousOn.rpow_const fun y (hy : y ∈ Ioi (0 : ℝ)) => Or.inl (ne_of_gt hy)).mul
    (continuousOn_Fr hw)).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_) hfin
  rw [Real.enorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (Fr_nonneg y)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), ofReal_Fr hw hy]

theorem norm_cpow_Fr {w : ℂ} {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (w - 2) * (Fr ψ y : ℂ)‖ = y ^ (w.re - 2) * Fr ψ y := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_real, Real.norm_of_nonneg (Fr_nonneg y)]
  simp

theorem integrableOn_cpow_Fr (hw : HeckeWave ψ s lam) {w : ℂ} (hw1 : 1 < w.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 2) * (Fr ψ y : ℂ)) (Ioi 0) := by
  refine (integrableOn_rpow_Fr hw hw1).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _
    fun y (hy : 0 < y) => (norm_cpow_Fr hy).le))
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul (fun y (hy : 0 < y) => ?_) (Complex.continuous_ofReal.comp_continuousOn (continuousOn_Fr hw))
  exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
    (Or.inl (by simpa using hy))).continuousWithinAt

/-- `‖Ic(w)‖ ≤ Ic(Re w)` for `Re w > 1`. -/
theorem norm_Ic_le (w : ℂ) :
    ‖Ic ψ w‖ ≤ ∫ y in Ioi (0 : ℝ), y ^ (w.re - 2) * Fr ψ y := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => norm_cpow_Fr hy

/-- **The unfolded test in real numbers**: `∫₀^∞ y⁻² h(y) F(y) dy`. -/
theorem unfolded_toReal (hw : HeckeWave ψ s lam) {h : ℝ → ℝ} (hh : TestProfile h) :
    (unfolded ψ h).toReal = ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ * h y * Fr ψ y := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y : ℝ => (y ^ 2)⁻¹ * h y * Fr ψ y :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y _ =>
      mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg y)) (hh.nonneg y)) (Fr_nonneg y))
  have hm : AEStronglyMeasurable (fun y : ℝ => (y ^ 2)⁻¹ * h y * Fr ψ y) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun y (hy : 0 < y) => by positivity).mul
      hh.cont.continuousOn).mul (continuousOn_Fr hw)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, unfolded]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (sq_nonneg y)) (hh.nonneg y)),
    ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg y)), ofReal_Fr hw hy]

end RH.QueEisenstein
