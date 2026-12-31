import Vendor.Whole.Dec30.WaveSystem.TrackL3.Bound

/-!
# Track L3, module 7: the winding of `φ` from `t = 0`

Wave plan, section "L6: Selberg's even count", step 3 (L6c). Found-table: `Uniform.lean`.

**Tree hits used by name here.** Module 4: `phase_re`, `phase_integral`, `continuousAt_phase`; Mathlib:
`completedRiemannZeta_eq` (`Λ = Λ₀ − 1/s − 1/(1 − s)`), `differentiable_completedZeta₀`, `logDeriv_congr_nhds`, `logDeriv_div`,
`MeasureTheory.restrict_compl_singleton`, `Measure.integrableOn_of_bounded`.

**Here.**
* `Gres w = (w − 1)Λ₀(w) − (w − 1)/w + 1`, the function `(w − 1)Λ(w)` continued through the pole: `Gres_eq` (`Λ = Gres/(w − 1)`
  off `0, 1`), `Gres_one` (`= 1`, the residue).
* `logDeriv_Lam_eq_Gres`: near `1`, `Λ′/Λ(w) = Gres′/Gres(w) − 1/(w − 1)`; on `Re w = 1` the pole term `1/(iu)` is imaginary, so
  **`Re Λ′/Λ(1 + iu)` stays bounded as `u → 0`** (`phase_bound_zero`: `|−φ′/φ(½ + it)| ≤ M` on `0 < t ≤ 1`).
* **`phase_integral_zero`**: `∫_0^T −φ′/φ(½ + it) dt ≤ C T log T` for every `T ≥ 8`, with integrability on `[0, T]` (the form of
  (B) in the brief).

**What it teaches.** At `t = 0` the scattering phase passes through `φ(½) = −1` smoothly: the pole of `Λ(1 + 2it)` at `t = 0`
turns the phase by a purely imaginary `1/(2it)` in the log-derivative, which does not wind. So the winding of `φ` starts from
a finite rate at the bottom `¼` of the continuous spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex Set Filter MeasureTheory
open scoped Topology Real Interval
open RH.TriangleGeometric.Scattering (Lam phi)

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

/-! ## 1. `(w − 1)Λ(w)` through the pole -/

/-- `(w − 1)Λ(w)` continued through `w = 1`. -/
def Gres (w : ℂ) : ℂ := (w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1

theorem Gres_eq {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : Lam w = Gres w / (w - 1) := by
  have h1' : w - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  show completedRiemannZeta w = _
  rw [completedRiemannZeta_eq, Gres]
  field_simp
  ring

theorem Gres_one : Gres 1 = 1 := by simp [Gres]

theorem differentiableAt_Gres {w : ℂ} (h0 : w ≠ 0) : DifferentiableAt ℂ Gres w := by
  have hΛ : DifferentiableAt ℂ completedRiemannZeta₀ w := differentiable_completedZeta₀ w
  unfold Gres
  fun_prop (disch := assumption)

theorem continuousAt_logDeriv_Gres : ContinuousAt (logDeriv Gres) 1 := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ Gres ({0}ᶜ : Set ℂ) := fun w hw => (differentiableAt_Gres hw).differentiableWithinAt
  have han : AnalyticAt ℂ Gres 1 := (hd.analyticOnNhd hU) 1 (by simp)
  show ContinuousAt (fun w => deriv Gres w / Gres w) 1
  exact han.deriv.continuousAt.div han.continuousAt (by rw [Gres_one]; exact one_ne_zero)

/-- Near the pole: `Λ′/Λ(w) = Gres′/Gres(w) − 1/(w − 1)`. -/
theorem logDeriv_Lam_eq_Gres {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (hG : Gres w ≠ 0) :
    logDeriv Lam w = logDeriv Gres w - 1 / (w - 1) := by
  have hev : Lam =ᶠ[𝓝 w] fun v => Gres v / (v - 1) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with v hv0 hv1
    exact Gres_eq hv0 hv1
  have h1' : w - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_div (g := fun v : ℂ => v - 1) w hG h1' (differentiableAt_Gres h0)
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v - 1) w)]
  congr 1
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

/-! ## 2. The winding rate near `t = 0` -/

/-- **`−φ′/φ(½ + it)` is bounded on `0 < t ≤ 1`.** -/
theorem phase_bound_zero : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    |(-logDeriv phi ((1 / 2 : ℂ) + t * I)).re| ≤ M := by
  -- near the pole
  obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousAt_iff.1 continuousAt_logDeriv_Gres 1 one_pos
  have hGc : ContinuousAt Gres 1 := (differentiableAt_Gres one_ne_zero).continuousAt
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousAt_iff.1 hGc (1 / 2) (by norm_num)
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  set K₁ : ℝ := ‖logDeriv Gres 1‖ + 1 with hK₁
  have hnear : ∀ u : ℝ, 0 < u → u < δ → |(logDeriv Lam (1 + u * I)).re| ≤ K₁ := by
    intro u hu huδ
    set w : ℂ := 1 + u * I with hw
    have hd : dist w 1 < δ := by
      rw [dist_eq_norm, hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu]
      exact huδ
    have hw0 : w ≠ 0 := (one_add_ne hu.ne').1
    have hw1 : w ≠ 1 := (one_add_ne hu.ne').2
    have hG : Gres w ≠ 0 := by
      intro h
      have := hc₂ (lt_of_lt_of_le hd (min_le_right _ _))
      rw [h, Gres_one, dist_eq_norm] at this
      norm_num at this
    rw [logDeriv_Lam_eq_Gres hw0 hw1 hG]
    have hpole : (1 / (w - 1)).re = 0 := by
      rw [hw, add_sub_cancel_left, one_div, Complex.inv_re]
      simp
    rw [Complex.sub_re, hpole, sub_zero]
    have h1 := hc₁ (lt_of_lt_of_le hd (min_le_left _ _))
    rw [dist_eq_norm] at h1
    calc |(logDeriv Gres w).re| ≤ ‖logDeriv Gres w‖ := Complex.abs_re_le_norm _
      _ ≤ ‖logDeriv Gres w - logDeriv Gres 1‖ + ‖logDeriv Gres 1‖ := norm_le_norm_sub_add _ _
      _ ≤ K₁ := by rw [hK₁]; linarith
  -- away from the pole: a compact interval
  have hcomp : ContinuousOn (fun t : ℝ => (logDeriv Lam (1 + 2 * t * I)).re) (Icc (δ / 2 / 2) 1) := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    exact (continuousAt_phase htp.ne').continuousWithinAt
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
  refine ⟨4 * max K₁ K₂, by positivity, fun t ht0 ht1 => ?_⟩
  rw [phase_re ht0.ne', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases h : 2 * t < δ
  · have e : (1 + 2 * (t : ℂ) * I) = 1 + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [e]
    exact (hnear (2 * t) (by linarith) h).trans (le_max_left _ _)
  · have hmem : t ∈ Icc (δ / 2 / 2) 1 := ⟨by linarith, ht1⟩
    have := hK₂ t hmem
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

/-! ## 3. (B) from `t = 0` -/

theorem continuousOn_phase_full :
    ContinuousOn (fun t : ℝ => (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re) {0}ᶜ := by
  intro t ht
  have ht0 : t ≠ 0 := ht
  have hc : ContinuousAt (fun t : ℝ => 4 * (logDeriv Lam (1 + 2 * t * I)).re) t :=
    continuousAt_const.mul (continuousAt_phase ht0)
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [eventually_ne_nhds ht0] with s hs
  exact (phase_re hs).symm

/-- **(B) from `t = 0`**: for every `T ≥ 8`, `t ↦ −φ′/φ(½ + it)` is integrable on `[0, T]` and
`∫_0^T −φ′/φ(½ + it) dt ≤ C T log T`. -/
theorem phase_integral_zero : ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    IntervalIntegrable (fun t : ℝ => (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re ≤ C * T * Real.log T := by
  obtain ⟨Cp, hCp⟩ := phase_integral
  obtain ⟨M, hM0, hM⟩ := phase_bound_zero
  set ψ : ℝ → ℝ := fun t => (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re with hψdef
  have hmeas : AEStronglyMeasurable ψ volume := by
    have h := continuousOn_phase_full.aestronglyMeasurable (μ := volume) (measurableSet_singleton (0 : ℝ)).compl
    rwa [MeasureTheory.restrict_compl_singleton] at h
  have hi01 : IntervalIntegrable ψ volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact hM t ht.1 ht.2
  refine ⟨|M| + |Cp|, fun T hT => ?_⟩
  obtain ⟨hi1T, hb⟩ := hCp T hT
  refine ⟨hi01.trans hi1T, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1T]
  have h01 : ∫ t in (0 : ℝ)..1, ψ t ≤ M := by
    have hm := intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1) hi01
      (intervalIntegrable_const (c := M)) ?_
    · rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (MeasureTheory.Measure.ae_ne volume (0 : ℝ))] with t h ht
      exact (le_abs_self _).trans (hM t (lt_of_le_of_ne h.1 (Ne.symm ht)) h.2)
  have hb' : ∫ t in (1 : ℝ)..T, ψ t ≤ Cp * T * Real.log T := hb
  have hlogT1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hTlog : 1 ≤ T * Real.log T := by nlinarith
  have hCpb : Cp * T * Real.log T ≤ |Cp| * (T * Real.log T) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hMb : M ≤ |M| * (T * Real.log T) := (le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg _) hTlog)
  nlinarith

end RH.WaveSystem.TrackL3
