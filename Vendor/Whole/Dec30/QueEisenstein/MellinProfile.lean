import Vendor.Whole.Dec30.WaveSystem.TrackD1.Mellin
import Vendor.Whole.Dec30.QueEisenstein.ProfileApprox

/-!
# A smooth profile as a wave-system profile: its Mellin transform, inversion and decay

`MellinShift` (`Vendor/Whole/Dec25/LimitsAreArea/AfterSymSq.lean`) is written with Mathlib's `mellin (fun y => (h y : ℂ))`
at `−w`. The wave system writes the same transform as `hhat P w = ∫ k(u) e^{−wu} du` of a `Profile` `k(u) = h(e^u)`
(`Vendor/Whole/Dec30/WaveSystem/Profile.lean`), with inversion and decay already proved there. This module is the join.

**Hits used by name.**
* `RH.WaveSystem.Profile`, `Profile.h`, `Profile.lap`, `hhat` (`WaveSystem/Profile.lean`).
* `RH.WaveSystem.TrackD1.integral_h_cpow` (`∫_{y>0} y⁻² h(y) y^w dy = ĥ(1 − w)`), `h_eq_integral` (Mellin inversion on
  heights) (`TrackD1/Inner.lean`, `TrackD1/Mellin.lean`).
* `RH.WaveSystem.TrackD2.norm_hhat_le` (`‖ĥ(σ + it)‖ ≤ C/(1 + t²)` uniformly on `a ≤ σ ≤ b`), `hhat_lap`
  (`ĥ_{P.lap}(s) = s(1 − s) ĥ(s)`), `differentiable_hhat`, `integrable_hhat_line` (`TrackD2/Transform.lean`).
* `SmoothProfile`, `profMean` (`AfterSymSq.lean`); `exists_Icc_of_testProfile` (`ProfileApprox.lean`).

**New.** `profOf h` (the profile `u ↦ h(e^u)`), `profOf_h`, **`mellin_eq_hhat`** (`M h(−w) = ĥ(w)`), `h_inversion`,
**`hhat_one_eq`** (`ĥ(1) = ∫₀^∞ y⁻² h = profMean h`), **`norm_hhat_le_cube`** (`‖ĥ(σ + it)‖ ≤ C/(1 + t²)³` on `a ≤ σ ≤ b`,
by applying `hhat_lap` twice).

**What it teaches.** The residue term of the Eisenstein part, `profMean h`, is the transform at `w = 1`, and the decay of the
transform on vertical lines, as fast as the profile is smooth, is what pays for the polynomial growth of the symmetric
square in the critical strip.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.GravityLaw.LimitsAreAreaProof RH.WaveSystem
open scoped ENNReal Topology ContDiff Real

/-- The profile `u ↦ h(e^u)` of a smooth test profile. -/
def profOf (h : ℝ → ℝ) (hs : SmoothProfile h) : Profile where
  k := fun u => ((h (Real.exp u) : ℝ) : ℂ)
  smooth := ofRealCLM.contDiff.comp (hs.smooth.comp Real.contDiff_exp)
  compact := by
    obtain ⟨a, b, ha, -, hz⟩ := exists_Icc_of_testProfile hs.test
    refine HasCompactSupport.intro (isCompact_Icc (a := Real.log a) (b := Real.log b)) fun u hu => ?_
    have : Real.exp u ∉ Icc a b := fun hm => hu
      ⟨by rw [Real.log_le_iff_le_exp ha]; exact hm.1,
       by rw [Real.le_log_iff_exp_le (lt_of_lt_of_le ha (hm.1.trans hm.2))]; exact hm.2⟩
    simp [hz _ this]

theorem profOf_h {h : ℝ → ℝ} (hs : SmoothProfile h) {y : ℝ} (hy : 0 < y) : (profOf h hs).h y = (h y : ℂ) := by
  simp [Profile.h, profOf, Real.exp_log hy]

/-- **`M h(−w) = ĥ(w)`**: Mathlib's Mellin transform of the profile at `−w` is the wave system's transform at `w`. -/
theorem mellin_eq_hhat {h : ℝ → ℝ} (hs : SmoothProfile h) (w : ℂ) :
    mellin (fun y => (h y : ℂ)) (-w) = hhat (profOf h hs) w := by
  have e := TrackD1.integral_h_cpow (profOf h hs) (1 - w)
  rw [sub_sub_cancel] at e
  rw [← e, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
  simp only [profOf_h hs hy, smul_eq_mul, Complex.real_smul]
  have hc : (y : ℂ) ^ (-w - 1) = (y : ℂ) ^ (1 - w) / (y : ℂ) ^ (2 : ℂ) := by
    rw [← Complex.cpow_sub _ _ hy0]; ring_nf
  rw [hc, Complex.cpow_two]
  push_cast
  field_simp

/-- **Mellin inversion of the profile on every line.** -/
theorem h_inversion {h : ℝ → ℝ} (hs : SmoothProfile h) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    (h y : ℂ) = (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat (profOf h hs) ((σ : ℂ) + t * I) * (y : ℂ) ^ ((σ : ℂ) + t * I) := by
  rw [← profOf_h hs hy]
  exact TrackD1.h_eq_integral (profOf h hs) σ hy

/-- **The transform at `1` is the mean**: `ĥ(1) = ∫₀^∞ y⁻² h(y) dy = profMean h`. -/
theorem hhat_one_eq {h : ℝ → ℝ} (hs : SmoothProfile h) :
    hhat (profOf h hs) 1 = (((profMean h).toReal : ℝ) : ℂ) := by
  have e := TrackD1.integral_h_cpow (profOf h hs) 0
  rw [sub_zero] at e
  rw [← e]
  have hint : ∫ y in Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • ((profOf h hs).h y * (y : ℂ) ^ (0 : ℂ)) =
      ∫ y in Ioi (0 : ℝ), (((y ^ 2)⁻¹ * h y : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [profOf_h hs hy, Complex.cpow_zero, mul_one, Complex.real_smul]
    push_cast; ring
  rw [hint, integral_complex_ofReal, profMean]
  congr 1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y : ℝ => (y ^ 2)⁻¹ * h y :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy =>
      mul_nonneg (inv_nonneg.2 (sq_nonneg y)) (hs.test.nonneg y))
  have hm : AEStronglyMeasurable (fun y : ℝ => (y ^ 2)⁻¹ * h y) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_pow 2).measurable.inv.mul hs.test.cont.measurable).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg y))]

/-- **`ĥ` decays like `(1 + t²)⁻³` on every vertical strip.** -/
theorem norm_hhat_le_cube (P : Profile) (a b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖hhat P ((σ : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) ^ 3 := by
  obtain ⟨C₀, hC₀, h₀⟩ := TrackD2.norm_hhat_le P a b
  obtain ⟨C₂, hC₂, h₂⟩ := TrackD2.norm_hhat_le P.lap.lap a b
  set M : ℝ := |a| + |b| with hM
  refine ⟨max (4 * C₂) (C₀ * (2 * M ^ 2 + 2 * M + 3) ^ 2), le_max_of_le_left (by positivity), fun σ hσ t => ?_⟩
  set s : ℂ := (σ : ℂ) + t * I with hsdef
  have hσM : |σ| ≤ M := by
    rw [hM]; rcases le_total 0 σ with h | h
    · rw [abs_of_nonneg h]; linarith [hσ.2, le_abs_self b, abs_nonneg a]
    · rw [abs_of_nonpos h]; linarith [hσ.1, neg_abs_le a, abs_nonneg b]
  have hσ2 : σ ^ 2 - σ ≤ M ^ 2 + M := by nlinarith [abs_le.1 hσM, sq_abs σ, abs_nonneg σ]
  have hlap : hhat P.lap.lap s = (s * (1 - s)) ^ 2 * hhat P s := by
    rw [TrackD2.hhat_lap, TrackD2.hhat_lap]; ring
  have ht0 : 0 < 1 + t ^ 2 := by positivity
  by_cases ht : 2 * M ^ 2 + 2 * M + 2 ≤ t ^ 2
  · have hre : (s * (1 - s)).re = t ^ 2 + σ - σ ^ 2 := by
      simp only [hsdef, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hge : (1 + t ^ 2) / 2 ≤ ‖s * (1 - s)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [hre]; nlinarith
    have hsq : ((1 + t ^ 2) / 2) ^ 2 ≤ ‖s * (1 - s)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    have h2 := h₂ σ hσ t
    rw [hlap, norm_mul, norm_pow] at h2
    have hpos : 0 < ‖s * (1 - s)‖ ^ 2 := lt_of_lt_of_le (by positivity) hsq
    calc ‖hhat P s‖ ≤ C₂ / (1 + t ^ 2) / ‖s * (1 - s)‖ ^ 2 := by
          rw [le_div_iff₀ hpos]; linarith [mul_comm (‖s * (1 - s)‖ ^ 2) ‖hhat P s‖]
      _ ≤ C₂ / (1 + t ^ 2) / ((1 + t ^ 2) / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 4 * C₂ / (1 + t ^ 2) ^ 3 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at ht
    have h0 := h₀ σ hσ t
    have hb : (1 + t ^ 2) ^ 2 ≤ (2 * M ^ 2 + 2 * M + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ‖hhat P s‖ ≤ C₀ / (1 + t ^ 2) := h0
      _ = C₀ * (1 + t ^ 2) ^ 2 / (1 + t ^ 2) ^ 3 := by field_simp
      _ ≤ C₀ * (2 * M ^ 2 + 2 * M + 3) ^ 2 / (1 + t ^ 2) ^ 3 := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end RH.QueEisenstein
