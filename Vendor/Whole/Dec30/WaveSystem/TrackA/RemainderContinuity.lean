import Vendor.Whole.Dec30.WaveSystem.TrackA.ThetaPairs

/-!
# Track A, 5: the remainder theta is continuous in the point and the time together

**Tree hits used by name.** `RH.Paths.Scattering.latExp`, `norm_cexp_latExp`, `summable_gauss` (`EisensteinTheta.lean`);
`rSeries`, `rTheta_eq`, `pt` (`TrackA/ThetaSplit.lean`). Mathlib: `continuousOn_tsum`, `Continuous.upperHalfPlaneMk`,
`UpperHalfPlane.continuous_re`, `continuous_im`.

**Here.** Near a point `(z₀, t₀)` (`t₀ > 0`) the mode `(m, k)` is at most `e^{−π (t₀/2)(y₀/2) m²} e^{−π (y₀/2)/(2t₀) k²}`, a
summable bound, so the series of the off-axis modes is a locally uniform limit of continuous functions:
* `continuousOn_rSeries`, **`continuousOn_rTheta₂`**: `(z, t) ↦ rTheta z t` is continuous on `ℍ × (0, ∞)`;
* `continuous_pt`, **`continuousOn_rTheta_pt`**: `(x, t) ↦ rTheta (x + iy) t` is continuous on `ℝ × (0, ∞)`.

**What is not here.** The parameter integrals built on this (`ConstantTerm`, `JointContinuity`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering
open UpperHalfPlane hiding I

theorem continuous_pt {y : ℝ} (hy : 0 < y) : Continuous (pt hy) :=
  Continuous.upperHalfPlaneMk (f := fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (by fun_prop) _

theorem continuousOn_mode (m k : ℤ) :
    ContinuousOn (fun q : ℍ × ℝ => cexp (latExp q.1 q.2 m k)) (univ ×ˢ Ioi 0) := by
  unfold latExp
  have him : Continuous fun q : ℍ × ℝ => q.1.im := UpperHalfPlane.continuous_im.comp continuous_fst
  have hre : Continuous fun q : ℍ × ℝ => q.1.re := UpperHalfPlane.continuous_re.comp continuous_fst
  have hdiv : ContinuousOn (fun q : ℍ × ℝ => q.1.im / q.2) (univ ×ˢ Ioi 0) :=
    him.continuousOn.div continuous_snd.continuousOn fun q hq => ne_of_gt hq.2
  have hR : ContinuousOn (fun q : ℍ × ℝ => (-(π * q.2 * q.1.im) * (m : ℝ) ^ 2 - π * (q.1.im / q.2) * (k : ℝ) ^ 2))
      (univ ×ˢ Ioi 0) :=
    (((continuous_const.mul continuous_snd).mul him).neg.mul continuous_const).continuousOn.sub
      ((continuousOn_const.mul hdiv).mul continuousOn_const)
  refine Complex.continuous_exp.comp_continuousOn ?_
  refine (Complex.continuous_ofReal.comp_continuousOn hR).add ?_
  exact (continuous_const.mul (Complex.continuous_ofReal.comp ((hre.mul continuous_const).mul
    continuous_const))).continuousOn

theorem continuousAt_rSeries {z₀ : ℍ} {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun q : ℍ × ℝ => rSeries q.1 q.2) (z₀, t₀) := by
  have hy₀ := z₀.im_pos
  set N : Set (ℍ × ℝ) := (UpperHalfPlane.im ⁻¹' Ioi (z₀.im / 2)) ×ˢ Ioo (t₀ / 2) (2 * t₀) with hN
  have hNo : IsOpen N := (isOpen_Ioi.preimage UpperHalfPlane.continuous_im).prod isOpen_Ioo
  have hmem : (z₀, t₀) ∈ N := ⟨show z₀.im / 2 < z₀.im by linarith, by constructor <;> linarith⟩
  have hNsub : N ⊆ univ ×ˢ Ioi 0 := fun q hq => ⟨trivial, show 0 < q.2 by linarith [hq.2.1]⟩
  set a : ℝ := (t₀ / 2) * (z₀.im / 2)
  set b : ℝ := (z₀.im / 2) / (2 * t₀)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hu : Summable fun p : ℤ × ℤ => rexp (-π * a * (p.1 : ℝ) ^ 2) * rexp (-π * b * (p.2 : ℝ) ^ 2) :=
    (summable_gauss ha).mul_of_nonneg (summable_gauss hb) (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
  have hcont : ContinuousOn (fun q : ℍ × ℝ => rSeries q.1 q.2) N := by
    refine continuousOn_tsum (fun p => ?_) hu (fun p q hq => ?_)
    · by_cases h : p.1 * p.2 = 0
      · simp only [h, if_true]; exact continuousOn_const
      · simp only [h, if_false]; exact (continuousOn_mode p.1 p.2).mono hNsub
    · have hq1 : z₀.im / 2 < q.1.im := hq.1
      have hq2 : t₀ / 2 < q.2 := hq.2.1
      have hq3 : q.2 < 2 * t₀ := hq.2.2
      have hq0 : 0 < q.2 := by linarith
      split_ifs
      · simp only [norm_zero]; positivity
      · rw [norm_cexp_latExp]
        have h1 : a ≤ q.2 * q.1.im := mul_le_mul hq2.le hq1.le (by positivity) hq0.le
        have h2 : b ≤ q.1.im / q.2 := div_le_div₀ q.1.im_pos.le hq1.le hq0 hq3.le
        have e1 : rexp (-π * (q.2 * q.1.im) * (p.1 : ℝ) ^ 2) ≤ rexp (-π * a * (p.1 : ℝ) ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, sq_nonneg (p.1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg (p.1 : ℝ))])
        have e2 : rexp (-π * (q.1.im / q.2) * (p.2 : ℝ) ^ 2) ≤ rexp (-π * b * (p.2 : ℝ) ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, sq_nonneg (p.2 : ℝ), mul_le_mul_of_nonneg_right h2 (sq_nonneg (p.2 : ℝ))])
        exact mul_le_mul e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le
  exact hcont.continuousAt (hNo.mem_nhds hmem)

theorem continuousOn_rSeries : ContinuousOn (fun q : ℍ × ℝ => rSeries q.1 q.2) (univ ×ˢ Ioi 0) :=
  fun q hq => (continuousAt_rSeries (z₀ := q.1) (t₀ := q.2) hq.2).continuousWithinAt

/-- **`(z, t) ↦ rTheta z t` is continuous on `ℍ × (0, ∞)`.** -/
theorem continuousOn_rTheta₂ : ContinuousOn (fun q : ℍ × ℝ => rTheta q.1 q.2) (univ ×ˢ Ioi 0) := by
  have hsq : ContinuousOn (fun q : ℍ × ℝ => (((Real.sqrt (q.2 / q.1.im))⁻¹ : ℝ) : ℂ)) (univ ×ˢ Ioi 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ ?_ fun q hq => ?_)
    · exact (Real.continuous_sqrt.comp (continuous_snd.div (UpperHalfPlane.continuous_im.comp continuous_fst)
        fun q => q.1.im_pos.ne')).continuousOn
    · exact (Real.sqrt_pos.2 (div_pos hq.2 q.1.im_pos)).ne'
  refine (hsq.mul continuousOn_rSeries).congr fun q hq => ?_
  exact rTheta_eq q.1 hq.2

/-- **`(x, t) ↦ rTheta (x + iy) t` is continuous on `ℝ × (0, ∞)`.** -/
theorem continuousOn_rTheta_pt {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun q : ℝ × ℝ => rTheta (pt hy q.1) q.2) (univ ×ˢ Ioi 0) :=
  continuousOn_rTheta₂.comp (((continuous_pt hy).comp continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hq => ⟨trivial, hq.2⟩

end RH.WaveSystem.TrackA
