import Vendor.Whole.Dec30.WaveSystem.TrackG1.Orth

/-!
# Wave system, layer L5, Track G1, module 8: the exponential `1_{u<0} e^{(s̄₀ − ½)u}` and its Fourier transform

**Tree hits used by name** (found-table in module 1).
* `TrackF2/TransRep.lean`: `Rf`, `Rf_apply`; `TrackF2/Dilation.lean`: `dil`, `coeFn_dil`, `sqc`, `ae_comp_mul`.
* `TrackD2/Parseval.lean`: **`fourier_tilt`**; `TrackD2/Transform.lean`: `tilt`, `continuous_k`, `integrable_k`.
* `TrackB/HalfLine.lean`: `DmL2`, `mem_DmL2`; the pattern of `expFun`, `memLp_expFun`.
* Module 5: `profS`, `profL`, `coeFn_profL`, `sqc_mul_self`. Module 6: `ofRealProfile_k`, `inner_profL_ofReal`.
* Mathlib: `SchwartzMap.toLp_fourier_eq`, `Measure.integral_comp_mul_left`, `integral_integral_swap`,
  `Integrable.mul_prod`, `integral_exp_mul_complex_Iic`, `integral_Iic_eq_integral_Iio`,
  `ae_eq_zero_of_integral_contDiff_smul_eq_zero`.

**Here.** For `s₀` with `Re s₀ > ½`, `a = s̄₀ − ½` (`Re a > 0`):
* `resFun s₀ u = 1_{u<0} e^{a u}`, **`resL s₀`** its class in `L²(ℝ)`, `resL_mem_DmL2`, `resL_ne_zero`.
* `resE s₀ t = (2π)^{−½}/(a + it)`, `memLp_resE`.
* `dilP`, **`coeFn_Rf_profL`**: `(Rf k)(u) = (2π)^{−½} ĥ(iu) = (2π)^{−½} ∫ k(t) e^{−iut} dt`.
* **`inner_resL_Rf`** (Fubini): `⟪resL, Rf k⟫ = (2π)^{−½} ∫ k(t)/(s₀ − ½ − it) dt`; `inner_resE` gives the same for `resE`.
* **`Rf_symm_resL`**: `Rf⁻¹ resL = resE`, by the fundamental lemma on `ℝ` (Mathlib has no `L¹ ∩ L²` Fourier identity;
  the pairing with test functions replaces it).

**What is not here.** The contour for `resE · φ · ĥ` and the orthogonality (module 9).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open MeasureTheory Set Filter Complex
open scoped Topology Real ContDiff ComplexConjugate InnerProductSpace FourierTransform

open RH.WaveSystem.TrackB (L2R DmL2 mem_DmL2)
open RH.WaveSystem.TrackF2 (Rf dil sqc)
open RH.WaveSystem (Profile hhat)
open RH.WaveSystem.TrackD1 (ofRealProfile)

/-! ## 1. The exponential vector -/

/-- The exponent `a = s̄₀ − ½`. -/
def resA (s₀ : ℂ) : ℂ := conj s₀ - 1 / 2

theorem resA_re (s₀ : ℂ) : (resA s₀).re = s₀.re - 1 / 2 := by simp [resA]

theorem conj_resA (s₀ : ℂ) : conj (resA s₀) = s₀ - 1 / 2 := by
  have h : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [resA, map_sub, Complex.conj_conj, h]

/-- `u ↦ 1_{u<0} e^{a u}`. -/
def resFun (s₀ : ℂ) (u : ℝ) : ℂ := (Iio (0 : ℝ)).indicator (fun u : ℝ => cexp (resA s₀ * u)) u

theorem resFun_of_neg (s₀ : ℂ) {u : ℝ} (hu : u < 0) : resFun s₀ u = cexp (resA s₀ * u) :=
  Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu) _

theorem resFun_of_nonneg (s₀ : ℂ) {u : ℝ} (hu : 0 ≤ u) : resFun s₀ u = 0 :=
  Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from not_lt.mpr hu) _

theorem memLp_resFun {s₀ : ℂ} (hs : 1 / 2 < s₀.re) : MemLp (resFun s₀) 2 volume := by
  have hmeas : AEStronglyMeasurable (resFun s₀) volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Iio).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have e : (fun x => ‖resFun s₀ x‖ ^ 2) = (Iio (0 : ℝ)).indicator fun x => Real.exp ((2 * (s₀.re - 1 / 2)) * x) := by
    funext x
    by_cases hx : x < 0
    · rw [resFun_of_neg s₀ hx, Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx), Complex.norm_exp, sq,
        ← Real.exp_add]
      congr 1
      simp [Complex.mul_re, resA]
      ring
    · rw [resFun_of_nonneg s₀ (not_lt.mp hx), Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx)]
      simp
  rw [e, integrable_indicator_iff measurableSet_Iio]
  exact (integrableOn_exp_mul_Iic (by linarith) 0).mono_set Iio_subset_Iic_self

/-- **The resonance exponential** `1_{u<0} e^{(s̄₀ − ½)u}` in `L²(ℝ)`. -/
def resL (s₀ : ℂ) (hs : 1 / 2 < s₀.re) : L2R := (memLp_resFun hs).toLp _

theorem coeFn_resL {s₀ : ℂ} (hs : 1 / 2 < s₀.re) : (resL s₀ hs : ℝ → ℂ) =ᵐ[volume] resFun s₀ :=
  (memLp_resFun hs).coeFn_toLp

theorem resL_mem_DmL2 {s₀ : ℂ} (hs : 1 / 2 < s₀.re) : resL s₀ hs ∈ DmL2 := by
  rw [mem_DmL2]
  filter_upwards [coeFn_resL hs] with u hu hpos
  rw [hu, resFun_of_nonneg s₀ hpos.le]

theorem resL_ne_zero {s₀ : ℂ} (hs : 1 / 2 < s₀.re) : resL s₀ hs ≠ 0 := by
  intro h
  have h1 : resFun s₀ =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h0 := coeFn_resL hs
    rw [h] at h0
    exact h0.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)))
  have h2 : volume {x : ℝ | ¬ resFun s₀ x = (0 : ℝ → ℂ) x} = 0 := ae_iff.mp h1
  have h3 : Iio (0 : ℝ) ⊆ {x : ℝ | ¬ resFun s₀ x = (0 : ℝ → ℂ) x} := fun x hx => by
    show ¬ resFun s₀ x = 0
    rw [resFun_of_neg s₀ hx]
    exact Complex.exp_ne_zero _
  have := measure_mono (μ := (volume : Measure ℝ)) h3
  rw [h2, Real.volume_Iio] at this
  exact absurd this (by simp)

/-! ## 2. Its transform `(2π)^{−½}/(a + it)` -/

/-- `t ↦ (2π)^{−½} (a + it)⁻¹`. -/
def resE (s₀ : ℂ) (t : ℝ) : ℂ := sqc (2 * π)⁻¹ * (resA s₀ + t * I)⁻¹

theorem norm_inv_le {s₀ : ℂ} (hs : 1 / 2 < s₀.re) (t : ℝ) :
    ‖(resA s₀ + t * I)⁻¹‖ ^ 2 ≤ (min 1 ((s₀.re - 1 / 2) ^ 2))⁻¹ * (1 + (t + (resA s₀).im) ^ 2)⁻¹ := by
  set c : ℝ := min 1 ((s₀.re - 1 / 2) ^ 2) with hc
  have hc0 : 0 < c := lt_min one_pos (by nlinarith)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ (s₀.re - 1 / 2) ^ 2 := min_le_right _ _
  have hn : c * (1 + (t + (resA s₀).im) ^ 2) ≤ ‖resA s₀ + t * I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, resA_re]
    nlinarith [sq_nonneg (t + (resA s₀).im)]
  have hpos : 0 < c * (1 + (t + (resA s₀).im) ^ 2) := by positivity
  rw [norm_inv, inv_pow, ← mul_inv]
  exact inv_anti₀ hpos hn

theorem memLp_resE {s₀ : ℂ} (hs : 1 / 2 < s₀.re) : MemLp (resE s₀) 2 volume := by
  have hcont : Continuous (resE s₀) := by
    unfold resE
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t h => ?_)
    have := congrArg Complex.re h
    simp [resA_re] at this
    linarith
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  set c : ℝ := min 1 ((s₀.re - 1 / 2) ^ 2)
  have hint : Integrable fun t : ℝ => ‖sqc (2 * π)⁻¹‖ ^ 2 * (c⁻¹ * (1 + (t + (resA s₀).im) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_add_right (resA s₀).im).const_mul c⁻¹).const_mul _
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), resE, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (norm_inv_le hs t) (by positivity)

/-! ## 3. `Rf` of a profile -/

/-- The profile `x ↦ √(2π) k(2πx)`. -/
def dilP (P : Profile) : Profile where
  k x := sqc (2 * π) * P.k (2 * π * x)
  smooth := contDiff_const.mul (P.smooth.comp (contDiff_const.mul contDiff_id))
  compact := (P.compact.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π) (by positivity))).mul_left

theorem dil_profL (P : Profile) : dil (2 * π) Real.two_pi_pos (profL P) = profL (dilP P) := by
  apply Lp.ext
  filter_upwards [TrackF2.coeFn_dil Real.two_pi_pos (profL P), TrackF2.ae_comp_mul Real.two_pi_pos (coeFn_profL P),
    coeFn_profL (dilP P)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem hhat_dilP (P : Profile) (u : ℝ) :
    hhat (dilP P) (((2 * π * u : ℝ) : ℂ) * I) = sqc (2 * π) * ((2 * π : ℝ) : ℂ)⁻¹ * hhat P ((u : ℂ) * I) := by
  have hc := Measure.integral_comp_mul_left (fun y : ℝ => P.k y * cexp (-(((u : ℂ) * I) * (y : ℂ)))) (2 * π)
  rw [abs_of_pos (inv_pos.2 Real.two_pi_pos)] at hc
  unfold hhat
  have e : ∀ x : ℝ, (dilP P).k x * cexp (-((((2 * π * u : ℝ) : ℂ) * I) * x)) =
      sqc (2 * π) * (P.k (2 * π * x) * cexp (-(((u : ℂ) * I) * (((2 * π * x : ℝ)) : ℂ)))) := by
    intro x
    simp only [dilP]
    rw [mul_assoc]
    congr 3
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, hc, Complex.real_smul]
  push_cast
  ring

theorem sqc_two_pi_div : sqc (2 * π) * ((2 * π : ℝ) : ℂ)⁻¹ = sqc (2 * π)⁻¹ := by
  have h : Real.sqrt (2 * π) * (2 * π)⁻¹ = Real.sqrt (2 * π)⁻¹ := by
    have hp : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr Real.two_pi_pos
    have hx : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π := Real.mul_self_sqrt Real.two_pi_pos.le
    rw [Real.sqrt_inv]
    calc Real.sqrt (2 * π) * (2 * π)⁻¹ = Real.sqrt (2 * π) * (Real.sqrt (2 * π) * Real.sqrt (2 * π))⁻¹ := by rw [hx]
      _ = (Real.sqrt (2 * π))⁻¹ := by field_simp
  rw [sqc, sqc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, h]

/-- **`(Rf k)(u) = (2π)^{−½} ĥ(iu) = (2π)^{−½} ∫ k(t) e^{−iut} dt`.** -/
theorem coeFn_Rf_profL (P : Profile) :
    (Rf (profL P) : ℝ → ℂ) =ᵐ[volume] fun u => sqc (2 * π)⁻¹ * hhat P ((u : ℂ) * I) := by
  rw [TrackF2.Rf_apply, dil_profL]
  have e : TrackE1.FT (profL (dilP P)) = (𝓕 (profS (dilP P))).toLp 2 := SchwartzMap.toLp_fourier_eq _
  rw [e]
  filter_upwards [(𝓕 (profS (dilP P))).coeFn_toLp 2 (volume : Measure ℝ)] with u hu
  rw [hu, SchwartzMap.fourier_coe, show ((profS (dilP P) : ℝ → ℂ)) = TrackD2.tilt (dilP P) 0 from rfl,
    TrackD2.fourier_tilt, Complex.ofReal_zero, zero_add, hhat_dilP, sqc_two_pi_div]

/-! ## 4. Fubini: the two pairings agree -/

theorem integral_exp_Iio {b : ℂ} (hb : 0 < b.re) : ∫ u in Iio (0 : ℝ), cexp (b * u) = b⁻¹ := by
  rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic hb 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_div]

/-- **`⟪resL, Rf k⟫ = (2π)^{−½} ∫ k(t)/(s₀ − ½ − it) dt`.** -/
theorem inner_resL_Rf {s₀ : ℂ} (hs : 1 / 2 < s₀.re) (P : Profile) :
    ⟪resL s₀ hs, Rf (profL P)⟫_ℂ = sqc (2 * π)⁻¹ * ∫ t : ℝ, P.k t * (s₀ - 1 / 2 - t * I)⁻¹ := by
  set b : ℂ := s₀ - 1 / 2 with hb
  have hbre : 0 < b.re := by simp [hb]; linarith
  set f : ℝ → ℝ → ℂ := fun u t =>
    (Iio (0 : ℝ)).indicator (fun u : ℝ => cexp (b * u)) u * (P.k t * cexp (-(((u : ℂ) * I) * t))) with hf
  -- integrability on the product
  have hint : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod volume) := by
    have hg : Integrable (fun z : ℝ × ℝ =>
        (Iio (0 : ℝ)).indicator (fun u : ℝ => Real.exp (b.re * u)) z.1 * ‖P.k z.2‖) ((volume : Measure ℝ).prod volume) :=
      Integrable.mul_prod (((integrableOn_exp_mul_Iic hbre 0).mono_set Iio_subset_Iic_self).integrable_indicator
        measurableSet_Iio) (TrackD2.integrable_k P).norm
    refine hg.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hm1 : Measurable fun z : ℝ × ℝ => (Iio (0 : ℝ)).indicator (fun u : ℝ => cexp (b * u)) z.1 :=
        (Measurable.indicator (by fun_prop) measurableSet_Iio).comp measurable_fst
      have hm2 : Continuous fun z : ℝ × ℝ => P.k z.2 * cexp (-(((z.1 : ℂ) * I) * z.2)) :=
        ((TrackD2.continuous_k P).comp continuous_snd).mul (by fun_prop)
      exact (hm1.mul hm2.measurable).aestronglyMeasurable
    · simp only [Function.uncurry, hf]
      rw [norm_mul, norm_mul, norm_indicator_eq_indicator_norm]
      have he : ‖cexp (-(((z.1 : ℂ) * I) * (z.2 : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      rw [he, mul_one]
      refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
      congr 1
      funext u
      rw [Complex.norm_exp]
      simp
  -- the `t`-integral first
  have h1 : ∀ u : ℝ, ∫ t : ℝ, f u t =
      (Iio (0 : ℝ)).indicator (fun u : ℝ => cexp (b * u)) u * hhat P ((u : ℂ) * I) := by
    intro u
    simp only [hf]
    rw [integral_const_mul]
    rfl
  -- the `u`-integral first
  have h2 : ∀ t : ℝ, ∫ u : ℝ, f u t = P.k t * (b - t * I)⁻¹ := by
    intro t
    have hb' : 0 < (b - t * I).re := by simp; exact hbre
    have e : (fun u : ℝ => f u t) = fun u => P.k t * (Iio (0 : ℝ)).indicator (fun u : ℝ => cexp ((b - t * I) * u)) u := by
      funext u
      simp only [hf]
      by_cases hu : u < 0
      · rw [Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu), Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu)]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        ring
      · rw [Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from hu),
          Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from hu), zero_mul, mul_zero]
    rw [e, integral_const_mul, integral_indicator measurableSet_Iio, integral_exp_Iio hb']
  -- the inner product as the `u`-then-`t` integral
  have h3 : ⟪resL s₀ hs, Rf (profL P)⟫_ℂ = sqc (2 * π)⁻¹ * ∫ u : ℝ, ∫ t : ℝ, f u t := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_resL hs, coeFn_Rf_profL P] with u hu1 hu2
    rw [RCLike.inner_apply, hu1, hu2, h1]
    by_cases hu : u < 0
    · rw [resFun_of_neg s₀ hu, Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu), ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, conj_resA]
      ring
    · rw [resFun_of_nonneg s₀ (not_lt.mp hu), Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from hu)]
      simp
  rw [h3, integral_integral_swap hint]
  simp_rw [h2]

/-- **`⟪resE, k⟫ = (2π)^{−½} ∫ k(t)/(s₀ − ½ − it) dt`.** -/
theorem inner_resE {s₀ : ℂ} (hs : 1 / 2 < s₀.re) (P : Profile) :
    ⟪(memLp_resE hs).toLp (resE s₀), profL P⟫_ℂ = sqc (2 * π)⁻¹ * ∫ t : ℝ, P.k t * (s₀ - 1 / 2 - t * I)⁻¹ := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_resE hs).coeFn_toLp, coeFn_profL P] with t h1 h2
  rw [RCLike.inner_apply, h1, h2, resE, map_mul, sqc, Complex.conj_ofReal, map_inv₀, map_add, conj_resA, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- **`Rf⁻¹ resL = resE`**: the inverse transform of `1_{u<0} e^{au}` is `(2π)^{−½}/(a + it)`. -/
theorem Rf_symm_resL {s₀ : ℂ} (hs : 1 / 2 < s₀.re) : Rf.symm (resL s₀ hs) = (memLp_resE hs).toLp (resE s₀) := by
  set v : L2R := Rf.symm (resL s₀ hs) - (memLp_resE hs).toLp (resE s₀) with hv
  have hpair : ∀ (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ),
      ∫ x, ψ x • (v : ℝ → ℂ) x = 0 := by
    intro ψ hψ hc
    rw [← inner_profL_ofReal ψ hψ hc, ← inner_conj_symm, hv, inner_sub_left]
    have e1 : ⟪Rf.symm (resL s₀ hs), profL (ofRealProfile ψ hψ hc)⟫_ℂ =
        ⟪resL s₀ hs, Rf (profL (ofRealProfile ψ hψ hc))⟫_ℂ := by
      calc ⟪Rf.symm (resL s₀ hs), profL (ofRealProfile ψ hψ hc)⟫_ℂ
          = ⟪Rf (Rf.symm (resL s₀ hs)), Rf (profL (ofRealProfile ψ hψ hc))⟫_ℂ :=
            (LinearIsometryEquiv.inner_map_map Rf _ _).symm
        _ = _ := by rw [LinearIsometryEquiv.apply_symm_apply]
    rw [e1, inner_resL_Rf hs, inner_resE hs, sub_self, map_zero]
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp v).locallyIntegrable (by norm_num)) hpair
  have hv0 : v = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 h0
  rw [hv, sub_eq_zero] at hv0
  exact hv0

end RH.WaveSystem.TrackG1
