import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.HypClasses

/-!
# The half plane by its rays

`ray (t, v) = (t eᵛ, eᵛ)`: the ray `x = t y` and the height `eᵛ` on it. `mp_ray`: the area `dx dy/y²` is `dt dv` in these
coordinates.

On the proof path: the domains of the centralisers are bounded by functions of `t`, so an orbital integral is one integral in `t`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

/-- The point at the height `eᵛ` on the ray `x = t y`. -/
def ray (p : ℝ × ℝ) : ℍ := pxy (p.1 * Real.exp p.2) (Real.exp_pos p.2)

theorem ray_re (p : ℝ × ℝ) : (ray p).re = p.1 * Real.exp p.2 := pxy_re _ _
theorem ray_im (p : ℝ × ℝ) : (ray p).im = Real.exp p.2 := pxy_im _ _

theorem continuous_ray : Continuous ray := by
  rw [isOpenEmbedding_coe.isInducing.continuous_iff]
  show Continuous fun p : ℝ × ℝ => ((p.1 * Real.exp p.2 : ℝ) : ℂ) + ((Real.exp p.2 : ℝ) : ℂ) * Complex.I
  fun_prop

/-- The coordinates as an equivalence. -/
def rayE : (ℝ × ℝ) ≃ᵐ ℍ where
  toFun := ray
  invFun := fun z => (z.re / z.im, Real.log z.im)
  left_inv := fun p => by
    show ((ray p).re / (ray p).im, Real.log (ray p).im) = p
    rw [ray_re, ray_im, Real.log_exp, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  right_inv := fun z => by
    have hz := z.im_pos
    have h1 : (ray (z.re / z.im, Real.log z.im)).re = z.re := by rw [ray_re, Real.exp_log hz, div_mul_cancel₀ _ hz.ne']
    have h2 : (ray (z.re / z.im, Real.log z.im)).im = z.im := by rw [ray_im, Real.exp_log hz]
    ext1; exact Complex.ext h1 h2
  measurable_toFun := continuous_ray.measurable
  measurable_invFun := by
    refine Measurable.prodMk (continuous_re.measurable.div continuous_im.measurable) (Real.measurable_log.comp continuous_im.measurable)

theorem lintegral_H (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal (y ^ 2)⁻¹ * f (rayE (x / y, Real.log y)) := by
  set G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.2 ^ 2)⁻¹ * f (rayE (p.1 / p.2, Real.log p.2)) with hG
  have hGm : Measurable G := by
    refine Measurable.mul (by fun_prop) (hf.comp (rayE.measurable.comp ?_))
    exact (measurable_fst.div measurable_snd).prodMk (Real.measurable_log.comp measurable_snd)
  have h1 : ∫⁻ w, f w = ∫⁻ p in upP, G p := by
    rw [volume_def, lintegral_withDensity_eq_lintegral_mul _ measurable_dens.coe_nnreal_ennreal hf, ← mp_crd.lintegral_comp hGm]
    refine lintegral_congr fun w => ?_
    have e1 : rayE ((crd w).1 / (crd w).2, Real.log (crd w).2) = w := rayE.right_inv w
    simp only [Pi.mul_apply, hG, e1]
    congr 1
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext
    have := w.im_pos
    rw [Real.coe_toNNReal _ (by positivity)]
    simp [crd]
  rw [h1, upP_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hGm.aemeasurable]

/-- **The area in the ray coordinates is `dt dv`.** -/
theorem mp_ray : MeasurePreserving rayE (volume : Measure (ℝ × ℝ)) (volume : Measure ℍ) := by
  refine ⟨rayE.measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf rayE.measurable, lintegral_H f hf]
  have hfm : Measurable fun p : ℝ × ℝ => f (rayE p) := hf.comp rayE.measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hfm.aemeasurable]
  -- the height
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    fun y => ∫⁻ x : ℝ, ENNReal.ofReal (y ^ 2)⁻¹ * f (rayE (x / y, Real.log y))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h1
  rw [h1]
  refine lintegral_congr fun v => ?_
  have hv := Real.exp_pos v
  have hm : Measurable fun x : ℝ => f (rayE (x, v)) := hfm.comp (measurable_id.prodMk measurable_const)
  rw [Real.log_exp, abs_of_pos hv, lintegral_const_mul _ (by exact hm.comp (measurable_id.div_const _))]
  have h2 : ∫⁻ x : ℝ, f (rayE (x / Real.exp v, v)) = ENNReal.ofReal (Real.exp v) * ∫⁻ x : ℝ, f (rayE (x, v)) := by
    have h3 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun x : ℝ => Real.exp v * x) (f' := fun _ => Real.exp v)
      MeasurableSet.univ (fun x _ => (by simpa using (hasDerivAt_id x).const_mul (Real.exp v) :
        HasDerivAt (fun x : ℝ => Real.exp v * x) (Real.exp v) x).hasDerivWithinAt)
      (mul_right_injective₀ hv.ne').injOn fun x => f (rayE (x / Real.exp v, v))
    have h4 : (fun x : ℝ => Real.exp v * x) '' univ = univ := by
      rw [image_univ]; exact (mul_left_surjective₀ hv.ne').range_eq
    rw [h4, Measure.restrict_univ] at h3
    rw [h3, abs_of_pos hv, lintegral_const_mul]
    · congr 1
      refine lintegral_congr fun x => ?_
      rw [mul_div_cancel_left₀ _ hv.ne']
    · have e : (fun x : ℝ => f (rayE (Real.exp v * x / Real.exp v, v))) = fun x => f (rayE (x, v)) := by
        funext x; rw [mul_div_cancel_left₀ _ hv.ne']
      rw [e]; exact hm
  rw [h2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hv.le, ← ENNReal.ofReal_mul (by positivity)]
  have e : Real.exp v * (Real.exp v ^ 2)⁻¹ * Real.exp v = 1 := by field_simp
  rw [e, ENNReal.ofReal_one, one_mul]

theorem setIntegral_ray (f : ℍ → ℂ) (D : Set ℍ) : ∫ z in D, f z = ∫ p in rayE ⁻¹' D, f (rayE p) :=
  (mp_ray.setIntegral_preimage_emb rayE.measurableEmbedding f D).symm

theorem integrableOn_ray (f : ℍ → ℂ) (D : Set ℍ) : IntegrableOn f D ↔ IntegrableOn (fun p => f (rayE p)) (rayE ⁻¹' D) :=
  (mp_ray.integrableOn_comp_preimage rayE.measurableEmbedding).symm

/-- **An integral over a region bounded by functions of `t`** of a function of `t`. -/
theorem wedge {F : ℝ → ℂ} (hF : Measurable F) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {lo hi : ℝ → ℝ}
    (hsl : ∀ t, F t ≠ 0 → lo t ≤ hi t ∧ {v | (t, v) ∈ S} =ᵐ[volume] Ioo (lo t) (hi t))
    (hint : Integrable fun t => F t * ((hi t - lo t : ℝ) : ℂ)) :
    IntegrableOn (fun p : ℝ × ℝ => F p.1) S ∧ ∫ p in S, F p.1 = ∫ t, F t * ((hi t - lo t : ℝ) : ℂ) := by
  have hsm : ∀ t, MeasurableSet {v | (t, v) ∈ S} := fun t => measurable_prodMk_left hS
  have hind : ∀ t v, S.indicator (fun p : ℝ × ℝ => F p.1) (t, v) = {v | (t, v) ∈ S}.indicator (fun _ => F t) v := fun t v => by
    by_cases h : (t, v) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (by exact h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (by exact h)]
  have hvol : ∀ t, F t ≠ 0 → volume.real {v | (t, v) ∈ S} = hi t - lo t := fun t ht => by
    obtain ⟨h1, h2⟩ := hsl t ht
    rw [Measure.real, measure_congr h2, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  have hfin : ∀ t, F t ≠ 0 → volume {v | (t, v) ∈ S} ≠ ⊤ := fun t ht => by
    rw [measure_congr (hsl t ht).2, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hI : Integrable (S.indicator fun p : ℝ × ℝ => F p.1) (volume.prod volume) := by
    have hms : AEStronglyMeasurable (S.indicator fun p : ℝ × ℝ => F p.1) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      ((hF.comp measurable_fst).indicator hS).aestronglyMeasurable
    rw [integrable_prod_iff hms]
    constructor
    · refine ae_of_all _ fun t => ?_
      simp_rw [hind]
      rw [integrable_indicator_iff (hsm t)]
      by_cases ht : F t = 0
      · rw [ht]; exact integrableOn_zero
      · exact integrableOn_const (hfin t ht)
    · refine hint.norm.congr (ae_of_all _ fun t => ?_)
      simp_rw [hind, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hsm t), setIntegral_const, norm_mul, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]
      by_cases ht : F t = 0
      · simp [ht]
      · rw [hvol t ht, abs_of_nonneg (by linarith [(hsl t ht).1]), mul_comm]
  refine ⟨(integrable_indicator_iff hS).1 hI, ?_⟩
  rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hI]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hind]
  rw [integral_indicator (hsm t), setIntegral_const, Complex.real_smul]
  by_cases ht : F t = 0
  · simp [ht]
  · rw [hvol t ht, mul_comm]

/-- `|w|²` on the ray. -/
theorem ray_sq (p : ℝ × ℝ) : (rayE p).re ^ 2 + (rayE p).im ^ 2 = (1 + p.1 ^ 2) * Real.exp (2 * p.2) := by
  show (ray p).re ^ 2 + (ray p).im ^ 2 = _
  rw [ray_re, ray_im, show Real.exp (2 * p.2) = Real.exp p.2 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; ring

theorem ray_ratio (p : ℝ × ℝ) : (rayE p).re / (rayE p).im = p.1 := by
  show (ray p).re / (ray p).im = _
  rw [ray_re, ray_im, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

theorem rayE_im (p : ℝ × ℝ) : (rayE p).im = Real.exp p.2 := ray_im p
theorem rayE_re (p : ℝ × ℝ) : (rayE p).re = p.1 * Real.exp p.2 := ray_re p

/-- `½ log(1 + t²)`. -/
def hl (t : ℝ) : ℝ := Real.log (1 + t ^ 2) / 2

theorem le_ray {c : ℝ} (hc : 0 < c) (t v : ℝ) : c ≤ (1 + t ^ 2) * Real.exp (2 * v) ↔ Real.log c / 2 - hl t ≤ v := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← Real.log_le_log_iff hc (by positivity), Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp, hl]
  constructor <;> intro h <;> linarith

theorem lt_ray {c : ℝ} (hc : 0 < c) (t v : ℝ) : c < (1 + t ^ 2) * Real.exp (2 * v) ↔ Real.log c / 2 - hl t < v := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← Real.log_lt_log_iff hc (by positivity), Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp, hl]
  constructor <;> intro h <;> linarith

theorem measurable_hl : Measurable hl := by unfold hl; fun_prop

end RH.GravityLaw.ClassicalLimit
