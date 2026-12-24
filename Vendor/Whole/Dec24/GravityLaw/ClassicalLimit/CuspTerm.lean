import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.OrbTerms
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The parabolic elements and the two walls

Neither converges on its own over the table; below the height `Y` both do.

* `par_int`: `∫ over the strip below Y of k(u(z, z + N)) = (1/N) ∫_{N/Y}^∞ k(ξ²) dξ`.
* `ref0_int`, `ref1_int`: the integrals for the walls `x = 0` and `x = ½` below `Y`.
* `cusp_limit`: `∑_N (1/N) ∫_{N/Y}^∞ k(ξ²) dξ` minus the walls tends to
  `cuspT k = ∫₀^∞ k(ξ²) (log ξ + γ − ½ log 2 − ½ log(1 + ξ²/4)) dξ`.

On the proof path: the cusp and the walls together are the last term of the trace formula, where the logarithms of `Y` cancel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

variable {k : ℝ → ℝ} {R : ℝ}

/-- `Y` is above the support of the kernel. -/
structure Big (R Y : ℝ) : Prop where
  two : 2 ≤ Y
  sq : |R| + 4 ≤ Y ^ 2

theorem Big.pos {Y : ℝ} (h : Big R Y) : 0 < Y := by linarith [h.two]

/-- Below `Y` and not too low is enough. -/
theorem mem_VY {Y : ℝ} {z : ℍ} (h1 : z.im ≤ Y) (h2 : 1 ≤ Y * z.im) : z ∈ VY Y := fun g => by
  rcases im_W g z with h | h
  · rw [h]; exact h1
  · have hz := z.im_pos
    by_contra hcon
    push Not at hcon
    nlinarith

theorem im_le_VY {Y : ℝ} {z : ℍ} (h : z ∈ VY Y) : z.im ≤ Y := by have := h 1; rwa [one_smul] at this

/-- The kernel of `γ`, cut off at the height `Y`. -/
def fYk (k : ℝ → ℝ) (Y : ℝ) (z : ℍ) (γ : BilliardBound.W) : ℂ := (VY Y).indicator (fun z => (k (uu z (γ • z : ℍ)) : ℂ)) z

/-! ## The parabolic elements -/

theorem uu_Tm (m : ℤ) (z : ℍ) : uu z (wr (Tm m) • z : ℍ) = (m / z.im) ^ 2 := by
  obtain ⟨h1, h2⟩ := Tm_act m z
  have := z.im_pos
  simp only [uu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coe_re, coe_im, h1, h2]
  field_simp; ring

/-- **A parabolic element below `Y`.** -/
theorem par_int (hk : Prf k R) {Y : ℝ} (hY : Big R Y) (n : ℕ) :
    IntegrableOn (fun z => fYk k Y z (repPar n).val) DP ∧
      ∫ z in DP, fYk k Y z (repPar n).val = ((1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2) : ℝ) : ℂ) := by
  have hY0 := hY.pos
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hN0 : 0 < N := by linarith
  -- the integrand in coordinates
  set φ : ℝ → ℝ := fun y => (Ioc 0 Y).indicator (fun y => (y ^ 2)⁻¹ * k ((N / y) ^ 2)) y with hφ
  set G : ℝ × ℝ → ℂ := fun p => (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) p.1 * (Iic Y).indicator (fun y => (k ((N / y) ^ 2) : ℂ)) p.2 with hG
  have hval : (repPar n).val = wr (Tm (n + 1)) := rfl
  have hsupp : ∀ z : ℍ, k ((N / z.im) ^ 2) ≠ 0 → 1 ≤ Y * z.im := fun z hz => by
    have hy := z.im_pos
    have h1 : (N / z.im) ^ 2 < R := by by_contra hcon; push Not at hcon; exact hz (hk.zero _ hcon)
    have h2 : (N / z.im) ^ 2 < Y ^ 2 := by linarith [hY.sq, le_abs_self R]
    have h3 : N / z.im < Y := lt_of_pow_lt_pow_left₀ 2 hY0.le h2
    rw [div_lt_iff₀ hy] at h3
    linarith
  have hfG : ∀ z : ℍ, DP.indicator (fun z => fYk k Y z (repPar n).val) z = G (crd z) := fun z => by
    have hmem : z ∈ DP ↔ z.re ∈ Ico (0 : ℝ) 1 := Iff.rfl
    simp only [hG, crd]
    by_cases h1 : z ∈ DP
    · rw [indicator_of_mem h1, indicator_of_mem (hmem.1 h1), one_mul, fYk, hval]
      have h2 : (k (uu z (wr (Tm (n + 1)) • z : ℍ)) : ℂ) = (k ((N / z.im) ^ 2) : ℂ) := by rw [uu_Tm]; push_cast; rfl
      by_cases h3 : z.im ≤ Y
      · rw [indicator_of_mem (show z.im ∈ Iic Y from h3)]
        by_cases h4 : z ∈ VY Y
        · rw [indicator_of_mem h4, h2]
        · rw [indicator_of_notMem h4]
          by_contra h5
          have h6 : k ((N / z.im) ^ 2) ≠ 0 := fun h => h5 (by rw [h]; simp)
          exact h4 (mem_VY h3 (hsupp z h6))
      · rw [indicator_of_notMem (show z.im ∉ Iic Y from h3), indicator_of_notMem fun h => h3 (im_le_VY h)]
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 (hmem.2 h), zero_mul]
  have hDPm := cd_par.meas n
  -- the substitution `y = N/ξ`
  have himg : (fun ξ : ℝ => N / ξ) '' Ici (N / Y) = Ioc 0 Y := by
    ext y
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
      refine ⟨div_pos hN0 hξ0, ?_⟩
      show N / ξ ≤ Y
      rw [div_le_iff₀ hξ0]
      have := (div_le_iff₀ hY0).1 (show N / Y ≤ ξ from hξ)
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨N / y, ?_, by field_simp⟩
      show N / Y ≤ N / y
      exact div_le_div_of_nonneg_left hN0.le h1 h2
  have hderiv : ∀ ξ ∈ Ici (N / Y), HasDerivWithinAt (fun ξ : ℝ => N / ξ) (-(N / ξ ^ 2)) (Ici (N / Y)) ξ := fun ξ hξ => by
    have hξ0 : ξ ≠ 0 := (lt_of_lt_of_le (by positivity) hξ).ne'
    have h := ((hasDerivAt_inv hξ0).const_mul N).hasDerivWithinAt (s := Ici (N / Y))
    refine (h.congr_deriv (by ring)).congr (fun x _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  have hinj : InjOn (fun ξ : ℝ => N / ξ) (Ici (N / Y)) := fun a ha b hb hab => by
    have ha0 : a ≠ 0 := (lt_of_lt_of_le (by positivity) ha).ne'
    have hb0 : b ≠ 0 := (lt_of_lt_of_le (by positivity) hb).ne'
    simp only at hab
    field_simp at hab
    exact hab.symm
  have hsimp : ∀ ξ ∈ Ici (N / Y), |-(N / ξ ^ 2)| • (((N / ξ) ^ 2)⁻¹ * k ((N / (N / ξ)) ^ 2)) = 1 / N * k (ξ ^ 2) := fun ξ hξ => by
    have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
    rw [abs_neg, abs_of_pos (by positivity), div_div_cancel₀ hN0.ne', smul_eq_mul]
    field_simp
  have hik : Integrable fun ξ : ℝ => k (ξ ^ 2) := by simpa using hk.integrable_sq 0 one_pos
  have hφi : IntegrableOn (fun y => (y ^ 2)⁻¹ * k ((N / y) ^ 2)) (Ioc 0 Y) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hderiv hinj]
    exact ((hik.const_mul (1 / N)).integrableOn).congr_fun (fun ξ hξ => (hsimp ξ hξ).symm) measurableSet_Ici
  have hφv : ∫ y in Ioc 0 Y, (y ^ 2)⁻¹ * k ((N / y) ^ 2) = 1 / N * ∫ ξ in Ici (N / Y), k (ξ ^ 2) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hderiv hinj, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ici hsimp
  -- the double integral
  have hprod : ∀ p ∈ upP, (p.2 ^ 2)⁻¹ • G p = (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) p.1 * ((φ p.2 : ℝ) : ℂ) := fun p hp => by
    have hp' : 0 < p.2 := hp
    simp only [hG, hφ]
    by_cases h3 : p.2 ≤ Y
    · rw [indicator_of_mem (show p.2 ∈ Iic Y from h3), indicator_of_mem (show p.2 ∈ Ioc 0 Y from ⟨hp', h3⟩), Complex.real_smul]
      push_cast; ring
    · have e1 : (Iic Y).indicator (fun y => (k ((N / y) ^ 2) : ℂ)) p.2 = 0 := indicator_of_notMem (fun h : p.2 ∈ Iic Y => h3 h) _
      have e2 : (Ioc 0 Y).indicator (fun y => (y ^ 2)⁻¹ * k ((N / y) ^ 2)) p.2 = 0 := indicator_of_notMem (fun h => h3 h.2) _
      rw [e1, e2]; simp
  have hφI : Integrable φ := (integrable_indicator_iff measurableSet_Ioc).2 hφi
  have hone : Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have hprodI : Integrable (fun p : ℝ × ℝ => (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) p.1 * ((φ p.2 : ℝ) : ℂ)) (volume.prod volume) :=
    hone.mul_prod hφI.ofReal
  have hGi : Integrable fun w : ℍ => G (crd w) := by
    rw [integrable_H]
    exact IntegrableOn.congr_fun hprodI.integrableOn (fun p hp => (hprod p hp).symm) isOpen_upP.measurableSet
  refine ⟨(integrable_indicator_iff hDPm).1 (hGi.congr (ae_of_all _ fun z => (hfG z).symm)), ?_⟩
  rw [← integral_indicator hDPm, integral_congr_ae (ae_of_all _ hfG), integral_H, setIntegral_congr_fun isOpen_upP.measurableSet hprod,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      have : φ p.2 = 0 := indicator_of_notMem (fun h => hp h.1) _
      rw [this]; simp]
  have hpm := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    ((Ico (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) fun y => ((φ y : ℝ) : ℂ)
  rw [Measure.volume_eq_prod, hpm, integral_indicator measurableSet_Ico, setIntegral_const]
  have h1 : (volume.real (Ico (0 : ℝ) 1)) = 1 := by simp [Measure.real]
  rw [h1, one_smul, one_mul, integral_complex_ofReal, ← hφv, integral_indicator measurableSet_Ioc]

/-! ## The walls -/

theorem uu_JZ (z : ℍ) : uu z (wr JZ • z : ℍ) = 4 * (z.re / z.im) ^ 2 := by
  obtain ⟨-, j1, j2⟩ := coord_of JZ (-1) 0 0 1 rfl z
  norm_num at j1 j2
  have := z.im_pos
  simp only [uu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coe_re, coe_im, j1, j2]
  field_simp; ring

theorem uu_J1 (z : ℍ) : uu z (wr J1 • z : ℍ) = ((2 * z.re - 1) / z.im) ^ 2 := by
  obtain ⟨-, ⟨j1, j2⟩, -⟩ := half_act z
  have j3 : (wr J1 • z).re = 1 - z.re := by linarith
  have := z.im_pos
  simp only [uu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coe_re, coe_im, j2, j3]
  field_simp; ring

/-- The profile on the half line of rays. -/
def Fw (k : ℝ → ℝ) (t : ℝ) : ℂ := (Ioi (0 : ℝ)).indicator (fun t => (k (4 * t ^ 2) : ℂ)) t

theorem Prf.Fw_supp (hk : Prf k R) {t : ℝ} (h : Fw k t ≠ 0) : 0 < t ∧ 4 * t ^ 2 < R := by
  unfold Fw at h
  have h1 : t ∈ Ioi (0 : ℝ) := by by_contra hcon; exact h (indicator_of_notMem hcon _)
  rw [indicator_of_mem h1] at h
  refine ⟨h1, ?_⟩
  by_contra hcon
  push Not at hcon
  exact h (by rw [hk.zero _ hcon]; simp)

theorem Prf.measurable_Fw (hk : Prf k R) : Measurable (Fw k) :=
  (Complex.continuous_ofReal.comp (hk.cont.comp (by fun_prop))).measurable.indicator measurableSet_Ioi

theorem hl_nonneg (t : ℝ) : 0 ≤ hl t := by
  unfold hl; have := Real.log_nonneg (by nlinarith [sq_nonneg t] : 1 ≤ 1 + t ^ 2); linarith

theorem continuous_hl : Continuous hl := by
  unfold hl
  exact (Continuous.log (by fun_prop) fun t => by positivity).div_const _

theorem Prf.integrable_Fw (hk : Prf k R) (c : ℝ) : Integrable fun t => Fw k t * ((c + hl t : ℝ) : ℂ) := by
  have hc : Continuous fun t : ℝ => (k (4 * t ^ 2) : ℂ) * ((c + hl t : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (hk.cont.comp (by fun_prop))).mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_hl))
  have h1 : HasCompactSupport fun t : ℝ => (k (4 * t ^ 2) : ℂ) * ((c + hl t : ℝ) : ℂ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) fun t ht => ?_
    have h2 : |R| + 1 < |t| := by by_contra hcon; push Not at hcon; exact ht (abs_le.1 hcon)
    have h3 : |R| < t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
    rw [hk.zero _ (by linarith [le_abs_self R, sq_nonneg t])]; simp
  refine ((hc.integrable_of_hasCompactSupport h1).indicator (measurableSet_Ioi (a := (0 : ℝ)))).congr (ae_of_all _ fun t => ?_)
  simp only [Fw]
  by_cases h : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- **A wall below `Y`**, in ray coordinates: `c = 1` for `x = 0`, `c = 4` for `x = ½`. -/
theorem wall_int (hk : Prf k R) {Y : ℝ} (hY : Big R Y) {c : ℝ} (hc : 1 ≤ c) (hc4 : c ≤ 4) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSiff : ∀ p : ℝ × ℝ, Fw k p.1 ≠ 0 → (p ∈ S ↔ 1 / c < (1 + p.1 ^ 2) * Real.exp (2 * p.2) ∧ Real.exp p.2 ≤ Y)) :
    IntegrableOn (fun p : ℝ × ℝ => Fw k p.1) S ∧ ∫ p in S, Fw k p.1 = ∫ t, Fw k t * ((Real.log Y + Real.log c / 2 + hl t : ℝ) : ℂ) := by
  have hY0 := hY.pos
  have hc0 : 0 < c := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith [hY.two])
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have e : ∀ t, Real.log Y + Real.log c / 2 + hl t = Real.log Y - (-(Real.log c / 2) - hl t) := fun t => by ring
  simp_rw [e]
  refine wedge hk.measurable_Fw hS (fun t ht => ⟨by linarith [hl_nonneg t], ?_⟩) ?_
  · have h1 : {v | (t, v) ∈ S} = Ioc (-(Real.log c / 2) - hl t) (Real.log Y) := by
      ext v
      rw [mem_ofPred_eq, hSiff (t, v) ht]
      simp only
      rw [lt_ray (by positivity), Real.log_div one_ne_zero hc0.ne', Real.log_one, ← Real.le_log_iff_exp_le hY0, mem_Ioc,
        show (0 - Real.log c) / 2 = -(Real.log c / 2) by ring]
    rw [h1]; exact Ioo_ae_eq_Ioc.symm
  · simp_rw [← e]; exact hk.integrable_Fw _

/-- The heights on the support of a wall are not too low. -/
theorem wall_height {Y : ℝ} (hY : Big R Y) {t v c : ℝ} (hc : 0 < c) (hc4 : c ≤ 4) (ht : 4 * t ^ 2 < R)
    (h : 1 / c < (1 + t ^ 2) * Real.exp (2 * v)) : 1 ≤ Y * Real.exp v := by
  have h1 : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1, div_lt_iff₀ hc] at h
  have hv := Real.exp_pos v
  have h2 : 1 < (Y * Real.exp v) ^ 2 := by
    rw [mul_pow]
    have h3 : (1 + t ^ 2) * c ≤ Y ^ 2 := by nlinarith [hY.sq, le_abs_self R, sq_nonneg t]
    nlinarith [pow_pos hv 2]
  nlinarith [mul_pos hY.pos hv]

/-- **The wall `x = 0` below `Y`.** -/
theorem ref0_int (hk : Prf k R) {Y : ℝ} (hY : Big R Y) :
    IntegrableOn (fun z => fYk k Y z (repRef false).val) DQ ∧
      ∫ z in DQ, fYk k Y z (repRef false).val = ∫ t, Fw k t * ((Real.log Y + hl t : ℝ) : ℂ) := by
  have hv : (repRef false).val = wr JZ := rfl
  set S : Set (ℝ × ℝ) := rayE ⁻¹' (DQ ∩ VY Y) with hS
  have hSm : MeasurableSet S := rayE.measurable (measurableSet_DQ.inter (measurableSet_VY Y))
  have hiff : ∀ p : ℝ × ℝ, Fw k p.1 ≠ 0 → (p ∈ S ↔ 1 / 1 < (1 + p.1 ^ 2) * Real.exp (2 * p.2) ∧ Real.exp p.2 ≤ Y) := fun p hp => by
    obtain ⟨h1, h2⟩ := hk.Fw_supp hp
    have e1 : rayE p ∈ DQ ↔ 1 / 1 < (1 + p.1 ^ 2) * Real.exp (2 * p.2) := by
      show (0 < (rayE p).re ∧ 1 < (rayE p).re ^ 2 + (rayE p).im ^ 2) ↔ _
      rw [ray_sq, rayE_re, div_one]
      exact ⟨And.right, fun h => ⟨by positivity, h⟩⟩
    show (rayE p ∈ DQ ∧ rayE p ∈ VY Y) ↔ _
    rw [e1]
    refine and_congr_right fun h3 => ⟨fun h => by have := im_le_VY h; rwa [rayE_im] at this, fun h => ?_⟩
    exact mem_VY (by rw [rayE_im]; exact h) (by rw [rayE_im]; exact wall_height hY one_pos (by norm_num) h2 h3)
  obtain ⟨w1, w2⟩ := wall_int hk hY le_rfl (by norm_num) hSm hiff
  have hf : ∀ p ∈ rayE ⁻¹' DQ, fYk k Y (rayE p) (repRef false).val = S.indicator (fun p => Fw k p.1) p := fun p hp => by
    have h0 : 0 < p.1 := by
      have h1 : 0 < (rayE p).re := hp.1
      rw [rayE_re] at h1; exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h1
    have h2 : (k (uu (rayE p) (wr JZ • rayE p : ℍ)) : ℂ) = Fw k p.1 := by
      rw [uu_JZ, ray_ratio, Fw, indicator_of_mem (show p.1 ∈ Ioi (0 : ℝ) from h0)]
    rw [fYk, hv]
    by_cases h3 : rayE p ∈ VY Y
    · rw [indicator_of_mem h3, indicator_of_mem (show p ∈ S from ⟨hp, h3⟩), h2]
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h : p ∈ S => h3 h.2]
  have hm := rayE.measurable measurableSet_DQ
  have hsub : S ⊆ rayE ⁻¹' DQ := fun p hp => hp.1
  constructor
  · rw [integrableOn_ray]
    exact (((integrable_indicator_iff hSm).2 w1).integrableOn).congr_fun (fun p hp => (hf p hp).symm) hm
  · rw [setIntegral_ray, setIntegral_congr_fun hm hf, setIntegral_indicator hSm, inter_eq_self_of_subset_right hsub, w2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp

/-- `w ↦ w + ½`. -/
def gh : GL (Fin 2) ℝ := affM (1 / 2) 1 one_pos

/-- **The wall `x = ½` below `Y`.** -/
theorem ref1_int (hk : Prf k R) {Y : ℝ} (hY : Big R Y) :
    IntegrableOn (fun z => fYk k Y z (repRef true).val) DH ∧
      ∫ z in DH, fYk k Y z (repRef true).val = ∫ t, Fw k t * ((Real.log Y + Real.log 2 + hl t : ℝ) : ℂ) := by
  have hv : (repRef true).val = wr J1 := rfl
  have hDH : MeasurableSet DH := cd_ref.meas true
  set P : ℝ × ℝ → ℍ := fun p => gh • rayE p with hP
  have hmp : MeasurePreserving P (volume : Measure (ℝ × ℝ)) (volume : Measure ℍ) :=
    (measurePreserving_smul gh (volume : Measure ℍ)).comp mp_ray
  have hme : MeasurableEmbedding P := (Homeomorph.smul gh).measurableEmbedding.comp rayE.measurableEmbedding
  have hre : ∀ p, 2 * (P p).re - 1 = 2 * (rayE p).re := fun p => by
    have : (P p).re = 1 * (rayE p).re + 1 / 2 := affM_re _ _ _ _
    rw [this]; ring
  have him : ∀ p, (P p).im = Real.exp p.2 := fun p => by
    have : (P p).im = 1 * (rayE p).im := affM_im _ _ _ _
    rw [this, one_mul, rayE_im]
  set S : Set (ℝ × ℝ) := P ⁻¹' (DH ∩ VY Y) with hS
  have hSm : MeasurableSet S := hmp.measurable (hDH.inter (measurableSet_VY Y))
  have hsq : ∀ p, (2 * (P p).re - 1) ^ 2 + (2 * (P p).im) ^ 2 = 4 * ((1 + p.1 ^ 2) * Real.exp (2 * p.2)) := fun p => by
    rw [hre, ← ray_sq, him, rayE_im]; ring
  have hiff : ∀ p : ℝ × ℝ, Fw k p.1 ≠ 0 → (p ∈ S ↔ 1 / 4 < (1 + p.1 ^ 2) * Real.exp (2 * p.2) ∧ Real.exp p.2 ≤ Y) := fun p hp => by
    obtain ⟨h1, h2⟩ := hk.Fw_supp hp
    have e1 : P p ∈ DH ↔ 1 / 4 < (1 + p.1 ^ 2) * Real.exp (2 * p.2) := by
      show (0 < 2 * (P p).re - 1 ∧ 1 < (2 * (P p).re - 1) ^ 2 + (2 * (P p).im) ^ 2) ↔ _
      rw [hsq, hre, rayE_re]
      constructor
      · rintro ⟨-, h⟩; linarith
      · intro h; exact ⟨by positivity, by linarith⟩
    show (P p ∈ DH ∧ P p ∈ VY Y) ↔ _
    rw [e1]
    refine and_congr_right fun h3 => ⟨fun h => by have := im_le_VY h; rwa [him] at this, fun h => ?_⟩
    exact mem_VY (by rw [him]; exact h) (by rw [him]; exact wall_height hY (by norm_num) le_rfl h2 h3)
  obtain ⟨w1, w2⟩ := wall_int hk hY (by norm_num : (1 : ℝ) ≤ 4) le_rfl hSm hiff
  have hf : ∀ p ∈ P ⁻¹' DH, fYk k Y (P p) (repRef true).val = S.indicator (fun p => Fw k p.1) p := fun p hp => by
    have h0 : 0 < p.1 := by
      have h1 : 0 < 2 * (P p).re - 1 := hp.1
      rw [hre, rayE_re] at h1
      exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (by linarith : 0 < p.1 * Real.exp p.2)
    have h2 : (k (uu (P p) (wr J1 • P p : ℍ)) : ℂ) = Fw k p.1 := by
      rw [uu_J1, hre, him, rayE_re, Fw, indicator_of_mem (show p.1 ∈ Ioi (0 : ℝ) from h0)]
      congr 2
      have := (Real.exp_pos p.2).ne'
      field_simp; ring
    rw [fYk, hv]
    by_cases h3 : P p ∈ VY Y
    · rw [indicator_of_mem h3, indicator_of_mem (show p ∈ S from ⟨hp, h3⟩), h2]
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h : p ∈ S => h3 h.2]
  have hm := hmp.measurable hDH
  have hsub : S ⊆ P ⁻¹' DH := fun p hp => hp.1
  constructor
  · rw [← hmp.integrableOn_comp_preimage hme]
    exact (((integrable_indicator_iff hSm).2 w1).integrableOn).congr_fun (fun p hp => (hf p hp).symm) hm
  · rw [← hmp.setIntegral_preimage_emb hme, setIntegral_congr_fun hm hf, setIntegral_indicator hSm,
      inter_eq_self_of_subset_right hsub, w2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [show Real.log 4 / 2 = Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]

/-! ## The limit -/

/-- `log ξ + γ − ½ log 2 − ½ log(1 + ξ²/4)`. -/
def Lam (ξ : ℝ) : ℝ := Real.log ξ + Real.eulerMascheroniConstant - Real.log 2 / 2 - hl (ξ / 2)

/-- **The cusp and the walls together.** -/
def cuspT (k : ℝ → ℝ) : ℝ := ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * Lam ξ

/-- The parabolic elements and the walls below `Y`. -/
def cuspY (k : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2)

/-- The walls in the variable `ξ = 2t`. -/
theorem wall_xi (k : ℝ → ℝ) (a b : ℝ) : (∫ t, Fw k t * ((a + hl t : ℝ) : ℂ)) + ∫ t, Fw k t * ((b + hl t : ℝ) : ℂ) =
    ((1 / 2 * (∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * (a + hl (ξ / 2))) + 1 / 2 * ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * (b + hl (ξ / 2)) : ℝ) : ℂ) := by
  have key : ∀ a : ℝ, ∫ t, Fw k t * ((a + hl t : ℝ) : ℂ) = ((1 / 2 * ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * (a + hl (ξ / 2)) : ℝ) : ℂ) := fun a => by
    have h1 : ∀ t, Fw k t * ((a + hl t : ℝ) : ℂ) = (Ioi (0 : ℝ)).indicator (fun t => ((k ((2 * t) ^ 2) * (a + hl (2 * t / 2)) : ℝ) : ℂ)) t := fun t => by
      unfold Fw
      by_cases h : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h, indicator_of_mem h, show 2 * t / 2 = t by ring, show (2 * t) ^ 2 = 4 * t ^ 2 by ring]; push_cast; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [integral_congr_ae (ae_of_all _ h1), integral_indicator measurableSet_Ioi, integral_complex_ofReal,
      integral_comp_mul_left_Ioi (fun ξ => k (ξ ^ 2) * (a + hl (ξ / 2))) 0 two_pos, mul_zero, smul_eq_mul]
    congr 1; ring
  rw [key, key]; push_cast; rfl

/-- The harmonic sum against the logarithm. -/
theorem harm_bound {Y ξ : ℝ} (hY : 1 ≤ Y) (hξ : 0 < ξ) :
    |((harmonic ⌊ξ * Y⌋₊ : ℚ) : ℝ) - Real.log Y| ≤ 1 + |Real.log ξ| := by
  have hY0 : 0 < Y := by linarith
  have h0 := abs_nonneg (Real.log ξ)
  rcases lt_or_ge (ξ * Y) 1 with h | h
  · rw [Nat.floor_eq_zero.2 h, harmonic_zero]
    have h1 : Real.log Y ≤ -Real.log ξ := by
      have := Real.log_nonpos (by positivity) h.le
      rw [Real.log_mul hξ.ne' hY0.ne'] at this; linarith
    have h2 := Real.log_nonneg hY
    rw [Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h2]
    linarith [neg_abs_le (Real.log ξ)]
  · have hm : 1 ≤ ⌊ξ * Y⌋₊ := Nat.one_le_floor_iff _ |>.2 h
    have hm0 : (0 : ℝ) < ⌊ξ * Y⌋₊ := by exact_mod_cast hm
    have h1 := log_add_one_le_harmonic ⌊ξ * Y⌋₊
    have h2 := harmonic_le_one_add_log ⌊ξ * Y⌋₊
    have h3 : Real.log (ξ * Y) ≤ Real.log ((⌊ξ * Y⌋₊ + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; exact (Nat.lt_floor_add_one _).le)
    have h4 : Real.log (⌊ξ * Y⌋₊ : ℝ) ≤ Real.log (ξ * Y) := Real.log_le_log hm0 (Nat.floor_le (by positivity))
    rw [Real.log_mul hξ.ne' hY0.ne'] at h3 h4
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log ξ), le_abs_self (Real.log ξ)]

theorem harm_tendsto {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => ((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n) atTop (𝓝 (Real.log ξ + Real.eulerMascheroniConstant)) := by
  have h1 : Tendsto (fun n : ℕ => ⌊ξ * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hξ)
  have h2 := Real.tendsto_harmonic_sub_log.comp h1
  have h3 : Tendsto (fun n : ℕ => Real.log ((⌊ξ * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 (Real.log ξ)) :=
    ((Real.continuousAt_log hξ.ne').tendsto).comp ((tendsto_nat_floor_mul_div_atTop hξ.le).comp tendsto_natCast_atTop_atTop)
  refine ((h3.add h2).congr' ?_)
  filter_upwards [h1.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1
  have e1 : ((⌊ξ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≠ 0 := by have : 0 < ⌊ξ * (n : ℝ)⌋₊ := hn; exact_mod_cast this.ne'
  have e2 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp]
  rw [Real.log_div e1 e2]; ring

/-- The parabolic elements below `Y` as one integral, with the harmonic numbers. -/
theorem cuspY_eq (hk : Prf k R) {Y : ℝ} (hY : Big R Y) :
    (Summable fun n : ℕ => ‖1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2)‖) ∧
    (Summable fun n : ℕ => 1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), |k (ξ ^ 2)|) ∧
    cuspY k Y = ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * ((harmonic ⌊ξ * Y⌋₊ : ℚ) : ℝ) := by
  have hY0 := hY.pos
  have hik : Integrable fun ξ : ℝ => k (ξ ^ 2) := by simpa using hk.integrable_sq 0 one_pos
  -- above `Y²` nothing is left
  obtain ⟨M, hM⟩ : ∃ M : ℕ, Y ^ 2 ≤ M := exists_nat_ge _
  have hbig : ∀ ξ : ℝ, Y ≤ ξ → k (ξ ^ 2) = 0 := fun ξ hξ => hk.zero _ (by
    have := pow_le_pow_left₀ hY0.le hξ 2
    linarith [hY.sq, le_abs_self R])
  have hz : ∀ n ∉ Finset.range M, ∀ ξ ∈ Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2) = 0 := fun n hn ξ hξ => by
    refine hbig ξ (le_trans ?_ hξ)
    rw [le_div_iff₀ hY0]
    have h1 : (M : ℝ) ≤ n := by exact_mod_cast (not_lt.1 fun h => hn (Finset.mem_range.2 h))
    nlinarith
  have hz1 : ∀ n ∉ Finset.range M, 1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2) = 0 := fun n hn => by
    rw [setIntegral_eq_zero_of_forall_eq_zero (hz n hn), mul_zero]
  have hz2 : ∀ n ∉ Finset.range M, 1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), |k (ξ ^ 2)| = 0 := fun n hn => by
    rw [setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ => by rw [hz n hn ξ hξ, abs_zero], mul_zero]
  have hz3 : ∀ n ∉ Finset.range M, ‖1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2)‖ = 0 := fun n hn => by
    rw [hz1 n hn, norm_zero]
  refine ⟨(hasSum_sum_of_ne_finset_zero (f := fun n : ℕ => ‖1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2)‖)
      (s := Finset.range M) hz3).summable,
    (hasSum_sum_of_ne_finset_zero (f := fun n : ℕ => 1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), |k (ξ ^ 2)|)
      (s := Finset.range M) hz2).summable, ?_⟩
  rw [cuspY, tsum_eq_sum hz1]
  have h1 : ∀ n ∈ Finset.range M, 1 / ((n : ℝ) + 1) * ∫ ξ in Ici (((n : ℝ) + 1) / Y), k (ξ ^ 2) =
      ∫ ξ in Ioi (0 : ℝ), (Ici (((n : ℝ) + 1) / Y)).indicator (fun ξ => 1 / ((n : ℝ) + 1) * k (ξ ^ 2)) ξ := fun n _ => by
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right, integral_const_mul]
    intro ξ hξ
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / Y) hξ
  rw [Finset.sum_congr rfl h1, ← integral_finset_sum _ fun n _ => ((hik.const_mul _).indicator measurableSet_Ici).integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hξ0 : (0 : ℝ) < ξ := hξ
  by_cases hξY : Y ≤ ξ
  · rw [hbig ξ hξY, zero_mul]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases h : ξ ∈ Ici (((n : ℝ) + 1) / Y)
    · rw [indicator_of_mem h, hbig ξ hξY, mul_zero]
    · rw [indicator_of_notMem h]
  push Not at hξY
  rw [harmonic]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.range ⌊ξ * Y⌋₊) (s₂ := Finset.range M)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have h2 : (⌊ξ * Y⌋₊ : ℝ) ≤ ξ * Y := Nat.floor_le (by positivity)
    have h3 : (n : ℝ) + 1 ≤ ⌊ξ * Y⌋₊ := by exact_mod_cast hn
    rw [indicator_of_mem (show ξ ∈ Ici (((n : ℝ) + 1) / Y) by
      show ((n : ℝ) + 1) / Y ≤ ξ
      rw [div_le_iff₀ hY0]; linarith)]
    rw [one_div, mul_comm]
  · intro n hn
    rw [Finset.mem_range] at hn ⊢
    have h2 : (⌊ξ * Y⌋₊ : ℝ) ≤ ξ * Y := Nat.floor_le (by positivity)
    have h3 : (⌊ξ * Y⌋₊ : ℝ) ≤ M := by nlinarith
    have h4 : ⌊ξ * Y⌋₊ ≤ M := by exact_mod_cast h3
    omega
  · intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    refine indicator_of_notMem (fun h => ?_) _
    have h2 := Nat.lt_floor_add_one (ξ * Y)
    have h3 : (⌊ξ * Y⌋₊ : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : ((n : ℝ) + 1) / Y ≤ ξ := h
    rw [div_le_iff₀ hY0] at h4
    linarith

/-- `k(ξ²)` against the logarithm. -/
theorem Prf.integrable_log (hk : Prf k R) (c : ℝ) : IntegrableOn (fun ξ => |k (ξ ^ 2)| * (c + |Real.log ξ|)) (Ioi 0) := by
  obtain ⟨M, hM0, hM⟩ := hk.bounded
  have hik : Integrable fun ξ : ℝ => k (ξ ^ 2) := by simpa using hk.integrable_sq 0 one_pos
  have h1 : IntegrableOn (fun ξ => M * |Real.log ξ|) (Ioc 0 (|R| + 1)) := by
    have h : IntervalIntegrable Real.log volume 0 (|R| + 1) := intervalIntegral.intervalIntegrable_log'
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 h).abs).const_mul M
  have h2 : IntegrableOn (fun ξ => |k (ξ ^ 2)| * |Real.log ξ|) (Ioi 0) := by
    have h3 : IntegrableOn (fun ξ => |k (ξ ^ 2)| * |Real.log ξ|) (Ioc 0 (|R| + 1)) := by
      refine Integrable.mono' h1 ?_ (ae_of_all _ fun ξ => ?_)
      · exact ((hk.cont.comp (continuous_pow 2)).abs.measurable.mul (Real.measurable_log.abs)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hM _ (sq_nonneg ξ)) (abs_nonneg _)
    refine h3.of_forall_sdiff_eq_zero measurableSet_Ioi fun ξ hξ => ?_
    have h4 : |R| + 1 < ξ := by by_contra hcon; push Not at hcon; exact hξ.2 ⟨hξ.1, hcon⟩
    rw [hk.zero _ (by nlinarith [le_abs_self R, abs_nonneg R]), abs_zero, zero_mul]
  refine ((hik.abs.mul_const c).integrableOn.add h2).congr_fun (fun ξ _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

/-- **The limit**: the logarithms of `Y` cancel between the parabolic elements and the two walls. -/
theorem cusp_limit (hk : Prf k R) :
    Tendsto (fun n : ℕ => ((cuspY k n : ℝ) : ℂ) - ((∫ t, Fw k t * ((Real.log n + hl t : ℝ) : ℂ)) +
      ∫ t, Fw k t * ((Real.log n + Real.log 2 + hl t : ℝ) : ℂ))) atTop (𝓝 ((cuspT k : ℝ) : ℂ)) := by
  have hik : Integrable fun ξ : ℝ => k (ξ ^ 2) := by simpa using hk.integrable_sq 0 one_pos
  -- the walls
  have hhl : Integrable fun ξ : ℝ => k (ξ ^ 2) * hl (ξ / 2) := by
    refine Continuous.integrable_of_hasCompactSupport ((hk.cont.comp (continuous_pow 2)).mul (continuous_hl.comp (continuous_id.div_const 2))) ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) fun t ht => ?_
    have h2 : |R| + 1 < |t| := by by_contra hcon; push Not at hcon; exact ht (abs_le.1 hcon)
    have h3 : |R| < t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
    show k (t ^ 2) * hl (t / 2) = 0
    rw [hk.zero _ (by linarith [le_abs_self R]), zero_mul]
  have hw : ∀ c : ℝ, ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * (c + hl (ξ / 2)) =
      c * (∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2)) + ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * hl (ξ / 2) := fun c => by
    rw [← integral_const_mul, ← integral_add (hik.integrableOn.const_mul c) hhl.integrableOn]
    exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
  -- one integral
  set Φ : ℕ → ℝ → ℝ := fun n ξ => k (ξ ^ 2) * (((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n - Real.log 2 / 2 - hl (ξ / 2)) with hΦ
  have hBig : ∀ᶠ n : ℕ in atTop, Big R (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (|R| + 4)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : |R| + 4 ≤ n := hN.trans h1
    have h3 := abs_nonneg R
    exact ⟨by linarith, by nlinarith⟩
  have hmh : ∀ n : ℕ, Measurable fun ξ : ℝ => ((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) := fun n =>
    (measurable_from_nat (f := fun m : ℕ => ((harmonic m : ℚ) : ℝ))).comp (Nat.measurable_floor.comp (measurable_id.mul_const _))
  have hbound : ∀ n : ℕ, 1 ≤ n → ∀ ξ ∈ Ioi (0 : ℝ), ‖k (ξ ^ 2) * (((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n)‖ ≤ |k (ξ ^ 2)| * (1 + |Real.log ξ|) := fun n hn ξ hξ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (harm_bound (by exact_mod_cast hn) hξ) (abs_nonneg _)
  have hHi : ∀ n : ℕ, 1 ≤ n → IntegrableOn (fun ξ => k (ξ ^ 2) * (((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n)) (Ioi 0) := fun n hn => by
    refine Integrable.mono' (hk.integrable_log 1) ?_ ?_
    · exact ((hk.cont.comp (continuous_pow 2)).measurable.mul ((hmh n).sub_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ using hbound n hn ξ hξ
  have heq : ∀ᶠ n : ℕ in atTop, ((∫ ξ in Ioi (0 : ℝ), Φ n ξ : ℝ) : ℂ) = ((cuspY k n : ℝ) : ℂ) -
      ((∫ t, Fw k t * ((Real.log n + hl t : ℝ) : ℂ)) + ∫ t, Fw k t * ((Real.log n + Real.log 2 + hl t : ℝ) : ℂ)) := by
    filter_upwards [hBig, eventually_ge_atTop 1] with n hn hn1
    rw [wall_xi, ← Complex.ofReal_sub, (cuspY_eq hk hn).2.2, hw, hw]
    congr 1
    have h2 : ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * ((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) =
        (∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * (((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n)) + Real.log n * ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) := by
      rw [← integral_const_mul, ← integral_add (hHi n hn1) (hik.integrableOn.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
    have h3 : ∫ ξ in Ioi (0 : ℝ), Φ n ξ = (∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * (((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n)) -
        (Real.log 2 / 2 * (∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2)) + ∫ ξ in Ioi (0 : ℝ), k (ξ ^ 2) * hl (ξ / 2)) := by
      rw [← hw, ← integral_sub (hHi n hn1)]
      · exact integral_congr_ae (ae_of_all _ fun ξ => by simp only [hΦ]; ring)
      · refine ((hik.integrableOn.const_mul (Real.log 2 / 2)).add hhl.integrableOn).congr (ae_of_all _ fun ξ => ?_)
        simp only [Pi.add_apply]; ring
    rw [h3, h2]; ring
  refine Tendsto.congr' heq ((Complex.continuous_ofReal.tendsto _).comp ?_)
  have hb : IntegrableOn (fun ξ => |k (ξ ^ 2)| * (1 + |Real.log ξ|) + (|k (ξ ^ 2)| * (Real.log 2 / 2) + |k (ξ ^ 2) * hl (ξ / 2)|)) (Ioi 0) :=
    (hk.integrable_log 1).add ((hik.abs.mul_const _).add hhl.abs).integrableOn
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => ?_) ?_ hb ?_
  · exact ((hk.cont.comp (continuous_pow 2)).measurable.mul ((((hmh n).sub_const _).sub_const _).sub
      (measurable_hl.comp (measurable_id.div_const 2)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have h1 := hbound n hn ξ hξ
    have h2 : Φ n ξ = k (ξ ^ 2) * (((harmonic ⌊ξ * (n : ℝ)⌋₊ : ℚ) : ℝ) - Real.log n) - (k (ξ ^ 2) * (Real.log 2 / 2) + k (ξ ^ 2) * hl (ξ / 2)) := by
      simp only [hΦ]; ring
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith : 0 ≤ Real.log 2 / 2)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact (((harm_tendsto hξ).sub_const _).sub_const _).const_mul _

end RH.GravityLaw.ClassicalLimit
