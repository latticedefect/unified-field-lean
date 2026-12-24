import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PointPair
import Vendor.Whole.Dec22.HartnollAdelic.WaveEuler
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The waves are eigenfunctions of every point-pair kernel

* `horo_fourier`: for `Re s > ½`, `∫ (y/(q² + y²))^s e^{−icq} dq` is a nonzero multiple of `√y K_{s−½}(|c| y)`.
* `opk_whit`: `√y K_ν(|c| y) e^{icx}` is an eigenfunction of `opk k` with eigenvalue `hsel k (½ + ν)`, `Re ν ≥ 0`.
* `opk_wave`: **for every odd Hecke wave, `∫ ψ(w) k(u(z, w)) = hsel k s · ψ(z)`** at its own `s`.

On the proof path: `hsel k s_j` is what the wave `ψ_j` contributes to the trace of the kernel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real MatrixGroups
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.Bessel.ArchBessel

/-! ## The Fourier integral of a power of the height -/

theorem integral_gauss_osc {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫ q : ℝ, Complex.exp (-(τ * q ^ 2 : ℝ)) * Complex.exp (-(Complex.I * c * q)) =
      (√(π / τ) : ℝ) * Complex.exp (-(c ^ 2 / (4 * τ) : ℝ)) := by
  have h := integral_cexp_quadratic (b := -(τ : ℂ)) (by simpa using hτ) (-(Complex.I * c)) 0
  have e : ∀ q : ℝ, Complex.exp (-(τ * q ^ 2 : ℝ)) * Complex.exp (-(Complex.I * c * q)) =
      Complex.exp (-(τ : ℂ) * q ^ 2 + -(Complex.I * c) * q + 0) := fun q => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [integral_congr_ae (ae_of_all _ e), h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  congr 1
  · push_cast; simp
  · congr 1
    push_cast
    field_simp
    linear_combination (c : ℂ) ^ 2 * Complex.I_sq

/-- `y/(q² + y²)`. -/
def ht (y q : ℝ) : ℝ := y / (q ^ 2 + y ^ 2)

theorem ht_pos {y : ℝ} (hy : 0 < y) (q : ℝ) : 0 < ht y q := by unfold ht; positivity

/-- The double integral of the proof. -/
theorem integrable_dbl {s : ℂ} (hs : 1 / 2 < s.re) {y : ℝ} (hy : 0 < y) (c : ℝ) :
    Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * Complex.exp (-((p.2 ^ 2 + y ^ 2) * p.1 : ℝ)) *
      Complex.exp (-(Complex.I * c * p.2))) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * Complex.exp (-((p.2 ^ 2 + y ^ 2) * p.1 : ℝ)) *
      Complex.exp (-(Complex.I * c * p.2))) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have hn : ∀ p : ℝ × ℝ, 0 < p.1 → ‖(p.1 : ℂ) ^ (s - 1) * Complex.exp (-((p.2 ^ 2 + y ^ 2) * p.1 : ℝ)) *
      Complex.exp (-(Complex.I * c * p.2))‖ = p.1 ^ (s.re - 1) * Real.exp (-(y ^ 2 * p.1)) * Real.exp (-p.1 * p.2 ^ 2) := by
    intro p hp
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.one_re]
    rw [show (-(Complex.I * c * p.2) : ℂ).re = 0 by simp, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    refine Integrable.mono' ((integrable_exp_neg_mul_sq hτ').const_mul (τ ^ (s.re - 1) * Real.exp (-(y ^ 2 * τ)))) (by fun_prop) ?_
    exact ae_of_all _ fun q => (hn (τ, q) hτ').le
  · have h1 : IntegrableOn (fun τ : ℝ => √π * (τ ^ (s.re - 3 / 2) * Real.exp (-(y ^ 2) * τ))) (Ioi 0) := by
      refine Integrable.const_mul ?_ _
      have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 3 / 2) (b := y ^ 2) (by linarith) one_pos (by positivity)
      simp only [Real.rpow_one] at h0
      exact h0
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    rw [integral_congr_ae (ae_of_all _ fun q => hn (τ, q) hτ')]
    simp only
    rw [integral_const_mul, integral_gaussian, Real.sqrt_div' _ hτ'.le,
      show s.re - 3 / 2 = (s.re - 1) - 1 / 2 by ring, Real.rpow_sub hτ', ← Real.sqrt_eq_rpow, neg_mul]
    ring

/-- **The Fourier integral of a power of the height.** -/
theorem horo_fourier {s : ℂ} (hs : 1 / 2 < s.re) {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : c ≠ 0) :
    Complex.Gamma s * ∫ q : ℝ, (ht y q : ℂ) ^ s * Complex.exp (-(Complex.I * c * q)) =
      (√π : ℝ) * ((|c| / 2 : ℝ) : ℂ) ^ (s - 1 / 2) * prof (s - 1 / 2) |c| y := by
  have hs0 : 0 < s.re := by linarith
  have hc0 : 0 < |c| := abs_pos.2 hc
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  -- the Gamma integral
  have h1 : ∀ q : ℝ, Complex.Gamma s * (ht y q : ℂ) ^ s = (y : ℂ) ^ s *
      ∫ τ in Ioi (0 : ℝ), (τ : ℂ) ^ (s - 1) * Complex.exp (-((q ^ 2 + y ^ 2) * τ : ℝ)) := by
    intro q
    have hA : 0 < q ^ 2 + y ^ 2 := by positivity
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := q ^ 2 + y ^ 2) hs0 hA
    have e : ∀ τ : ℝ, (τ : ℂ) ^ (s - 1) * Complex.exp (-((q ^ 2 + y ^ 2) * τ : ℝ)) =
        (τ : ℂ) ^ (s - 1) * Complex.exp (-(((q ^ 2 + y ^ 2 : ℝ) : ℂ) * τ)) := fun τ => by push_cast; rfl
    rw [integral_congr_ae (ae_of_all _ e), h, ht, div_eq_mul_one_div, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hy.le (by positivity)]
    push_cast; ring
  have h2 : Complex.Gamma s * ∫ q : ℝ, (ht y q : ℂ) ^ s * Complex.exp (-(Complex.I * c * q)) =
      (y : ℂ) ^ s * ∫ q : ℝ, ∫ τ in Ioi (0 : ℝ), (τ : ℂ) ^ (s - 1) * Complex.exp (-((q ^ 2 + y ^ 2) * τ : ℝ)) *
        Complex.exp (-(Complex.I * c * q)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only
    rw [integral_mul_const, ← mul_assoc, h1, mul_assoc]
  rw [h2, ← integral_integral_swap (integrable_dbl hs hy c)]
  -- the Gaussian integral
  have h3 : ∫ τ in Ioi (0 : ℝ), ∫ q : ℝ, (τ : ℂ) ^ (s - 1) * Complex.exp (-((q ^ 2 + y ^ 2) * τ : ℝ)) *
        Complex.exp (-(Complex.I * c * q)) =
      ∫ τ in Ioi (0 : ℝ), (√π : ℝ) * ((τ : ℂ) ^ (s - 3 / 2) * Complex.exp (-(y ^ 2 * τ + c ^ 2 / (4 * τ) : ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ' : (0 : ℝ) < τ := hτ
    have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ'.ne'
    have e : ∀ q : ℝ, (τ : ℂ) ^ (s - 1) * Complex.exp (-((q ^ 2 + y ^ 2) * τ : ℝ)) * Complex.exp (-(Complex.I * c * q)) =
        ((τ : ℂ) ^ (s - 1) * Complex.exp (-(y ^ 2 * τ : ℝ))) *
          (Complex.exp (-(τ * q ^ 2 : ℝ)) * Complex.exp (-(Complex.I * c * q))) := fun q => by
      rw [show Complex.exp (-((q ^ 2 + y ^ 2) * τ : ℝ)) = Complex.exp (-(y ^ 2 * τ : ℝ)) * Complex.exp (-(τ * q ^ 2 : ℝ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, integral_gauss_osc hτ', Real.sqrt_div' _ hτ'.le, Real.sqrt_eq_rpow τ,
      Complex.ofReal_div, Complex.ofReal_cpow hτ'.le]
    have e2 : (τ : ℂ) ^ (s - 1) = (τ : ℂ) ^ (s - 3 / 2) * (τ : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) := by
      rw [← Complex.cpow_add _ _ hτC]; congr 1; push_cast; ring
    have e3 : (τ : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hτC]
    have e4 : Complex.exp (-(y ^ 2 * τ + c ^ 2 / (4 * τ) : ℝ)) = Complex.exp (-(y ^ 2 * τ : ℝ)) * Complex.exp (-(c ^ 2 / (4 * τ) : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e2, e4]
    field_simp
  rw [h3]
  -- the substitution `τ = |c| u/(2y)`
  set a : ℝ := |c| / (2 * y) with ha
  have ha0 : 0 < a := by positivity
  have h4 := integral_comp_mul_left_Ioi (fun τ : ℝ => ((√π : ℝ) : ℂ) * ((τ : ℂ) ^ (s - 3 / 2) *
    Complex.exp (-(y ^ 2 * τ + c ^ 2 / (4 * τ) : ℝ)))) 0 ha0
  rw [mul_zero] at h4
  have h5 : ∫ τ in Ioi (0 : ℝ), ((√π : ℝ) : ℂ) * ((τ : ℂ) ^ (s - 3 / 2) * Complex.exp (-(y ^ 2 * τ + c ^ 2 / (4 * τ) : ℝ))) =
      a * ∫ x in Ioi (0 : ℝ), ((√π : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) ^ (s - 3 / 2) *
        Complex.exp (-(y ^ 2 * (a * x) + c ^ 2 / (4 * (a * x)) : ℝ))) := by
    rw [h4, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne', Complex.ofReal_one, one_mul]
  have h6 : ∫ x in Ioi (0 : ℝ), ((√π : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) ^ (s - 3 / 2) *
        Complex.exp (-(y ^ 2 * (a * x) + c ^ 2 / (4 * (a * x)) : ℝ))) =
      ((√π : ℝ) : ℂ) * (a : ℂ) ^ (s - 3 / 2) * besselKernel (s - 1 / 2) (|c| * y) := by
    rw [besselKernel, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    have e1 : y ^ 2 * (a * x) + c ^ 2 / (4 * (a * x)) = |c| * y * (x + x⁻¹) / 2 := by
      rw [ha, ← sq_abs c]; field_simp; ring
    rw [e1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha0.le hx'.le, show s - 1 / 2 - 1 = s - 3 / 2 by ring]
    push_cast; ring
  rw [h5, h6, prof]
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have e7 : (a : ℂ) * (a : ℂ) ^ (s - 3 / 2) = (a : ℂ) ^ (s - 1 / 2) := by
    rw [show s - 1 / 2 = 1 + (s - 3 / 2) by ring, Complex.cpow_add _ _ haC, Complex.cpow_one]
  have e8 : (y : ℂ) ^ s * (a : ℂ) ^ (s - 1 / 2) = ((|c| / 2 : ℝ) : ℂ) ^ (s - 1 / 2) * (√y : ℝ) := by
    have h7 : (y : ℂ) ^ s = (y : ℂ) ^ (s - 1 / 2) * (√y : ℝ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le, ← Complex.cpow_add _ _ hyC]; congr 1; push_cast; ring
    have h8 : |c| / 2 = y * a := by rw [ha]; field_simp
    rw [h7, h8, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le ha0.le]; ring
  linear_combination ((√π : ℝ) : ℂ) * besselKernel (s - 1 / 2) (|c| * y) * ((y : ℂ) ^ s * e7 + e8)

/-! ## The Whittaker function is an eigenfunction -/

/-- `√y K_ν(|c| y) e^{icx}`. -/
def Wf (ν : ℂ) (c : ℝ) (w : ℍ) : ℂ := prof ν |c| w.im * Complex.exp (Complex.I * c * w.re)

/-- The matrix of `w ↦ −1/(w + q)`. -/
def gamq (q : ℝ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, q] (by simp)

theorem gamq_det (q : ℝ) : 0 < (gamq q).det.val := by simp [gamq, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem gamq_im (q : ℝ) (w : ℍ) : (gamq q • w : ℍ).im = ht w.im (w.re + q) := by
  have h : ((gamq q • w : ℍ) : ℂ) = -1 / (w + q) := by
    rw [coe_smul_of_det_pos (gamq_det q)]
    simp [num, denom, gamq, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [← coe_im, h, ht, Complex.div_im, Complex.normSq_apply]
  simp
  ring

/-- `(Im(−1/(w + q)))^s`. -/
def fq (s : ℂ) (q : ℝ) (w : ℍ) : ℂ := (ht w.im (w.re + q) : ℂ) ^ s

theorem continuous_fq (s : ℂ) : Continuous fun p : ℍ × ℝ => fq s p.2 p.1 := by
  have h1 : Continuous fun p : ℍ × ℝ => ht p.1.im (p.1.re + p.2) := by
    unfold ht
    refine Continuous.div (continuous_im.comp continuous_fst)
      ((((continuous_re.comp continuous_fst).add continuous_snd).pow 2).add ((continuous_im.comp continuous_fst).pow 2)) fun p => ?_
    have := p.1.im_pos
    positivity
  refine continuous_iff_continuousAt.2 fun p => ?_
  exact ContinuousAt.comp (g := fun x : ℝ => (x : ℂ) ^ s)
    (Complex.continuousAt_ofReal_cpow_const _ s (Or.inr (ht_pos p.1.im_pos _).ne')) h1.continuousAt

theorem opk_fq {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) (s : ℂ) (q : ℝ) (z : ℍ) : opk k (fq s q) z = hsel k s * fq s q z := by
  have h1 := opk_smul k (fun w => (w.im : ℂ) ^ s) (gamq_det q) z
  rw [opk_im_cpow h] at h1
  simp only [gamq_im] at h1
  exact h1

theorem ht_le (y x q : ℝ) (hy : 0 < y) : ht y (x + q) ≤ (2 * y + (1 + 2 * x ^ 2) / y) * (1 + q ^ 2)⁻¹ := by
  have h1 : 0 < (x + q) ^ 2 + y ^ 2 := by positivity
  rw [ht, ← div_eq_mul_inv, div_le_div_iff₀ h1 (by positivity)]
  have h2 : (2 * y + (1 + 2 * x ^ 2) / y) * ((x + q) ^ 2 + y ^ 2) =
      2 * y * ((x + q) ^ 2 + y ^ 2) + (1 + 2 * x ^ 2) / y * (x + q) ^ 2 + (1 + 2 * x ^ 2) * y := by field_simp; ring
  rw [h2]
  have h3 : 0 ≤ (1 + 2 * x ^ 2) / y * (x + q) ^ 2 := by positivity
  have h4 : 0 ≤ y * (2 * x + q) ^ 2 := by positivity
  nlinarith [pow_pos hy 3]

theorem horo_shift {s : ℂ} (hs : 1 / 2 < s.re) {c : ℝ} (hc : c ≠ 0) (w : ℍ) :
    Complex.Gamma s * ∫ q : ℝ, fq s q w * Complex.exp (-(Complex.I * c * q)) =
      (√π : ℝ) * ((|c| / 2 : ℝ) : ℂ) ^ (s - 1 / 2) * Wf (s - 1 / 2) c w := by
  have h1 := horo_fourier hs w.im_pos hc
  have h2 : ∫ q : ℝ, fq s q w * Complex.exp (-(Complex.I * c * q)) =
      Complex.exp (Complex.I * c * w.re) * ∫ q : ℝ, (ht w.im q : ℂ) ^ s * Complex.exp (-(Complex.I * c * q)) := by
    rw [← integral_add_left_eq_self (fun q : ℝ => (ht w.im q : ℂ) ^ s * Complex.exp (-(Complex.I * c * q))) w.re, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [fq]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h2, mul_left_comm, h1, Wf]; ring

theorem integrable_swap_fq {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) {s : ℂ} (hs : 1 / 2 < s.re) (c : ℝ) (z : ℍ) :
    Integrable (fun p : ℍ × ℝ => fq s p.2 p.1 * Complex.exp (-(Complex.I * c * p.2)) * (k (uu z p.1) : ℂ))
      ((volume : Measure ℍ).prod volume) := by
  obtain ⟨M, hM0, hM⟩ := h.bounded
  have hK := isCompact_closedBall z (rad R)
  have hcC : Continuous fun w : ℍ => 2 * w.im + (1 + 2 * w.re ^ 2) / w.im :=
    (continuous_const.mul continuous_im).add ((continuous_const.add (continuous_const.mul (continuous_re.pow 2))).div continuous_im
      fun w => w.im_pos.ne')
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcC.continuousOn
  have hs0 : 0 < s.re := by linarith
  have hb1 : Integrable fun q : ℝ => ((1 + ‖q‖ ^ 2) ^ (-(2 * s.re) / 2) : ℝ) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; linarith)
  have hb2 : Integrable ((Metric.closedBall z (rad R)).indicator fun _ : ℍ => (1 : ℝ)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  refine Integrable.mono' ((hb2.mul_prod hb1).const_mul (|C| ^ s.re * M)) ?_ (ae_of_all _ fun p => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_fq s).mul (by fun_prop)).mul ((h.continuous_right z).comp continuous_fst)
  · by_cases hw : p.1 ∈ Metric.closedBall z (rad R)
    · rw [indicator_of_mem hw, one_mul, norm_mul, norm_mul, Complex.norm_exp, show (-(Complex.I * c * p.2) : ℂ).re = 0 by simp,
        Real.exp_zero, mul_one, fq, Complex.norm_cpow_eq_rpow_re_of_pos (ht_pos p.1.im_pos _), Complex.norm_real, Real.norm_eq_abs]
      have h1 := hM _ (uu_nonneg z p.1)
      have h2 : ht p.1.im (p.1.re + p.2) ≤ |C| * (1 + ‖p.2‖ ^ 2)⁻¹ := by
        rw [Real.norm_eq_abs, sq_abs]
        refine (ht_le _ _ _ p.1.im_pos).trans ?_
        have h3 := (le_abs_self _).trans ((hC p.1 hw).trans (le_abs_self C))
        gcongr
      have h4 : ht p.1.im (p.1.re + p.2) ^ s.re ≤ |C| ^ s.re * (1 + ‖p.2‖ ^ 2) ^ (-(2 * s.re) / 2) := by
        refine (Real.rpow_le_rpow (ht_pos p.1.im_pos _).le h2 hs0.le).trans (le_of_eq ?_)
        rw [Real.mul_rpow (abs_nonneg _) (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        congr 2; ring
      calc _ ≤ |C| ^ s.re * (1 + ‖p.2‖ ^ 2) ^ (-(2 * s.re) / 2) * M := by gcongr
        _ = _ := by ring
    · have h0 : k (uu z p.1) = 0 := h.zero_of_dist (by rwa [Metric.mem_closedBall, not_le, dist_comm] at hw)
      rw [h0, Complex.ofReal_zero, mul_zero, norm_zero, indicator_of_notMem hw, zero_mul, mul_zero]

theorem opk_whit_aux {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) {s : ℂ} (hs : 1 / 2 < s.re) {c : ℝ} (hc : c ≠ 0) (z : ℍ) :
    opk k (Wf (s - 1 / 2) c) z = hsel k s * Wf (s - 1 / 2) c z := by
  set A : ℂ := (√π : ℝ) * ((|c| / 2 : ℝ) : ℂ) ^ (s - 1 / 2) with hA
  have hc2 : ((|c| / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : |c| / 2 ≠ 0)
  have hA0 : A ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne') (fun h => hc2 ((Complex.cpow_eq_zero_iff _ _).1 h).1)
  refine mul_left_cancel₀ hA0 ?_
  rw [← opk_const_mul]
  have e1 : (fun w => A * Wf (s - 1 / 2) c w) = fun w => Complex.Gamma s * ∫ q : ℝ, fq s q w * Complex.exp (-(Complex.I * c * q)) :=
    funext fun w => (horo_shift hs hc w).symm
  rw [e1, opk_const_mul, mul_left_comm, ← horo_shift hs hc z, mul_left_comm]
  congr 1
  have h1 := integrable_swap_fq h hs c z
  rw [opk]
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only
  have h2 : ∀ w : ℍ, fq s q w * Complex.exp (-(Complex.I * c * q)) * (k (uu z w) : ℂ) =
      Complex.exp (-(Complex.I * c * q)) * (fq s q w * (k (uu z w) : ℂ)) := fun w => by ring
  rw [integral_congr_ae (ae_of_all _ h2), integral_const_mul]
  have h3 := opk_fq h s q z
  rw [opk] at h3
  rw [h3]; ring

/-! ## The line `Re ν = 0` -/

/-- A bound for the Bessel functions of order between `a` and `a + 1`. -/
def Bb (a x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(x * (t + t⁻¹) / 2)) * (t ^ (a - 1) + t ^ a)

theorem integrableOn_bes (a : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * (t + t⁻¹) / 2)) * t ^ (a - 1)) (Ioi 0) := by
  have h := (RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (a : ℂ) x hx).norm
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp

theorem integrableOn_Bb (a : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * (t + t⁻¹) / 2)) * (t ^ (a - 1) + t ^ a)) (Ioi 0) := by
  have h := (integrableOn_bes a hx).add (integrableOn_bes (a + 1) hx)
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, add_sub_cancel_right]; ring

theorem norm_bes_le {ν : ℂ} {a : ℝ} (h0 : a ≤ ν.re) (h1 : ν.re ≤ a + 1) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))‖ ≤ Real.exp (-(x * (t + t⁻¹) / 2)) * (t ^ (a - 1) + t ^ a) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [Complex.sub_re, Complex.one_re]
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht h (show a - 1 ≤ ν.re - 1 by linarith)
    have h2 : 0 ≤ t ^ a := by positivity
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show ν.re - 1 ≤ a by linarith)
    have h2 : 0 ≤ t ^ (a - 1) := by positivity
    linarith

theorem Bb_anti (a : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Bb a y ≤ Bb a x := by
  refine setIntegral_mono_on (integrableOn_Bb a (hx.trans_le hxy)) (integrableOn_Bb a hx) measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have : 0 ≤ t + t⁻¹ := by positivity
  nlinarith

theorem norm_besselKernel_Bb {ν : ℂ} {a x : ℝ} (h0 : a ≤ ν.re) (h1 : ν.re ≤ a + 1) (hx : 0 < x) :
    ‖besselKernel ν x‖ ≤ Bb a x := by
  refine norm_integral_le_of_norm_le (integrableOn_Bb a hx) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using norm_bes_le h0 h1 x ht

theorem continuous_const_cpow' {z : ℂ} (hz : z ≠ 0) : Continuous fun s : ℂ => z ^ s :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_const_cpow hz

/-- The approach to `ν` from the right. -/
def nun (ν : ℂ) (n : ℕ) : ℂ := ν + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem nun_re (ν : ℂ) (n : ℕ) : ν.re < (nun ν n).re ∧ (nun ν n).re ≤ ν.re + 1 := by
  have h : (nun ν n).re = ν.re + 1 / ((n : ℝ) + 1) := by simp only [nun, Complex.add_re, Complex.ofReal_re]
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [h]; constructor <;> linarith

theorem tendsto_nun (ν : ℂ) : Tendsto (nun ν) atTop (𝓝 ν) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := h.const_add ν
  exact (by simpa using h2 : Tendsto (fun n : ℕ => ν + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ν))

theorem tendsto_besselKernel (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => besselKernel (nun ν n) x) atTop (𝓝 (besselKernel ν x)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (integrableOn_Bb ν.re hx) (fun n => ?_) ?_
  · exact (RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (nun ν n) x hx).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using norm_bes_le (nun_re ν n).1.le (nun_re ν n).2 x ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t from ht).ne'
    refine Tendsto.const_mul _ ?_
    exact ((continuous_const_cpow' ht').tendsto _).comp ((tendsto_nun ν).sub_const 1)

theorem tendsto_hsel {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) (ν : ℂ) :
    Tendsto (fun n => hsel k (nun ν n)) atTop (𝓝 (hsel k ν)) := by
  simp_rw [← opk_I_cpow h]
  have hb : Integrable fun w : ℍ => (((w.im ^ ν.re + w.im ^ (ν.re + 1) : ℝ) : ℂ)) * (k (uu I w) : ℂ) := by
    refine h.integrable (Complex.continuous_ofReal.comp ?_) I
    exact (continuous_im.rpow_const fun w => Or.inl w.im_pos.ne').add (continuous_im.rpow_const fun w => Or.inl w.im_pos.ne')
  refine tendsto_integral_of_dominated_convergence _ (fun n => (h.integrable (continuous_im_cpow _) I).aestronglyMeasurable) hb.norm
    (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hw := w.im_pos
    obtain ⟨h1, h2⟩ := nun_re ν n
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases le_total w.im 1 with h3 | h3
    · have := Real.rpow_le_rpow_of_exponent_ge hw h3 h1.le
      have h4 : 0 ≤ w.im ^ (ν.re + 1) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h3 h2
      have h4 : 0 ≤ w.im ^ ν.re := by positivity
      linarith
  · have hw : (w.im : ℂ) ≠ 0 := by exact_mod_cast w.im_pos.ne'
    exact (((continuous_const_cpow' hw).tendsto _).comp (tendsto_nun ν)).mul_const _

/-- **`√y K_ν(|c| y) e^{icx}` is an eigenfunction** with eigenvalue `hsel k (½ + ν)`, for `Re ν ≥ 0`. -/
theorem opk_whit {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) {ν : ℂ} (hν : 0 ≤ ν.re) {c : ℝ} (hc : c ≠ 0) (z : ℍ) :
    opk k (Wf ν c) z = hsel k (1 / 2 + ν) * Wf ν c z := by
  have hc0 : 0 < |c| := abs_pos.2 hc
  have h1 : ∀ n, opk k (Wf (nun ν n) c) z = hsel k (nun (1 / 2 + ν) n) * Wf (nun ν n) c z := fun n => by
    have e : nun ν n = nun (1 / 2 + ν) n - 1 / 2 := by simp only [nun]; ring
    rw [e]
    refine opk_whit_aux h ?_ hc z
    have := (nun_re (1 / 2 + ν) n).1
    simp at this ⊢
    linarith
  have hW : ∀ w : ℍ, Tendsto (fun n => Wf (nun ν n) c w) atTop (𝓝 (Wf ν c w)) := fun w =>
    ((tendsto_besselKernel ν (mul_pos hc0 w.im_pos)).const_mul _).mul_const _
  -- the lowest height on the support
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ Metric.closedBall z (rad R), m ≤ w.im := by
    obtain ⟨w₀, -, hw₀⟩ := (isCompact_closedBall z (rad R)).exists_isMinOn
      ⟨z, Metric.mem_closedBall_self (by unfold rad; positivity)⟩ continuous_im.continuousOn
    exact ⟨w₀.im, w₀.im_pos, fun w hw => hw₀ hw⟩
  have hBb : 0 ≤ Bb ν.re (|c| * m) := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity
  have hb : Integrable fun w : ℍ => ((√w.im * Bb ν.re (|c| * m) : ℝ) : ℂ) * (k (uu z w) : ℂ) :=
    h.integrable (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp continuous_im).mul continuous_const)) z
  have hmeas : ∀ n, AEStronglyMeasurable (fun w : ℍ => Wf (nun ν n) c w * (k (uu z w) : ℂ)) volume := fun n => by
    have hn : 0 < (nun ν n).re := lt_of_le_of_lt hν (nun_re ν n).1
    -- it is a parametric integral
    have e : Wf (nun ν n) c = fun w : ℍ => (√w.im : ℂ) * besselKernel (nun ν n) (|c| * w.im) *
        Complex.exp (Complex.I * c * w.re) := rfl
    refine AEStronglyMeasurable.mul ?_ (h.continuous_right z).aestronglyMeasurable
    rw [e]
    refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_im)).aestronglyMeasurable
    · have hb1 : StronglyMeasurable fun x : ℝ => besselKernel (nun ν n) x := by
        unfold besselKernel
        refine StronglyMeasurable.integral_prod_right (f := fun x t => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (nun ν n - 1))) ?_
        refine Measurable.stronglyMeasurable ?_
        simp only [Function.uncurry_def]
        fun_prop
      exact (hb1.comp_measurable (continuous_const.mul continuous_im).measurable).aestronglyMeasurable
    · exact Continuous.aestronglyMeasurable (by
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_re)))
  have h2 : Tendsto (fun n => opk k (Wf (nun ν n) c) z) atTop (𝓝 (opk k (Wf ν c) z)) := by
    refine tendsto_integral_of_dominated_convergence _ hmeas hb.norm (fun n => ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => (hW w).mul_const _)
    by_cases hw : w ∈ Metric.closedBall z (rad R)
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Wf, norm_mul, Complex.norm_exp, show (Complex.I * c * w.re : ℂ).re = 0 by simp, Real.exp_zero, mul_one, prof, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hBb]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (norm_besselKernel_Bb (nun_re ν n).1.le (nun_re ν n).2 (mul_pos hc0 w.im_pos)).trans
        (Bb_anti _ (by positivity) (mul_le_mul_of_nonneg_left (hm w hw) hc0.le))
    · have h0 : k (uu z w) = 0 := h.zero_of_dist (by rwa [Metric.mem_closedBall, not_le, dist_comm] at hw)
      simp [h0]
  exact tendsto_nhds_unique h2 (((tendsto_hsel h (1 / 2 + ν)).mul (hW z)).congr fun n => (h1 n).symm)

/-! ## The wave -/

/-- The point `x + iy`. -/
def pxy (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩

theorem pxy_re (x : ℝ) {y : ℝ} (hy : 0 < y) : (pxy x hy).re = x := by
  show ((x : ℂ) + (y : ℂ) * Complex.I).re = x; simp

theorem pxy_im (x : ℝ) {y : ℝ} (hy : 0 < y) : (pxy x hy).im = y := by
  show ((x : ℂ) + (y : ℂ) * Complex.I).im = y; simp

theorem pxy_eq (w : ℍ) : pxy w.re w.im_pos = w := by
  ext1
  show (w.re : ℂ) + (w.im : ℂ) * Complex.I = w
  apply Complex.ext <;> simp

/-- The translation by `x`. -/
def trM (x : ℝ) : GL (Fin 2) ℝ := affM x 1 one_pos

theorem trM_re (x : ℝ) (w : ℍ) : (trM x • w : ℍ).re = w.re + x := by rw [trM, affM_re, one_mul]
theorem trM_im (x : ℝ) (w : ℍ) : (trM x • w : ℍ).im = w.im := by rw [trM, affM_im, one_mul]

theorem trM_pxy (x a : ℝ) {y : ℝ} (hy : 0 < y) : trM x • pxy a hy = pxy (a + x) hy := by
  ext1
  apply Complex.ext
  · show (trM x • pxy a hy : ℍ).re = (pxy (a + x) hy).re
    rw [trM_re, pxy_re, pxy_re]
  · show (trM x • pxy a hy : ℍ).im = (pxy (a + x) hy).im
    rw [trM_im, pxy_im, pxy_im]

theorem continuous_trM (w : ℍ) : Continuous fun x : ℝ => trM x • w := by
  rw [isOpenEmbedding_coe.isInducing.continuous_iff]
  have e : (UpperHalfPlane.coe ∘ fun x : ℝ => trM x • w) = fun x : ℝ => (w : ℂ) + x := by
    funext x
    show ((trM x • w : ℍ) : ℂ) = _
    rw [trM, affM_coe]; push_cast; ring
  rw [e]; fun_prop

/-- A continuous function of period `1` with no Fourier coefficients is `0`. -/
theorem eq_zero_of_fc {f : ℝ → ℂ} (hc : Continuous f) (hper : Function.Periodic f 1)
    (h : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * f x = 0) (x : ℝ) : f x = 0 := by
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 1 0 f, AddCircle.liftIoc_zero_continuous (by simpa using (hper 0).symm) hc.continuousOn⟩
  have hF : ∀ n, fourierCoeff F n = 0 := fun n => by
    have h1 : fourierCoeff F n = fc f n := rfl
    rw [h1, fc_eq_integral]; exact h n
  have hs : Summable (fourierCoeff F) := by rw [show fourierCoeff F = fun _ => 0 from funext hF]; exact summable_zero
  have h2 := hasSum_fourier_series_of_summable hs
  simp only [hF, zero_smul] at h2
  have h3 : F = 0 := (h2.unique hasSum_zero)
  -- the value at a representative in `(0, 1]`
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Ioc (0 : ℝ) 1, f x = f y := by
    refine ⟨toIocMod one_pos 0 x, by simpa using toIocMod_mem_Ioc one_pos 0 x, ?_⟩
    rw [← self_sub_toIocDiv_zsmul]
    exact (hper.sub_zsmul_eq _).symm
  rw [hxy]
  have h5 := AddCircle.liftIoc_coe_apply (p := (1 : ℝ)) (a := 0) (f := f) (x := y) (by simpa using hy)
  have h6 : F (y : AddCircle (1 : ℝ)) = 0 := by rw [h3]; rfl
  exact h5.symm.trans h6

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem wave_coeff_zero (h : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) : coeffLine ψ 0 y = 0 := by
  have h1 := wave_coeff_odd h.smooth h.inv h.odd hy 0
  rw [neg_zero] at h1
  linear_combination h1 / 2

/-- The Fourier integral over a period of the translates of the wave. -/
theorem period_translate (h : HeckeWave ψ s lam) (n : ℤ) (w : ℍ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * ψ (trM x • w : ℍ) =
      Complex.exp (2 * π * Complex.I * n * w.re) * coeffLine ψ n w.im := by
  set φ : ℝ → ℂ := fun x => Complex.exp (-(2 * π * Complex.I * n * x)) * ψ ((x : ℂ) + (w.im : ℂ) * Complex.I) with hφ
  have hper : Function.Periodic φ 1 := fun x => by
    have h1 := slice_periodic h.inv w.im_pos x
    simp only [slice] at h1
    simp only [hφ]
    rw [h1]
    congr 1
    rw [show -(2 * π * Complex.I * n * ((x + 1 : ℝ) : ℂ)) = -(2 * π * Complex.I * n * x) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e : ∀ x : ℝ, Complex.exp (-(2 * π * Complex.I * n * x)) * ψ (trM x • w : ℍ) =
      Complex.exp (2 * π * Complex.I * n * w.re) * φ (x + w.re) := fun x => by
    simp only [hφ]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1
      rw [trM, affM_coe]
      apply Complex.ext <;> simp [add_comm]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right φ w.re, coeffLine]
  congr 1
  rw [zero_add, add_comm 1 w.re, hper.intervalIntegral_add_eq w.re 0, zero_add]

/-- **Every odd Hecke wave is an eigenfunction of every point-pair kernel**, with eigenvalue `hsel k s`. -/
theorem opk_wave {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (h : HeckeWave ψ s lam) (z : ℍ) :
    opk k (fun w => ψ w) z = hsel k s * ψ z := by
  have hψ := h.continuous_upper
  set y := z.im with hy'
  have hy : 0 < y := z.im_pos
  set z₀ : ℍ := pxy 0 hy with hz₀
  -- the translates
  have htr : ∀ x : ℝ, trM x • z₀ = pxy x hy := fun x => by rw [hz₀, trM_pxy, zero_add]
  have hG : ∀ x : ℝ, opk k (fun w => ψ w) (pxy x hy) = ∫ w : ℍ, ψ (trM x • w : ℍ) * (k (uu z₀ w) : ℂ) := fun x => by
    rw [← htr]; exact (opk_smul k (fun w => ψ w) (affM_det x 1 one_pos) z₀).symm
  have hcj : Continuous fun p : ℝ × ℍ => ψ (trM p.1 • p.2 : ℍ) := by
    refine hψ.comp ?_
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    have e : (UpperHalfPlane.coe ∘ fun p : ℝ × ℍ => trM p.1 • p.2) = fun p : ℝ × ℍ => (p.2 : ℂ) + p.1 := by
      funext p
      show ((trM p.1 • p.2 : ℍ) : ℂ) = _
      rw [trM, affM_coe]; push_cast; ring
    rw [e]
    exact (continuous_coe.comp continuous_snd).add (Complex.continuous_ofReal.comp continuous_fst)
  -- continuity in `x`
  have hGc : Continuous fun x : ℝ => opk k (fun w => ψ w) (pxy x hy) := by
    simp_rw [hG]
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have hK : IsCompact (Icc (x₀ - 1) (x₀ + 1) ×ˢ Metric.closedBall z₀ (rad R)) := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcj.continuousOn
    refine continuousAt_of_dominated (bound := fun w => ‖((M : ℝ) : ℂ) * (k (uu z₀ w) : ℂ)‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        ((hcj.comp (continuous_const.prodMk continuous_id)).mul (hk.continuous_right z₀)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)] with x hx
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ Metric.closedBall z₀ (rad R)
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Complex.norm_real]
        exact (hM (x, w) ⟨hx, hw⟩).trans (le_abs_self _)
      · have h0 : k (uu z₀ w) = 0 := hk.zero_of_dist (by rwa [Metric.mem_closedBall, not_le, dist_comm] at hw)
        simp [h0]
    · exact (hk.integrable continuous_const z₀).norm
    · exact ae_of_all _ fun w => ((hcj.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt
  have hsl : Continuous fun x : ℝ => ψ (pxy x hy) := by
    have := (contDiff_slice h.smooth hy).continuous
    exact this
  have hslp : Function.Periodic (fun x : ℝ => ψ (pxy x hy)) 1 := slice_periodic h.inv hy
  have hGp : Function.Periodic (fun x : ℝ => opk k (fun w => ψ w) (pxy x hy)) 1 := fun x => by
    simp only [hG]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    congr 1
    have h1 := slice_periodic h.inv w.im_pos (w.re + x)
    simp only [slice] at h1
    have e : ∀ x : ℝ, ((trM x • w : ℍ) : ℂ) = ((w.re + x : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := fun x => by
      rw [trM, affM_coe]; apply Complex.ext <;> simp
    rw [e, e, ← h1]; congr 1; push_cast; ring
  -- the Fourier coefficients
  obtain ⟨C, hC, -⟩ := h.coeff_numbers
  have hcoef : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * opk k (fun w => ψ w) (pxy x hy) =
      hsel k s * coeffLine ψ n y := by
    intro n
    simp_rw [hG, ← integral_const_mul]
    have hswap : Integrable (Function.uncurry fun (x : ℝ) (w : ℍ) =>
        Complex.exp (-(2 * π * Complex.I * n * x)) * (ψ (trM x • w : ℍ) * (k (uu z₀ w) : ℂ)))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
      have hc : Continuous (Function.uncurry fun (x : ℝ) (w : ℍ) =>
          Complex.exp (-(2 * π * Complex.I * n * x)) * (ψ (trM x • w : ℍ) * (k (uu z₀ w) : ℂ))) := by
        refine Continuous.mul ?_ (hcj.mul ((hk.continuous_right z₀).comp continuous_snd))
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg
      have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ (rad R)) := isCompact_Icc.prod (isCompact_closedBall _ _)
      have h1 : IntegrableOn (Function.uncurry fun (x : ℝ) (w : ℍ) =>
          Complex.exp (-(2 * π * Complex.I * n * x)) * (ψ (trM x • w : ℍ) * (k (uu z₀ w) : ℂ)))
          (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ (rad R)) (volume.prod volume) := hc.continuousOn.integrableOn_compact hK
      have h2 : IntegrableOn (Function.uncurry fun (x : ℝ) (w : ℍ) =>
          Complex.exp (-(2 * π * Complex.I * n * x)) * (ψ (trM x • w : ℍ) * (k (uu z₀ w) : ℂ)))
          (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod volume) := by
        refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
        have hw : p.2 ∉ Metric.closedBall z₀ (rad R) := fun hw => hp.2 ⟨hp.1.1, hw⟩
        have h0 : k (uu z₀ p.2) = 0 := hk.zero_of_dist (by rwa [Metric.mem_closedBall, not_le, dist_comm] at hw)
        simp [Function.uncurry, h0]
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
      refine h2.mono_measure (Measure.prod_mono (Measure.restrict_mono ?_ le_rfl) le_rfl)
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
    rw [intervalIntegral_integral_swap hswap]
    have h3 : ∀ w : ℍ, ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * (ψ (trM x • w : ℍ) * (k (uu z₀ w) : ℂ)) =
        Complex.exp (2 * π * Complex.I * n * w.re) * coeffLine ψ n w.im * (k (uu z₀ w) : ℂ) := fun w => by
      rw [← period_translate h n w, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [integral_congr_ae (ae_of_all _ h3)]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [wave_coeff_zero h hy, mul_zero]
      simp [wave_coeff_zero h (UpperHalfPlane.im_pos _)]
    · have hc : (2 * π * n : ℝ) ≠ 0 := by
        have := Real.pi_pos
        have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        positivity
      have hfr : freq n = |(2 * π * n : ℝ)| := by
        rw [freq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h4 : (fun w : ℍ => Complex.exp (2 * π * Complex.I * n * w.re) * coeffLine ψ n w.im * (k (uu z₀ w) : ℂ)) =
          fun w => (C n * Wf (s - 1 / 2) (2 * π * n) w) * (k (uu z₀ w) : ℂ) := by
        funext w
        rw [hC n hn _ w.im_pos, Wf, hfr]
        congr 1
        rw [show (Complex.I * ((2 * π * n : ℝ) : ℂ) * (w.re : ℂ)) = 2 * π * Complex.I * n * w.re by push_cast; ring]
        ring
      rw [h4]
      have h5 := opk_const_mul k (C n) (Wf (s - 1 / 2) (2 * π * n)) z₀
      rw [opk_whit hk (by rw [Complex.sub_re, h.half]; norm_num) hc] at h5
      rw [opk] at h5
      rw [h5, hC n hn y hy, Wf, hfr, hz₀, pxy_re, pxy_im, show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring]
      simp
      ring
  have hD := eq_zero_of_fc (f := fun x => opk k (fun w => ψ w) (pxy x hy) - hsel k s * ψ (pxy x hy))
    (hGc.sub (hsl.const_mul _)) (fun x => by simp only [hGp x, hslp x]) (fun n => by
      have h6 : ∀ x : ℝ, Complex.exp (-(2 * π * Complex.I * n * x)) *
          (opk k (fun w => ψ w) (pxy x hy) - hsel k s * ψ (pxy x hy)) =
          Complex.exp (-(2 * π * Complex.I * n * x)) * opk k (fun w => ψ w) (pxy x hy) -
            hsel k s * (Complex.exp (-(2 * π * Complex.I * n * x)) * ψ (pxy x hy)) := fun x => by ring
      simp_rw [h6]
      have he : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) := by fun_prop
      have i1 : IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * opk k (fun w => ψ w) (pxy x hy))
          volume 0 1 := (he.mul hGc).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x : ℝ => hsel k s * (Complex.exp (-(2 * π * Complex.I * n * x)) * ψ (pxy x hy)))
          volume 0 1 := ((he.mul hsl).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2, hcoef, intervalIntegral.integral_const_mul]
      exact sub_self _) z.re
  rw [show pxy z.re hy = z from pxy_eq z] at hD
  exact sub_eq_zero.1 hD

end RH.GravityLaw.ClassicalLimit
