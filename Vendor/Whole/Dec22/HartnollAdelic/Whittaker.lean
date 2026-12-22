import Vendor.Whole.Dec22.HartnollAdelic.SymSquare
import Theorems.Thm_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# The Whittaker expansion of Hartnoll–Yang's wave, first part

The wave `ψ` of `RH.BilliardBound.exists_hecke_wave` has period one in `x`. On each horizontal line `y > 0` it is a smooth
function of `x`, so it has a Fourier series whose coefficients `a_n(y)` decay like `n⁻²`:
`ψ(x + iy) = ∑_n a_n(y) e^{2πinx}`.

* `fc f n`: the `n`-th Fourier coefficient of a function of period one, `∫₀¹ f(x) e^{−2πinx} dx`.
* `fc_deriv`, `fc_deriv_two`: for a periodic `C²` function, `fc f n = fc f' n/(2πin)` and
  `fc f n = −fc f'' n/(4π²n²)` (`n ≠ 0`).
* `summable_fc`, `hasSum_fc`: so the coefficients are summable and the Fourier series converges to `f` at every point.
* `wave_fourier`: for the wave, `ψ(x + iy) = ∑_n a_n(y) e^{2πinx}` at every `x` and `y > 0`, with `a_n(y) = fc (ψ(· + iy)) n`,
  and `a_{−n} = −a_n` (the wave is odd under `z ↦ −z̄`), so `a_0 = 0`.
* `whittaker_ode_bessel`: `W(y) = √y K_ν(cy)` (`K_ν = ½ besselKernel ν`, `RH.Bessel.ArchBessel`) solves
  `y² W'' + (¼ − ν² − c² y²) W = 0`, the equation the coefficients of an eigenfunction of the Laplacian with
  `s(1 − s) = ¼ − ν²` satisfy at `c = 2π|n|`.

On the proof path: the Fourier coefficients of the wave are the input of its `L`-function and of the Rankin–Selberg and
Shimura integrals that `Sym²` of the wave needs (`RH.BilliardBound.wave_sym2`).
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex MeasureTheory Set Real

open scoped ContDiff MatrixGroups

/-! ## 1. Fourier coefficients of a function of period one -/

instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The `n`-th Fourier coefficient on `[0, 1]`. -/
noncomputable def fc (f : ℝ → ℂ) (n : ℤ) : ℂ := fourierCoeff (T := 1) (AddCircle.liftIoc 1 0 f) n

theorem fc_eq_on (f : ℝ → ℂ) (n : ℤ) : fc f n = fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) one_pos) f n :=
  fourierCoeff_liftIoc_eq f n

theorem fc_eq_integral (f : ℝ → ℂ) (n : ℤ) :
    fc f n = ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * f x := by
  rw [fc_eq_on, fourierCoeffOn_eq_integral]
  simp only [fourier_coe_apply, zero_add, sub_zero, div_one, one_smul, smul_eq_mul]
  congr 1
  funext x
  congr 2
  push_cast
  ring

theorem two_pi_I_n_ne_zero {n : ℤ} (hn : n ≠ 0) : (2 * π * I * n : ℂ) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp [hpi, hn', I_ne_zero]

/-- **Integration by parts on a period**: `fc f n = fc f' n / (2πin)`. -/
theorem fc_deriv {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0) (hper : f 1 = f 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    fc f n = fc f' n / (2 * π * I * n) := by
  have h := fourierCoeffOn_of_hasDerivAt (lt_add_of_pos_right (0 : ℝ) one_pos) hn (fun x _ => hf x)
    (hf'.intervalIntegrable _ _)
  rw [fc_eq_on, h, ← fc_eq_on]
  simp only [zero_add, hper, sub_self, mul_zero, zero_sub]
  push_cast
  have := two_pi_I_n_ne_zero hn
  field_simp
  ring

/-- **Twice**: `fc f n = −fc f'' n / (4π²n²)`. -/
theorem fc_deriv_two {f f' f'' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0) (hper : f 1 = f 0) (hper' : f' 1 = f' 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') :
    fc f n = -fc f'' n / (4 * π ^ 2 * n ^ 2) := by
  have hc' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  rw [fc_deriv hn hper hf hc', fc_deriv hn hper' hf' hf'']
  have := two_pi_I_n_ne_zero hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp
  rw [show (I : ℂ) ^ 2 = -1 from I_sq]
  ring

/-- A coefficient is at most the size of the function on `[0, 1]`. -/
theorem norm_fc_le {f : ℝ → ℂ} {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ M) (n : ℤ) : ‖fc f n‖ ≤ M := by
  rw [fc_eq_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun x => Complex.exp (-(2 * π * I * n * x)) * f x) (fun x hx => by
      rw [norm_mul, show -(2 * π * I * n * x) = ((-(2 * π * n * x) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have : x ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hx; exact ⟨hx.1.le, hx.2⟩
      exact hM x this)
  simpa using h

/-- **The coefficients of a periodic `C²` function are summable.** -/
theorem summable_fc {f f' f'' : ℝ → ℂ} (hper : Function.Periodic f 1) (hper' : Function.Periodic f' 1)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') :
    Summable (fc f) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf''.continuousOn
  have hb : ∀ n : ℤ, n ≠ 0 → ‖fc f n‖ ≤ M / (4 * π ^ 2) * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hper0 : f 1 = f 0 := by simpa using hper 0
    have hper0' : f' 1 = f' 0 := by simpa using hper' 0
    rw [fc_deriv_two hn hper0 hper0' hf hf' hf'', norm_div, norm_neg]
    have h1 : ‖(4 * π ^ 2 * n ^ 2 : ℂ)‖ = 4 * π ^ 2 * (n : ℝ) ^ 2 := by
      rw [show (4 * π ^ 2 * n ^ 2 : ℂ) = ((4 * π ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h1]
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have hpi : 0 < π ^ 2 := by positivity
    calc ‖fc f'' n‖ / (4 * π ^ 2 * (n : ℝ) ^ 2) ≤ M / (4 * π ^ 2 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (norm_fc_le hM n) (by positivity)
      _ = M / (4 * π ^ 2) * (1 / (n : ℝ) ^ 2) := by field_simp
  refine Summable.of_norm_bounded_eventually ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left (M / (4 * π ^ 2))) ?_
  refine Filter.eventually_cofinite.2 ((Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hn
  by_contra h0
  exact absurd (hb n h0) (not_le.2 hn)

/-- **The Fourier series of a periodic `C²` function converges to it at every point.** -/
theorem hasSum_fc {f f' f'' : ℝ → ℂ} (hper : Function.Periodic f 1) (hper' : Function.Periodic f' 1)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') (x : ℝ) :
    HasSum (fun n : ℤ => fc f n * Complex.exp (2 * π * I * n * x)) (f x) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 1 0 f, AddCircle.liftIoc_zero_continuous (by simpa using (hper 0).symm) hc.continuousOn⟩
  have hFc : ∀ n, fourierCoeff F n = fc f n := fun n => rfl
  have hsum : Summable (fourierCoeff F) := by
    have := summable_fc hper hper' hf hf' hf''
    simpa only [funext hFc] using this
  -- at the representative `t` of `x` in `(0, 1]`
  set t := toIocMod (zero_lt_one' ℝ) 0 x with ht
  have htm : t ∈ Ioc (0 : ℝ) (0 + 1) := toIocMod_mem_Ioc _ 0 x
  have h := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle (1 : ℝ))
  have hFt : F t = f t := AddCircle.liftIoc_coe_apply (by simpa using htm)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = t + k := ⟨toIocDiv (zero_lt_one' ℝ) 0 x, by
    have := self_sub_toIocDiv_zsmul (zero_lt_one' ℝ) 0 x
    rw [zsmul_eq_mul, mul_one] at this; linarith⟩
  have hfx : f x = f t := by rw [hk]; have := hper.int_mul k t; simpa using this
  rw [hfx, ← hFt]
  convert h using 1
  funext n
  rw [hFc, fourier_coe_apply, smul_eq_mul, hk]
  congr 1
  rw [Complex.ofReal_one, div_one]
  have e : (2 * π * I * n * ((t + k : ℝ) : ℂ)) = 2 * π * I * n * (t : ℂ) + (n * k : ℤ) * (2 * π * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The derivative of a function of period one has period one. -/
theorem periodic_deriv {f : ℝ → ℂ} (hper : Function.Periodic f 1) : Function.Periodic (deriv f) 1 := by
  intro x
  have h : (fun u => f (u + 1)) = f := funext hper
  rw [← deriv_comp_add_const, h]

/-- **Reflection**: if `f(−x) = −f(x)`, then `fc f (−n) = −fc f n`. -/
theorem fc_neg_of_odd {f : ℝ → ℂ} (hper : Function.Periodic f 1) (hodd : ∀ x, f (-x) = -f x)
    (n : ℤ) : fc f (-n) = -fc f n := by
  rw [fc_eq_integral, fc_eq_integral]
  set g : ℝ → ℂ := fun x => Complex.exp (-(2 * π * I * n * x)) * f x with hg
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [hg, hper x]
    congr 1
    rw [show -(2 * π * I * n * ((x + 1 : ℝ) : ℂ)) = -(2 * π * I * n * x) + (-n : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e1 : (fun x : ℝ => Complex.exp (-(2 * π * I * ((-n : ℤ) : ℂ) * x)) * f x) = fun x => -g (-x) := by
    funext x
    simp only [hg, hodd]
    push_cast
    ring_nf
  rw [e1, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
  congr 1
  have := hgper.intervalIntegral_add_eq (-1) 0
  simp only [neg_add_cancel, zero_add] at this
  rw [neg_zero, this]

/-! ## 2. The wave on horizontal lines -/

/-- The wave on the horizontal line at height `y`. -/
def slice (ψ : ℂ → ℂ) (y : ℝ) (x : ℝ) : ℂ := ψ ((x : ℂ) + (y : ℂ) * I)

theorem contDiff_slice {ψ : ℂ → ℂ} (hψ : ∀ n : ℕ, ContDiffOn ℝ n ψ upper) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ∞ (slice ψ y) := by
  have h : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 hψ
  have ha : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  exact h.comp_contDiff ha fun x => by simp [upper, hy]

/-- **The Fourier expansion of the wave on every horizontal line**: the wave of `exists_hecke_wave` has
`ψ(x + iy) = ∑_n a_n(y) e^{2πinx}` with `a_n(y) = fc (slice ψ y) n`, and `a_{−n} = −a_n`. -/
theorem wave_fourier : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    ∀ y : ℝ, 0 < y →
      (∀ x : ℝ, HasSum (fun n : ℤ => fc (slice ψ y) n * Complex.exp (2 * π * I * n * x)) (ψ ((x : ℂ) + (y : ℂ) * I))) ∧
      ∀ n : ℤ, fc (slice ψ y) (-n) = -fc (slice ψ y) n := by
  obtain ⟨ψ, s, lam, hcd, -, -, -, hinv, hodd, hlap, hre, -, hp, -, -⟩ := exists_hecke_wave
  refine ⟨ψ, s, lam, hcd, hlap, hre, hp, fun y hy => ?_⟩
  have hsm := contDiff_slice hcd hy
  have hper : Function.Periodic (slice ψ y) 1 := by
    intro x
    have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have h := hinv ModularGroup.T ⟨(x : ℂ) + (y : ℂ) * I, hz⟩
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd] at h
    simp only [slice]
    rw [← h]
    congr 1
    push_cast
    ring
  have hper' : Function.Periodic (deriv (slice ψ y)) 1 := periodic_deriv hper
  have hd1 : ContDiff ℝ ∞ (deriv (slice ψ y)) := by
    simpa using ContDiff.iterate_deriv 1 hsm
  have hd2 : ContDiff ℝ ∞ (deriv (deriv (slice ψ y))) := by
    simpa using ContDiff.iterate_deriv 2 hsm
  have hf : ∀ x, HasDerivAt (slice ψ y) (deriv (slice ψ y) x) x := fun x =>
    ((hsm.differentiable (by simp)).differentiableAt).hasDerivAt
  have hf' : ∀ x, HasDerivAt (deriv (slice ψ y)) (deriv (deriv (slice ψ y)) x) x := fun x =>
    ((hd1.differentiable (by simp)).differentiableAt).hasDerivAt
  refine ⟨fun x => ?_, fun n => ?_⟩
  · exact hasSum_fc hper hper' hf hf' hd2.continuous x
  · refine fc_neg_of_odd hper (fun x => ?_) n
    have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have h := hodd ⟨(x : ℂ) + (y : ℂ) * I, hz⟩
    simp only [slice]
    rw [← h]
    congr 1
    apply Complex.ext <;> simp

/-! ## 3. The Bessel solution of the Whittaker equation -/

open RH.Bessel.ArchBessel in
/-- **`√t K_ν(ct)` solves the Whittaker equation**: with `K = besselKernel ν` (`= 2K_ν`), `D = K'`, the function
`W(t) = √t K(ct)` has `W' = K(ct)/(2√t) + c√t D(ct)` and `W''` with `t² W'' + (¼ − ν² − c²t²) W = 0`. -/
theorem whittaker_ode_bessel (ν : ℂ) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (√u : ℂ) * besselKernel ν (c * u))
      ((1 / (2 * √t) : ℝ) * besselKernel ν (c * t) + (√t : ℂ) * (c * deriv (fun x : ℝ => besselKernel ν x) (c * t))) t ∧
    ∃ W'' : ℂ,
      HasDerivAt (fun u : ℝ => (1 / (2 * √u) : ℝ) * besselKernel ν (c * u) +
          (√u : ℂ) * (c * deriv (fun x : ℝ => besselKernel ν x) (c * u))) W'' t ∧
      (t : ℂ) ^ 2 * W'' + (1 / 4 - ν ^ 2 - (c : ℂ) ^ 2 * (t : ℂ) ^ 2) * ((√t : ℂ) * besselKernel ν (c * t)) = 0 := by
  set K : ℝ → ℂ := fun x => besselKernel ν x with hK
  set D : ℝ → ℂ := deriv K with hD
  have hct : 0 < c * t := mul_pos hc ht
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht
  have hss : √t * √t = t := Real.mul_self_sqrt ht.le
  -- derivatives of `K` and `D` at `c t`
  have hK1 : HasDerivAt K (D (c * t)) (c * t) :=
    ((hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel ν (c * t) hct).1.differentiableAt).hasDerivAt
  have hD1 := (hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel ν (c * t) hct).2
  have hlin : HasDerivAt (fun u : ℝ => c * u) c t := by simpa using (hasDerivAt_id t).const_mul c
  have hKc : HasDerivAt (fun u : ℝ => K (c * u)) (c * D (c * t)) t := by
    have := HasDerivAt.scomp (h := fun u : ℝ => c * u) t hK1 hlin
    simpa [Function.comp_def, Complex.real_smul] using this
  have hDc : HasDerivAt (fun u : ℝ => D (c * u))
      (c * ((1 + ν ^ 2 / ((c * t : ℝ) : ℂ) ^ 2) * K (c * t) - D (c * t) / ((c * t : ℝ) : ℂ))) t := by
    have := HasDerivAt.scomp (h := fun u : ℝ => c * u) t hD1 hlin
    simpa [Function.comp_def, Complex.real_smul, hK, hD] using this
  -- the square root and its derivative
  have hsq : HasDerivAt (fun u : ℝ => (√u : ℂ)) ((1 / (2 * √t) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have hinv : HasDerivAt (fun u : ℝ => ((1 / (2 * √u) : ℝ) : ℂ)) ((-(1 / (4 * t * √t)) : ℝ) : ℂ) t := by
    have h2 : HasDerivAt (fun u : ℝ => 2 * √u) (2 * (1 / (2 * √t))) t := (Real.hasDerivAt_sqrt ht.ne').const_mul 2
    have h3 : HasDerivAt (fun u : ℝ => (2 * √u)⁻¹) (-(2 * (1 / (2 * √t))) / (2 * √t) ^ 2) t := h2.inv (by positivity)
    have e : -(2 * (1 / (2 * √t))) / (2 * √t) ^ 2 = -(1 / (4 * t * √t)) := by
      rw [show (2 * √t) ^ 2 = 4 * t by rw [mul_pow, sq (√t), hss]; ring]
      field_simp
    have h1 : HasDerivAt (fun u : ℝ => 1 / (2 * √u)) (-(1 / (4 * t * √t))) t := by
      rw [← e]; simpa only [one_div] using h3
    exact h1.ofReal_comp
  refine ⟨?_, ?_⟩
  · exact hsq.mul hKc
  · refine ⟨_, (hinv.mul hKc).add (hsq.mul (hDc.const_mul (c : ℂ))), ?_⟩
    have hs0' : (√t : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hssC : ((t : ℝ) : ℂ) = (√t : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, sq, hss]
    push_cast
    rw [hssC]
    field_simp
    ring

/-! ## 4. The coefficients solve the Whittaker equation -/

/-- The derivative of `Φ` in the direction `i`, `∂_y Φ`. -/
noncomputable def dI (Φ : ℂ → ℂ) (w : ℂ) : ℂ := fderiv ℝ Φ w I

theorem contDiffOn_dI {Φ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ Φ upper) : ContDiffOn ℝ ∞ (dI Φ) upper := by
  have h1 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ Φ w) upper := h.fderiv_of_isOpen isOpen_upper (by simp)
  exact h1.clm_apply contDiffOn_const

theorem mem_upper_line (x : ℝ) {y : ℝ} (hy : 0 < y) : (x : ℂ) + (y : ℂ) * I ∈ upper := by
  simp [upper, hy]

/-- `y ↦ Φ(x + iy)` has derivative `∂_y Φ(x + iy)`. -/
theorem hasDerivAt_dI {Φ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ Φ upper) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Φ ((x : ℂ) + (t : ℂ) * I)) (dI Φ ((x : ℂ) + (y : ℂ) * I)) y := by
  have hdiff : DifferentiableAt ℝ Φ ((x : ℂ) + (y : ℂ) * I) :=
    (h.differentiableOn (by simp)).differentiableAt (isOpen_upper.mem_nhds (mem_upper_line x hy))
  have hin : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
    have := ((hasDerivAt_id y).ofReal_comp).mul_const I
    simpa using this.const_add (x : ℂ)
  have := hdiff.hasFDerivAt.comp_hasDerivAt y hin
  simpa [dI, Function.comp_def] using this

/-- **The Laplacian on a horizontal line**: `Δψ(x + iy) = −y² (∂²_x ψ + ∂²_y ψ)`. -/
theorem hypLap_line {Φ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ Φ upper) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    RH.Paths.Scattering.hypLap Φ ((x : ℂ) + (y : ℂ) * I) =
      -((y : ℂ) ^ 2) * (deriv (deriv (slice Φ y)) x + dI (dI Φ) ((x : ℂ) + (y : ℂ) * I)) := by
  have hev : (fun t : ℝ => deriv (fun y' : ℝ => Φ ((x : ℂ) + (y' : ℂ) * I)) t) =ᶠ[nhds y]
      fun t => dI Φ ((x : ℂ) + (t : ℂ) * I) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun t ht => (hasDerivAt_dI h x ht).deriv
  have e2 : deriv (fun t : ℝ => deriv (fun y' : ℝ => Φ ((x : ℂ) + (y' : ℂ) * I)) t) y =
      dI (dI Φ) ((x : ℂ) + (y : ℂ) * I) := by
    rw [hev.deriv_eq]; exact (hasDerivAt_dI (contDiffOn_dI h) x hy).deriv
  unfold RH.Paths.Scattering.hypLap
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [hre, him, e2]
  rfl

/-- **Differentiating a coefficient in `y`.** -/
theorem hasDerivAt_coef {Φ Ψ : ℂ → ℂ} (hΦ : ContinuousOn Φ upper) (hΨ : ContinuousOn Ψ upper)
    (hd : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => Φ ((x : ℂ) + (t : ℂ) * I)) (Ψ ((x : ℂ) + (y : ℂ) * I)) y)
    (n : ℤ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ => ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * Φ ((x : ℂ) + (y : ℂ) * I))
      (∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * Ψ ((x : ℂ) + (y₀ : ℂ) * I)) y₀ := by
  set e : ℝ → ℂ := fun x => Complex.exp (-(2 * π * I * n * x)) with he_def
  have he : Continuous e := by fun_prop
  have hne : ∀ x, ‖e x‖ = 1 := fun x => by
    rw [he_def]
    simp only
    rw [show -(2 * π * I * n * x) = ((-(2 * π * n * x) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hline : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I := by fun_prop
  have hcΦ : ∀ y : ℝ, 0 < y → Continuous fun x : ℝ => Φ ((x : ℂ) + (y : ℂ) * I) := fun y hy =>
    hΦ.comp_continuous (by fun_prop) fun x => mem_upper_line x hy
  have hcΨ : ∀ y : ℝ, 0 < y → Continuous fun x : ℝ => Ψ ((x : ℂ) + (y : ℂ) * I) := fun y hy =>
    hΨ.comp_continuous (by fun_prop) fun x => mem_upper_line x hy
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc (0 : ℝ) 1 ×ˢ Icc (y₀ / 2) (2 * y₀)) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hline
  have hKu : K ⊆ upper := by
    rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
    exact mem_upper_line x (by linarith [hy.1])
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hΨ.mono hKu)
  have hs : Ioo (y₀ / 2) (2 * y₀) ∈ nhds y₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun (y : ℝ) (x : ℝ) => e x * Φ ((x : ℂ) + (y : ℂ) * I))
    (F' := fun (y : ℝ) (x : ℝ) => e x * Ψ ((x : ℂ) + (y : ℂ) * I))
    (x₀ := y₀) (bound := fun _ => B) hs
    (Filter.eventually_of_mem hs fun (y : ℝ) hy => (he.mul (hcΦ y (by linarith [hy.1]))).aestronglyMeasurable)
    ((he.mul (hcΦ y₀ hy₀)).intervalIntegrable 0 1)
    ((he.mul (hcΨ y₀ hy₀)).aestronglyMeasurable)
    (ae_of_all _ fun (x : ℝ) hx (y : ℝ) hy => by
      rw [norm_mul, hne, one_mul]
      have hx' : x ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hx; exact ⟨hx.1.le, hx.2⟩
      exact hB _ ⟨(x, y), ⟨hx', hy.1.le, hy.2.le⟩, rfl⟩)
    intervalIntegrable_const
    (ae_of_all _ fun (x : ℝ) _ (y : ℝ) hy => (hd x y (by linarith [hy.1] : 0 < y)).const_mul (e x))
  exact key.2

/-- **The Fourier coefficients of an eigenfunction solve the Whittaker equation**: if `Φ` is smooth on the upper half
plane, has period one and `Δ Φ = λ Φ`, then for `n ≠ 0` the coefficient `a(y) = fc (slice Φ y) n` has derivatives
`a'`, `a''` on `y > 0` with `y² a'' + (λ − 4π²n²y²) a = 0`. -/
theorem coef_whittaker {Φ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ Φ upper) (hper : ∀ y : ℝ, 0 < y → Function.Periodic (slice Φ y) 1)
    {lam : ℂ} (hlap : ∀ (x : ℝ) {y : ℝ}, 0 < y →
      RH.Paths.Scattering.hypLap Φ ((x : ℂ) + (y : ℂ) * I) = lam * Φ ((x : ℂ) + (y : ℂ) * I))
    {n : ℤ} (hn : n ≠ 0) :
    ∃ A1 A2 : ℝ → ℂ, ∀ y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => fc (slice Φ t) n) (A1 y) y ∧ HasDerivAt A1 (A2 y) y ∧
      (y : ℂ) ^ 2 * A2 y + (lam - 4 * π ^ 2 * n ^ 2 * (y : ℂ) ^ 2) * fc (slice Φ y) n = 0 := by
  have hE : Continuous fun x : ℝ => Complex.exp (-(2 * π * I * n * x)) := by fun_prop
  have hG : ContDiffOn ℝ ∞ (dI Φ) upper := contDiffOn_dI h
  have hH : ContDiffOn ℝ ∞ (dI (dI Φ)) upper := contDiffOn_dI hG
  refine ⟨fun y : ℝ => ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * dI Φ ((x : ℂ) + (y : ℂ) * I),
    fun y : ℝ => ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * dI (dI Φ) ((x : ℂ) + (y : ℂ) * I),
    fun y hy => ⟨?_, ?_, ?_⟩⟩
  · have hfun : (fun t : ℝ => fc (slice Φ t) n) =
        fun t : ℝ => ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * Φ ((x : ℂ) + (t : ℂ) * I) :=
      funext fun t => fc_eq_integral _ n
    rw [hfun]
    exact hasDerivAt_coef h.continuousOn hG.continuousOn (fun x y hy => hasDerivAt_dI h x hy) n hy
  · exact hasDerivAt_coef hG.continuousOn hH.continuousOn (fun x y hy => hasDerivAt_dI hG x hy) n hy
  · -- the slice and its derivatives
    have hsm : ContDiff ℝ ∞ (slice Φ y) := by
      have ha : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
        Complex.ofRealCLM.contDiff.add contDiff_const
      exact h.comp_contDiff ha fun x => mem_upper_line x hy
    have hd1 : ContDiff ℝ ∞ (deriv (slice Φ y)) := by simpa using ContDiff.iterate_deriv 1 hsm
    have hd2 : ContDiff ℝ ∞ (deriv (deriv (slice Φ y))) := by simpa using ContDiff.iterate_deriv 2 hsm
    have hf : ∀ x, HasDerivAt (slice Φ y) (deriv (slice Φ y) x) x := fun x =>
      ((hsm.differentiable (by simp)).differentiableAt).hasDerivAt
    have hf' : ∀ x, HasDerivAt (deriv (slice Φ y)) (deriv (deriv (slice Φ y)) x) x := fun x =>
      ((hd1.differentiable (by simp)).differentiableAt).hasDerivAt
    have hp := hper y hy
    have hp0 : slice Φ y 1 = slice Φ y 0 := by simpa using hp 0
    have hp0' : deriv (slice Φ y) 1 = deriv (slice Φ y) 0 := by simpa using periodic_deriv hp 0
    have h2 := fc_deriv_two hn hp0 hp0' hf hf' hd2.continuous
    -- `y² ∂²_y Φ = −λ Φ − y² ∂²_x Φ` on the line
    have hpt : ∀ x : ℝ, (y : ℂ) ^ 2 * dI (dI Φ) ((x : ℂ) + (y : ℂ) * I) =
        -lam * slice Φ y x - (y : ℂ) ^ 2 * deriv (deriv (slice Φ y)) x := by
      intro x
      have h1 := hlap x hy
      rw [hypLap_line h x hy] at h1
      simp only [slice]
      linear_combination -h1
    have hI : (y : ℂ) ^ 2 * ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * dI (dI Φ) ((x : ℂ) + (y : ℂ) * I) =
        -lam * fc (slice Φ y) n - (y : ℂ) ^ 2 * fc (deriv (deriv (slice Φ y))) n := by
      have hi1 : IntervalIntegrable (fun x : ℝ => -lam * (Complex.exp (-(2 * π * I * n * x)) * slice Φ y x)) volume 0 1 :=
        (continuous_const.mul (hE.mul hsm.continuous)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun x : ℝ => (y : ℂ) ^ 2 * (Complex.exp (-(2 * π * I * n * x)) * deriv (deriv (slice Φ y)) x)) volume 0 1 :=
        (continuous_const.mul (hE.mul hd2.continuous)).intervalIntegrable _ _
      rw [fc_eq_integral, fc_eq_integral, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      linear_combination (Complex.exp (-(2 * π * I * n * x))) * hpt x
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hfc2 : fc (deriv (deriv (slice Φ y))) n = -(4 * π ^ 2 * n ^ 2) * fc (slice Φ y) n := by
      rw [h2]; field_simp
    beta_reduce
    rw [hI, hfc2]
    ring

/-- A function on the upper half plane invariant under `z ↦ z + 1` has slices of period one. -/
theorem slice_periodic {Φ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), Φ (γ • z : UpperHalfPlane) = Φ z)
    {y : ℝ} (hy : 0 < y) : Function.Periodic (slice Φ y) 1 := by
  intro x
  have h := hinv ModularGroup.T ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd] at h
  simp only [slice]
  rw [← h]
  congr 1
  push_cast
  ring

/-- **The Whittaker equation for Hartnoll–Yang's wave**: for `n ≠ 0` the coefficient `a_n(y) = fc (slice ψ y) n` has
derivatives `a_n'`, `a_n''` on `y > 0` with `y² a_n'' + (¼ − ν² − (2π|n|)² y²) a_n = 0`, `ν = s − ½`: the equation that
`√y K_ν(2π|n|y)` solves (`whittaker_ode_bessel`). -/
theorem wave_whittaker : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    ∀ n : ℤ, n ≠ 0 → ∃ A1 A2 : ℝ → ℂ, ∀ y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => fc (slice ψ t) n) (A1 y) y ∧ HasDerivAt A1 (A2 y) y ∧
      (y : ℂ) ^ 2 * A2 y + (1 / 4 - (s - 1 / 2) ^ 2 - ((2 * π * |(n : ℝ)| : ℝ) : ℂ) ^ 2 * (y : ℂ) ^ 2) *
        fc (slice ψ y) n = 0 := by
  obtain ⟨ψ, s, lam, hcd, -, -, -, hinv, -, hlap, hre, -, hp, -, -⟩ := exists_hecke_wave
  refine ⟨ψ, s, lam, hlap, hre, hp, fun n hn => ?_⟩
  have h : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 hcd
  have hlap' : ∀ (x : ℝ) {y : ℝ}, 0 < y →
      RH.Paths.Scattering.hypLap ψ ((x : ℂ) + (y : ℂ) * I) = RH.SelbergHalf.lap 2 s * ψ ((x : ℂ) + (y : ℂ) * I) :=
    fun x y hy => hlap ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  obtain ⟨A1, A2, hA⟩ := coef_whittaker h (fun y hy => slice_periodic hinv hy) hlap' hn
  refine ⟨A1, A2, fun y hy => ⟨(hA y hy).1, (hA y hy).2.1, ?_⟩⟩
  have e1 : RH.SelbergHalf.lap 2 s = 1 / 4 - (s - 1 / 2) ^ 2 := by
    unfold RH.SelbergHalf.lap; push_cast; ring
  have e2 : ((2 * π * |(n : ℝ)| : ℝ) : ℂ) ^ 2 = 4 * π ^ 2 * n ^ 2 := by
    rw [← Complex.ofReal_pow, mul_pow, sq_abs]; push_cast; ring
  have := (hA y hy).2.2
  rw [e1] at this
  rw [e2]
  exact this

end RH.BilliardBound
