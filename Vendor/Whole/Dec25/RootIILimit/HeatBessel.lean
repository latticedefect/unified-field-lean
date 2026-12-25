import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bessel's functions `J₀`, `J₁`, and `z (J₀² + J₁²) → 2/π`

`J0 z = (1/π) ∫₀^π cos (z sin θ) dθ`, `J1 = −J0'`. Mathlib and the tree have no Bessel function of the first kind with its size at infinity (searched by name on 2026-12-25: the tree has `I` and `K`).

* `hasDerivAt_J0`, `hasDerivAt_zJ1`: `J₀' = −J₁`, `(z J₁)' = z J₀`: Bessel's equation. `J0_zero`, `J1_le`.
* **`bessel_energy`**: `z (J₀(z)² + J₁(z)²) → 2/π` as `z → ∞`.

The proof: `hk z = ∫_ℝ e^{(i − x²) z} (x² − 2i)^{−1/2} dx` solves the same equation for `z > 0` (a total derivative in `x`), so `z (J₀ hk' + J₁ hk)` is constant (`wronskian_const`); near `0` it is
`−∫ |x| e^{−x²} = −1`, and near infinity `√z e^{−iz} hk → γ`, `√z e^{−iz} hk' → iγ` with `|γ|² = π/2`. No stationary phase.

Used: Mathlib only. New here: all of it (the mathematics is classical).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Filter Topology MeasureTheory

/-! ## 1. `J₀`, `J₁` -/

/-- Bessel's `J₀`. -/
def J0 (z : ℝ) : ℝ := 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.sin θ)

/-- Bessel's `J₁`, as `−J₀'`. -/
def J1 (z : ℝ) : ℝ := 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.sin (z * Real.sin θ)

/-- The derivative of `J₁`. -/
def J1' (z : ℝ) : ℝ := 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos (z * Real.sin θ)

theorem hasDerivAt_J0 (z : ℝ) : HasDerivAt J0 (-J1 z) z := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := Real.pi) (F := fun z θ => Real.cos (z * Real.sin θ))
    (F' := fun z θ => -(Real.sin θ * Real.sin (z * Real.sin θ))) (x₀ := z) (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun x => (by fun_prop : Continuous fun θ => Real.cos (x * Real.sin θ)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ => Real.cos (z * Real.sin θ)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun θ => -(Real.sin θ * Real.sin (z * Real.sin θ))).aestronglyMeasurable
    (Eventually.of_forall fun θ _ x _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (norm_nonneg _) (Real.abs_sin_le_one _))
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ x _ => (((hasDerivAt_id x).mul_const (Real.sin θ)).cos).congr_deriv (by simp; ring))).2
  refine (h.const_mul (1 / Real.pi)).congr_deriv ?_
  rw [intervalIntegral.integral_neg, J1]; ring

theorem hasDerivAt_J1 (z : ℝ) : HasDerivAt J1 (J1' z) z := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := Real.pi) (F := fun z θ => Real.sin θ * Real.sin (z * Real.sin θ))
    (F' := fun z θ => Real.sin θ ^ 2 * Real.cos (z * Real.sin θ)) (x₀ := z) (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun x => (by fun_prop : Continuous fun θ => Real.sin θ * Real.sin (x * Real.sin θ)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ => Real.sin θ * Real.sin (z * Real.sin θ)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun θ => Real.sin θ ^ 2 * Real.cos (z * Real.sin θ)).aestronglyMeasurable
    (Eventually.of_forall fun θ _ x _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (Real.abs_sin_le_one _)) (norm_nonneg _) (Real.abs_cos_le_one _))
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ x _ => ((((hasDerivAt_id x).mul_const (Real.sin θ)).sin).const_mul (Real.sin θ)).congr_deriv (by simp; ring))).2
  exact h.const_mul (1 / Real.pi)

/-- `z (J₀ − J₁') = J₁`: an integration by parts. -/
theorem J_rec (z : ℝ) : z * (J0 z - J1' z) = J1 z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi) (f := fun θ => Real.cos θ * Real.sin (z * Real.sin θ))
    (f' := fun θ => z * (Real.cos (z * Real.sin θ) - Real.sin θ ^ 2 * Real.cos (z * Real.sin θ)) - Real.sin θ * Real.sin (z * Real.sin θ))
    (fun θ _ => ((Real.hasDerivAt_cos θ).mul (((Real.hasDerivAt_sin θ).const_mul z).sin)).congr_deriv (by
      have := Real.sin_sq_add_cos_sq θ
      linear_combination z * Real.cos (z * Real.sin θ) * this))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_zero] at h
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h
  rw [J0, J1, J1']
  linear_combination (1 / Real.pi) * h

theorem J0_zero : J0 0 = 1 := by
  have := Real.pi_pos.ne'
  simp [J0, this]

theorem J1_zero : J1 0 = 0 := by simp [J1]

theorem J1'_abs_le (z : ℝ) : |J1' z| ≤ 1 := by
  have hp := Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := 1) (f := fun θ => Real.sin θ ^ 2 * Real.cos (z * Real.sin θ)) fun θ _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (Real.abs_sin_le_one _)) (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [one_mul, sub_zero, abs_of_pos hp, Real.norm_eq_abs] at h
  rw [J1', abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hp, mul_one]
  exact h

/-- `|J₁(z)| ≤ |z|`. -/
theorem J1_le (z : ℝ) : |J1 z| ≤ |z| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := J1) (f' := J1') (C := 1) (x := 0) (y := z)
    (fun x _ => (hasDerivAt_J1 x).hasDerivWithinAt) (fun x _ => J1'_abs_le x) (mem_univ _) (mem_univ _)
  simpa [J1_zero] using h

/-! ## 2. The other solution -/

/-- The weight `(x² − 2i)^{−1/2}`. -/
def cw (x : ℝ) : ℂ := ((x : ℂ) ^ 2 - 2 * Complex.I) ^ ((-(1 / 2) : ℝ) : ℂ)

theorem slit (x : ℝ) : (x : ℂ) ^ 2 - 2 * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  rw [← Complex.ofReal_pow, Complex.sub_im, Complex.ofReal_im]; simp

theorem cw_continuous : Continuous cw := (by fun_prop : Continuous fun x : ℝ => (x : ℂ) ^ 2 - 2 * Complex.I).cpow continuous_const fun x => slit x

theorem norm_base (x : ℝ) : ‖(x : ℂ) ^ 2 - 2 * Complex.I‖ = √(x ^ 4 + 4) := by
  have e : (x : ℂ) ^ 2 - 2 * Complex.I = ((x ^ 2 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.norm_add_mul_I]; congr 1; ring

theorem norm_cw (x : ℝ) : ‖cw x‖ = √(x ^ 4 + 4) ^ (-(1 / 2) : ℝ) := by rw [cw, Complex.norm_cpow_real, norm_base]

theorem norm_cw_le (x : ℝ) : ‖cw x‖ ≤ 1 := by
  rw [norm_cw]
  exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (x ^ 2)])) (by norm_num)

theorem norm_cw_zero : ‖cw 0‖ ^ 2 = 1 / 2 := by
  rw [norm_cw, show (0 : ℝ) ^ 4 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- `|x| |(x² − 2i)^{−1/2}| ≤ 1`. -/
theorem abs_mul_norm_cw_le (x : ℝ) : |x| * ‖cw x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < |x| := abs_pos.2 hx
  have h1 : |x| ^ 2 ≤ √(x ^ 4 + 4) := Real.le_sqrt_of_sq_le (by rw [← pow_mul, pow_mul', sq_abs]; nlinarith)
  rw [norm_cw]
  have h2 : √(x ^ 4 + 4) ^ (-(1 / 2) : ℝ) ≤ (|x| ^ 2) ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have h3 : (|x| ^ 2) ^ (-(1 / 2) : ℝ) = |x|⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le, ← Real.rpow_neg_one]; norm_num
  rw [h3] at h2
  calc |x| * √(x ^ 4 + 4) ^ (-(1 / 2) : ℝ) ≤ |x| * |x|⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hx'.ne'

/-- The exponent. -/
def ex (x : ℝ) : ℂ := Complex.I - (x : ℂ) ^ 2

theorem ex_continuous : Continuous ex := by unfold ex; fun_prop

theorem norm_exp_ex (x z : ℝ) : ‖Complex.exp (ex x * z)‖ = Real.exp (-z * x ^ 2) := by
  rw [Complex.norm_exp, ex, Complex.re_mul_ofReal, Complex.sub_re, Complex.I_re, ← Complex.ofReal_pow, Complex.ofReal_re]; congr 1; ring

theorem norm_ex_le (x : ℝ) : ‖ex x‖ ≤ 1 + x ^ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_I, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem int_poly {B : ℝ} (hB : 0 < B) : Integrable fun x : ℝ => (1 + x ^ 2) ^ 2 * Real.exp (-B * x ^ 2) := by
  have i0 := integrable_exp_neg_mul_sq hB
  have i2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-B * x ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hB (show (-1 : ℝ) < 2 by norm_num)
  have i4 : Integrable fun x : ℝ => x ^ 4 * Real.exp (-B * x ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hB (show (-1 : ℝ) < (4 : ℕ) by norm_num)
    simpa only [Real.rpow_natCast] using this
  refine ((i0.add (i2.const_mul 2)).add i4).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]; ring

/-- The transform of `ex^j · cw`. -/
def hk (j : ℕ) (z : ℝ) : ℂ := ∫ x : ℝ, Complex.exp (ex x * z) * (ex x ^ j * cw x)

theorem hk_cont (j : ℕ) (z : ℝ) : Continuous fun x : ℝ => Complex.exp (ex x * z) * (ex x ^ j * cw x) :=
  (Complex.continuous_exp.comp (ex_continuous.mul continuous_const)).mul ((ex_continuous.pow j).mul cw_continuous)

theorem hk_bound {j : ℕ} (hj : j ≤ 2) (x z : ℝ) : ‖Complex.exp (ex x * z) * (ex x ^ j * cw x)‖ ≤ (1 + x ^ 2) ^ 2 * Real.exp (-z * x ^ 2) := by
  rw [norm_mul, norm_exp_ex, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [norm_mul, norm_pow]
  calc ‖ex x‖ ^ j * ‖cw x‖ ≤ (1 + x ^ 2) ^ j * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_ex_le x) j) (norm_cw_le x) (norm_nonneg _) (by positivity)
    _ ≤ (1 + x ^ 2) ^ 2 := by rw [mul_one]; exact pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) hj

theorem hk_int {j : ℕ} (hj : j ≤ 2) {z : ℝ} (hz : 0 < z) : Integrable fun x : ℝ => Complex.exp (ex x * z) * (ex x ^ j * cw x) :=
  (int_poly hz).mono' (hk_cont j z).aestronglyMeasurable (Eventually.of_forall fun x => hk_bound hj x z)

theorem hasDerivAt_hk {j : ℕ} (hj : j + 1 ≤ 2) {z : ℝ} (hz : 0 < z) : HasDerivAt (hk j) (hk (j + 1) z) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (z : ℝ) (x : ℝ) => Complex.exp (ex x * z) * (ex x ^ j * cw x))
    (F' := fun (z : ℝ) (x : ℝ) => Complex.exp (ex x * z) * (ex x ^ (j + 1) * cw x)) (bound := fun x => (1 + x ^ 2) ^ 2 * Real.exp (-(z / 2) * x ^ 2))
    (Ioi_mem_nhds (show z / 2 < z by linarith)) (Eventually.of_forall fun y => (hk_cont j y).aestronglyMeasurable) (hk_int (by omega) hz) (hk_cont (j + 1) z).aestronglyMeasurable
    (Eventually.of_forall fun x y hy => (hk_bound hj x y).trans ?_) (int_poly (by linarith)) (Eventually.of_forall fun x y _ => ?_)).2
  · have hy : z / 2 < y := hy
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [sq_nonneg x]
  · have h1 : HasDerivAt (fun y : ℝ => ex x * (y : ℂ)) (ex x) y := by simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (ex x)
    exact (h1.cexp.mul_const _).congr_deriv (by rw [pow_succ]; ring)

/-- Bessel's equation for the other solution: `z hk'' + hk' + z hk = 0`. -/
theorem hk_ode {z : ℝ} (hz : 0 < z) : z * hk 2 z + hk 1 z + z * hk 0 z = 0 := by
  -- the integrand is `−½ (x (x² − 2i)^{1/2} e^{(i − x²)z})'`
  set m : ℝ → ℂ := fun x => (x : ℂ) * (((x : ℂ) ^ 2 - 2 * Complex.I) * cw x) with hm
  have hc : ∀ x : ℝ, HasDerivAt cw (-(x : ℂ) * ((x : ℂ) ^ 2 - 2 * Complex.I)⁻¹ * cw x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 - 2 * Complex.I) (2 * (x : ℂ)) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).pow 2).sub_const (2 * Complex.I)
    have h2 := ((hasDerivAt_id ((x : ℂ) ^ 2 - 2 * Complex.I)).cpow_const (c := ((-(1 / 2) : ℝ) : ℂ)) (slit x)).comp x h1
    refine h2.congr_deriv ?_
    simp only [id]
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero (slit x)), Complex.cpow_one, cw]
    push_cast; ring
  have hd : ∀ x : ℝ, HasDerivAt (fun x => m x * Complex.exp (ex x * z))
      (-2 * (z * (Complex.exp (ex x * z) * (ex x ^ 2 * cw x)) + Complex.exp (ex x * z) * (ex x ^ 1 * cw x) + z * (Complex.exp (ex x * z) * (ex x ^ 0 * cw x)))) x := fun x => by
    have h0 := (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 - 2 * Complex.I) (2 * (x : ℂ)) x := by
      simpa using (h0.pow 2).sub_const (2 * Complex.I)
    have h2 : HasDerivAt (fun x : ℝ => ex x * (z : ℂ)) (-(2 * (x : ℂ)) * z) x := by
      have : HasDerivAt ex (-(2 * (x : ℂ))) x := by
        have := (h0.pow 2).const_sub Complex.I
        exact this.congr_deriv (by simp)
      exact this.mul_const _
    refine ((h0.mul (h1.mul (hc x))).mul h2.cexp).congr_deriv ?_
    have hne := Complex.slitPlane_ne_zero (slit x)
    have e : ((x : ℂ) ^ 2 - 2 * Complex.I) * ((x : ℂ) ^ 2 - 2 * Complex.I)⁻¹ = 1 := mul_inv_cancel₀ hne
    simp only [Pi.mul_apply, id, ex]
    generalize Complex.exp _ = E
    generalize ((x : ℂ) ^ 2 - 2 * Complex.I)⁻¹ = y at e ⊢
    push_cast
    linear_combination (-(x : ℂ) ^ 2 * cw x * E) * e + 2 * z * E * cw x * Complex.I_sq
  have i2 := (hk_int (j := 2) le_rfl hz).const_mul (z : ℂ)
  have i1 := hk_int (j := 1) (by norm_num) hz
  have i0 := (hk_int (j := 0) (by norm_num) hz).const_mul (z : ℂ)
  have hmi : Integrable fun x => m x * Complex.exp (ex x * z) := by
    refine ((int_poly hz).const_mul 2).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((Complex.continuous_ofReal.mul ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) ^ 2 - 2 * Complex.I).mul cw_continuous)).mul
        (Complex.continuous_exp.comp (ex_continuous.mul continuous_const))).aestronglyMeasurable
    · rw [norm_mul, norm_exp_ex, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have e1 : ‖(x : ℂ) ^ 2 - 2 * Complex.I‖ ≤ x ^ 2 + 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp
      calc ‖m x‖ = |x| * ‖cw x‖ * ‖(x : ℂ) ^ 2 - 2 * Complex.I‖ := by simp only [hm]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ 1 * (x ^ 2 + 2) := mul_le_mul (abs_mul_norm_cw_le x) e1 (norm_nonneg _) zero_le_one
        _ ≤ 2 * (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (((i2.add i1).add i0).const_mul (-2)) hmi
  have e1 := integral_add (i2.add i1) i0
  have e2 := integral_add i2 i1
  simp only [Pi.add_apply] at e1
  rw [integral_const_mul, e1, e2, integral_const_mul, integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by norm_num)

/-! ## 3. The constant -/

/-- `z (J₀ hk' + J₁ hk)`. -/
def wr (z : ℝ) : ℂ := z * (J0 z * hk 1 z + J1 z * hk 0 z)

theorem wr_const {z z' : ℝ} (hz : 0 < z) (hz' : 0 < z') : wr z = wr z' := by
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt wr 0 (Ioi 0) y := fun y hy => by
    have hy : 0 < y := hy
    have k1 := ((hasDerivAt_J0 y).ofReal_comp.mul (hasDerivAt_hk (j := 1) (by norm_num) hy)).add ((hasDerivAt_J1 y).ofReal_comp.mul (hasDerivAt_hk (j := 0) (by norm_num) hy))
    refine (((hasDerivAt_id y).ofReal_comp.mul k1).congr_deriv ?_).hasDerivWithinAt
    have o := hk_ode hy
    have r : (y : ℂ) * ((J0 y : ℂ) - (J1' y : ℂ)) = (J1 y : ℂ) := by
      have := congrArg Complex.ofReal (J_rec y); push_cast at this; exact this
    simp only [Pi.add_apply, Pi.mul_apply, id, Nat.reduceAdd]
    push_cast
    linear_combination (J0 y : ℂ) * o - hk 0 y * r
  have h := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun _ _ => by simp) hz' hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- The change of the scale `x = v/√z`. -/
theorem scale {z : ℝ} (hz : 0 < z) (f : ℝ → ℂ) : ((√z : ℝ) : ℂ) * ∫ x, f x = ∫ v, f (v / √z) := by
  rw [Measure.integral_comp_div, abs_of_pos (Real.sqrt_pos.2 hz), Complex.real_smul]

theorem exp_split {z : ℝ} (hz : 0 < z) (v : ℝ) : Complex.exp (-(Complex.I * z)) * Complex.exp (ex (v / √z) * z) = ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  have h : ((√z : ℝ) : ℂ) ^ 2 = z := by rw [← Complex.ofReal_pow, Real.sq_sqrt hz.le]
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [ex]; push_cast; rw [div_pow, h]; field_simp; ring

theorem scaled {j : ℕ} {z : ℝ} (hz : 0 < z) :
    ((√z : ℝ) : ℂ) * Complex.exp (-(Complex.I * z)) * hk j z = ∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ) * (ex (v / √z) ^ j * cw (v / √z)) := by
  rw [mul_comm ((√z : ℝ) : ℂ), mul_assoc, hk, scale hz, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [← mul_assoc, exp_split hz]

/-- At infinity: `√z e^{−iz} hk j → i^j cw(0) √π`. -/
theorem hk_atTop {j : ℕ} (hj : j ≤ 2) : Tendsto (fun z : ℝ => ((√z : ℝ) : ℂ) * Complex.exp (-(Complex.I * z)) * hk j z) atTop (𝓝 (Complex.I ^ j * cw 0 * √Real.pi)) := by
  have h : Tendsto (fun z : ℝ => ∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ) * (ex (v / √z) ^ j * cw (v / √z))) atTop (𝓝 (∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ) * (ex 0 ^ j * cw 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => (1 + v ^ 2) ^ 2 * Real.exp (-1 * v ^ 2)) ?_ ?_ (int_poly one_pos) ?_
    · refine Eventually.of_forall fun z => Continuous.aestronglyMeasurable ?_
      have : Continuous fun v : ℝ => v / √z := by fun_prop
      exact (by fun_prop : Continuous fun v : ℝ => ((Real.exp (-v ^ 2) : ℝ) : ℂ)).mul (((ex_continuous.comp this).pow j).mul (cw_continuous.comp this))
    · filter_upwards [eventually_ge_atTop 1] with z hz
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hv : (v / √z) ^ 2 ≤ v ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by linarith)]; exact div_le_self (sq_nonneg _) hz
      rw [norm_mul, norm_pow]
      calc ‖ex (v / √z)‖ ^ j * ‖cw (v / √z)‖ ≤ (1 + v ^ 2) ^ j * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_ex_le _).trans (by linarith)) j) (norm_cw_le _) (norm_nonneg _) (by positivity)
        _ ≤ (1 + v ^ 2) ^ 2 := by rw [mul_one]; exact pow_le_pow_right₀ (by nlinarith [sq_nonneg v]) hj
    · refine Eventually.of_forall fun v => ?_
      have h0 : Tendsto (fun z : ℝ => v / √z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      exact ((((ex_continuous.tendsto 0).comp h0).pow j).mul ((cw_continuous.tendsto 0).comp h0)).const_mul _
  have e : ∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ) * (ex 0 ^ j * cw 0) = Complex.I ^ j * cw 0 * √Real.pi := by
    have g := integral_gaussian 1
    rw [div_one] at g
    simp only [neg_one_mul] at g
    rw [integral_mul_const, integral_complex_ofReal, g, ex]; push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  exact (scaled hz).symm

theorem mul_cpow_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (c : ℂ) : ((r : ℂ) * w) ^ c = (r : ℂ) ^ c * w ^ c := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hw), Complex.cpow_def_of_ne_zero hr', Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr hw, add_mul, Complex.exp_add,
    Complex.ofReal_log hr.le]

/-- At `0`: `z hk' → −1`. -/
theorem hk_zero : Tendsto (fun z : ℝ => (z : ℂ) * (Complex.exp (-(Complex.I * z)) * hk 1 z)) (𝓝[>] 0) (𝓝 (-1)) := by
  have key : ∀ z : ℝ, 0 < z → (z : ℂ) * (Complex.exp (-(Complex.I * z)) * hk 1 z) =
      ∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ) * ((Complex.I * z - (v : ℂ) ^ 2) * ((v : ℂ) ^ 2 - 2 * Complex.I * z) ^ ((-(1 / 2) : ℝ) : ℂ)) := fun z hz => by
    have hs : ((√z : ℝ) : ℂ) ^ 2 = z := by rw [← Complex.ofReal_pow, Real.sq_sqrt hz.le]
    have hs0 : ((√z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hz).ne'
    have h1 : (z : ℂ) * (Complex.exp (-(Complex.I * z)) * hk 1 z) = ((√z : ℝ) : ℂ) * (((√z : ℝ) : ℂ) * Complex.exp (-(Complex.I * z)) * hk 1 z) := by
      rw [← hs]; ring
    rw [h1, scaled hz, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [pow_one]
    have e1 : (z : ℂ) * ex (v / √z) = Complex.I * z - (v : ℂ) ^ 2 := by
      have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
      rw [ex]; push_cast; rw [div_pow, hs]; field_simp
    have e2 : cw (v / √z) = ((√z : ℝ) : ℂ) * ((v : ℂ) ^ 2 - 2 * Complex.I * z) ^ ((-(1 / 2) : ℝ) : ℂ) := by
      have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
      have b : (v : ℂ) ^ 2 - 2 * Complex.I * z = ((z : ℝ) : ℂ) * (((v / √z : ℝ) : ℂ) ^ 2 - 2 * Complex.I) := by
        push_cast; rw [div_pow, hs]; field_simp
      rw [b, mul_cpow_pos hz (Complex.slitPlane_ne_zero (slit _)), cw, ← mul_assoc, ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul]
      have : √z * z ^ (-(1 / 2) : ℝ) = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz]; norm_num
      rw [this, Complex.ofReal_one, one_mul]
    rw [e2, ← e1, ← hs]; ring
  have lim : Tendsto (fun z : ℝ => ∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ) * ((Complex.I * z - (v : ℂ) ^ 2) * ((v : ℂ) ^ 2 - 2 * Complex.I * z) ^ ((-(1 / 2) : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ, ((-(|v| * Real.exp (-1 * v ^ 2)) : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => 2 * (1 + v ^ 2) ^ 2 * Real.exp (-1 * v ^ 2)) ?_ ?_ (((int_poly one_pos).const_mul 2).congr (Eventually.of_forall fun v => (mul_assoc _ _ _).symm)) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : 0 < z := hz
      refine Continuous.aestronglyMeasurable ?_
      refine (by fun_prop : Continuous fun v : ℝ => ((Real.exp (-v ^ 2) : ℝ) : ℂ)).mul ((by fun_prop : Continuous fun v : ℝ => Complex.I * z - (v : ℂ) ^ 2).mul ?_)
      refine (by fun_prop : Continuous fun v : ℝ => (v : ℂ) ^ 2 - 2 * Complex.I * z).cpow continuous_const fun v => ?_
      rw [Complex.mem_slitPlane_iff]; right
      rw [← Complex.ofReal_pow, Complex.sub_im, Complex.ofReal_im]; simp [hz.ne']
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      -- `|iz − v²| |v² − 2iz|^{−1/2} ≤ |v² − 2iz|^{1/2} ≤ 1 + v²`
      have nb : ‖(v : ℂ) ^ 2 - 2 * Complex.I * z‖ = √(v ^ 4 + 4 * z ^ 2) := by
        have e : (v : ℂ) ^ 2 - 2 * Complex.I * z = ((v ^ 2 : ℝ) : ℂ) + ((-2 * z : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [e, Complex.norm_add_mul_I]; congr 1; ring
      have na : ‖Complex.I * z - (v : ℂ) ^ 2‖ = √(v ^ 4 + z ^ 2) := by
        have e : Complex.I * z - (v : ℂ) ^ 2 = ((-v ^ 2 : ℝ) : ℂ) + (z : ℂ) * Complex.I := by push_cast; ring
        rw [e, Complex.norm_add_mul_I]; congr 1; ring
      have hz0 := hz.1
      set R := √(v ^ 4 + 4 * z ^ 2) with hR
      have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (v ^ 2), pow_pos hz0 2])
      have hRa : √(v ^ 4 + z ^ 2) ≤ R := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
      have hRb : R ≤ v ^ 2 + 2 := by
        rw [hR]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz.2.le
        nlinarith [sq_nonneg v]
      rw [norm_mul, Complex.norm_cpow_real, nb, na]
      calc √(v ^ 4 + z ^ 2) * R ^ (-(1 / 2) : ℝ) ≤ R * R ^ (-(1 / 2) : ℝ) := by gcongr
        _ = √R := by
          rw [Real.sqrt_eq_rpow]
          nth_rewrite 1 [← Real.rpow_one R]
          rw [← Real.rpow_add hR0]; norm_num
        _ ≤ (R + 1) / 2 := by nlinarith [Real.sq_sqrt hR0.le, sq_nonneg (√R - 1)]
        _ ≤ 2 * (1 + v ^ 2) ^ 2 := by nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]
    · have hv0 : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hv0] with v hv
      have hv2 : (0 : ℝ) < v ^ 2 := by positivity
      have hsl : (v : ℂ) ^ 2 - 2 * Complex.I * ((0 : ℝ) : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        rw [← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re]; simpa using hv2
      have t1 : Tendsto (fun z : ℝ => (v : ℂ) ^ 2 - 2 * Complex.I * z) (𝓝[>] 0) (𝓝 ((v : ℂ) ^ 2 - 2 * Complex.I * ((0 : ℝ) : ℂ))) :=
        ((by fun_prop : Continuous fun z : ℝ => (v : ℂ) ^ 2 - 2 * Complex.I * z).tendsto 0).mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun z : ℝ => Complex.I * z - (v : ℂ) ^ 2) (𝓝[>] 0) (𝓝 (Complex.I * ((0 : ℝ) : ℂ) - (v : ℂ) ^ 2)) :=
        ((by fun_prop : Continuous fun z : ℝ => Complex.I * z - (v : ℂ) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
      have t := (t2.mul (t1.cpow (tendsto_const_nhds (x := ((-(1 / 2) : ℝ) : ℂ))) hsl)).const_mul ((Real.exp (-v ^ 2) : ℝ) : ℂ)
      convert t using 2
      have e : ((v : ℂ) ^ 2 - 2 * Complex.I * ((0 : ℝ) : ℂ)) = ((v ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have e2 : (v ^ 2) ^ (-(1 / 2) : ℝ) = |v|⁻¹ := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_neg_one]; norm_num
      rw [e, ← Complex.ofReal_cpow hv2.le, e2]
      have e3 : |v| = v ^ 2 * |v|⁻¹ := by rw [← sq_abs]; field_simp
      rw [neg_one_mul]
      nth_rewrite 1 [e3]
      push_cast; ring
  have val : ∫ v : ℝ, |v| * Real.exp (-1 * v ^ 2) = 1 := by
    have h1 := integral_comp_abs (f := fun v => v * Real.exp (-1 * v ^ 2))
    simp only [sq_abs] at h1
    have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1) (by norm_num) (by norm_num) one_pos
    norm_num at h2
    rw [h1]
    simp only [neg_mul, one_mul]
    rw [h2]; norm_num
  rw [integral_complex_ofReal, integral_neg, val] at lim
  rw [show ((-1 : ℝ) : ℂ) = -1 by push_cast; ring] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (key z hz).symm

/-- **The constant is `−1`.** -/
theorem wr_eq {z : ℝ} (hz : 0 < z) : wr z = -1 := by
  have e : Tendsto (fun y : ℝ => Complex.exp (Complex.I * y)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun y : ℝ => Complex.exp (Complex.I * y)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have j0 : Tendsto (fun y : ℝ => (J0 y : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto _).comp ((hasDerivAt_J0 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    rwa [J0_zero, Complex.ofReal_one] at this
  have t1 := (j0.mul e).mul hk_zero
  have t2 : Tendsto (fun y : ℝ => (y : ℂ) * (J1 y * hk 0 y)) (𝓝[>] 0) (𝓝 0) := by
    have hl : Tendsto (fun y : ℝ => y * √y * √Real.pi) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun y : ℝ => y * √y * √Real.pi).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : 0 < y := hy
    have h0 : ‖hk 0 y‖ ≤ √(Real.pi / y) := by
      rw [← integral_gaussian]
      refine norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq hy) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_exp_ex, pow_zero, one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_cw_le x)
    have h1 := J1_le y
    rw [abs_of_pos hy] at h1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy.le, Real.norm_eq_abs]
    calc y * (|J1 y| * ‖hk 0 y‖) ≤ y * (y * √(Real.pi / y)) := by gcongr
      _ = y * √y * √Real.pi := by
        have h3 : y / √y = √y := Real.div_sqrt
        rw [Real.sqrt_div Real.pi_pos.le]
        linear_combination y * √Real.pi * h3
  have t : Tendsto wr (𝓝[>] 0) (𝓝 (-1)) := by
    have h := t1.add t2
    rw [one_mul, one_mul, add_zero] at h
    refine h.congr fun y => ?_
    have : Complex.exp (Complex.I * y) * Complex.exp (-(Complex.I * y)) = 1 := by rw [← Complex.exp_add]; simp
    rw [wr]; linear_combination (y : ℂ) * J0 y * hk 1 y * this
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact wr_const hz hy

theorem J_pos {z : ℝ} (hz : 0 < z) : 0 < J0 z ^ 2 + J1 z ^ 2 := by
  by_contra h
  have h0 : J0 z = 0 := by nlinarith [sq_nonneg (J0 z), sq_nonneg (J1 z)]
  have h1 : J1 z = 0 := by nlinarith [sq_nonneg (J0 z), sq_nonneg (J1 z)]
  have := wr_eq hz
  rw [wr, h0, h1] at this
  norm_num at this

/-- **`z (J₀² + J₁²) → 2/π`.** -/
theorem bessel_energy : Tendsto (fun z => z * (J0 z ^ 2 + J1 z ^ 2)) atTop (𝓝 (2 / Real.pi)) := by
  have hpi := Real.pi_pos
  set γ : ℂ := cw 0 * √Real.pi with hγ
  have nγ : ‖γ‖ ^ 2 = Real.pi / 2 := by
    rw [hγ, norm_mul, mul_pow, norm_cw_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpi.le]; ring
  have t0 := hk_atTop (j := 0) (by norm_num)
  have t1 := hk_atTop (j := 1) (by norm_num)
  rw [pow_zero, one_mul, ← hγ] at t0
  rw [pow_one, mul_assoc, ← hγ] at t1
  set a : ℝ → ℂ := fun z => ((√z : ℝ) : ℂ) * Complex.exp (-(Complex.I * z)) * hk 1 z
  set b : ℝ → ℂ := fun z => ((√z : ℝ) : ℂ) * Complex.exp (-(Complex.I * z)) * hk 0 z
  -- `1/ρ → |γ|`
  have key : ∀ z : ℝ, 0 < z → |(√(z * (J0 z ^ 2 + J1 z ^ 2)))⁻¹ - ‖γ‖| ≤ ‖a z - Complex.I * γ‖ + ‖b z - γ‖ := fun z hz => by
    have hp := J_pos hz
    set m := √(J0 z ^ 2 + J1 z ^ 2) with hm
    have hm0 : 0 < m := Real.sqrt_pos.2 hp
    have hm2 : m ^ 2 = J0 z ^ 2 + J1 z ^ 2 := Real.sq_sqrt hp.le
    have hs := Real.sqrt_pos.2 hz
    have hr : √(z * (J0 z ^ 2 + J1 z ^ 2)) = √z * m := Real.sqrt_mul hz.le _
    set u := J0 z / m with hu
    set w := J1 z / m with hw
    have uw : u ^ 2 + w ^ 2 = 1 := by rw [hu, hw, div_pow, div_pow, ← add_div, ← hm2, div_self (by positivity)]
    have u1 : |u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg w])
    have w1 : |w| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg u])
    have e1 : ((√z * m : ℝ) : ℂ) * (u * a z + w * b z) = -Complex.exp (-(Complex.I * z)) := by
      have h := wr_eq hz
      have hs2 : ((√z : ℝ) : ℂ) ^ 2 = z := by rw [← Complex.ofReal_pow, Real.sq_sqrt hz.le]
      have hu' : (m : ℂ) * u = J0 z := by rw [← Complex.ofReal_mul, hu]; congr 1; field_simp
      have hw' : (m : ℂ) * w = J1 z := by rw [← Complex.ofReal_mul, hw]; congr 1; field_simp
      rw [wr] at h
      simp only [a, b]
      push_cast
      linear_combination Complex.exp (-(Complex.I * z)) * h + ((√z : ℝ) : ℂ) ^ 2 * Complex.exp (-(Complex.I * z)) * (hk 1 z * hu' + hk 0 z * hw') +
        Complex.exp (-(Complex.I * z)) * (J0 z * hk 1 z + J1 z * hk 0 z) * hs2
    have e2 : (√z * m) * ‖u * a z + w * b z‖ = 1 := by
      have h := congrArg norm e1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_neg, Complex.norm_exp] at h
      rw [h]; simp
    have e3 : ‖(u : ℂ) * (Complex.I * γ) + w * γ‖ = ‖γ‖ := by
      have : (u : ℂ) * (Complex.I * γ) + w * γ = ((w : ℂ) + u * Complex.I) * γ := by ring
      rw [this, norm_mul, Complex.norm_add_mul_I, show w ^ 2 + u ^ 2 = 1 by linarith, Real.sqrt_one, one_mul]
    rw [hr, inv_eq_of_mul_eq_one_right e2, ← e3]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : (u : ℂ) * a z + w * b z - (u * (Complex.I * γ) + w * γ) = u * (a z - Complex.I * γ) + w * (b z - γ) := by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real]; exact mul_le_of_le_one_left (norm_nonneg _) u1
    · rw [norm_mul, Complex.norm_real]; exact mul_le_of_le_one_left (norm_nonneg _) w1
  have hlim : Tendsto (fun z => (√(z * (J0 z ^ 2 + J1 z ^ 2)))⁻¹) atTop (𝓝 ‖γ‖) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := ((t1.sub_const (Complex.I * γ)).norm).add ((t0.sub_const γ).norm)
    simp only [sub_self, norm_zero, add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with z hz
    exact key z hz
  have hne : ‖γ‖ ^ 2 ≠ 0 := by rw [nγ]; positivity
  have h := (hlim.pow 2).inv₀ hne
  rw [nγ, inv_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [inv_pow, inv_inv, Real.sq_sqrt (mul_nonneg hz.le (J_pos hz).le)]

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.J_rec
#print axioms RH.GravityLaw.RootIILimit.Heat.wr_eq
#print axioms RH.GravityLaw.RootIILimit.Heat.bessel_energy
