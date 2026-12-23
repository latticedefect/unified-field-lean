import Vendor.Whole.Dec22.HartnollAdelic.GaussMeasure
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lévy's mean dilation of the BKL eras is `ζ(2)/log 2`

The eras of `bkl` move the fractional part of the Kasner parameter by the Gauss map (`bkl_era_gauss`), whose invariant law is
the Gauss measure (`gaussMap_measurePreserving`). One era stretches the fractional part by `|G′|`.

* `hasDerivAt_gaussMap`: away from the points `1/n`, `G(x) = fract(1/x)` has derivative `−1/x²`.
* `log_abs_deriv_gaussMap`: so `log |G′(x)| = −2 log x`.
* `integral_pow_mul_log`: `∫₀¹ xⁿ log x dx = −1/(n + 1)²`.
* `hasSum_alt_inv_sq`: `∑ (−1)ⁿ/(n + 1)² = π²/12`, from `ζ(2) = π²/6` (`hasSum_zeta_two`) split into even and odd terms.
* `integral_log_div_one_add`: `∫₀¹ log x/(1 + x) dx = −π²/12`, term by term on the geometric series (`integral_tsum`).
* `levy_mean`: **the mean of `−2 log x` under the Gauss measure is `π²/(6 log 2)`**, Lévy's constant times two.
* `levy_mean_zeta`: it is `ζ(2)/log 2`.

Why it is here: with `bkl_era_gauss` and `gaussMap_measurePreserving` it gives the mean stretch per era of the bounce map of
Hartnoll–Zhiboedov's interior, and joins it to `ζ(2)`, the value `(L_s 1)(0)` of `mayer_const_zero` at `s = 1`. No route uses
it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set Filter Topology

/-! ## 1. The stretch of one era -/

/-- **The Gauss map's derivative**: for `x > 0` with `1/x` not an integer, `G = fract(1/·)` has derivative `−1/x²` at `x`. -/
theorem hasDerivAt_gaussMap {x : ℝ} (hx : 0 < x) (hfr : Int.fract x⁻¹ ≠ 0) :
    HasDerivAt gaussMap (-(x ^ 2)⁻¹) x := by
  set n : ℤ := ⌊x⁻¹⌋ with hn
  have h1 : (n : ℝ) < x⁻¹ := by
    rcases (Int.floor_le x⁻¹).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hfr
      rw [← Int.self_sub_floor, h, sub_self]
  have h2 : x⁻¹ < n + 1 := Int.lt_floor_add_one x⁻¹
  have hev : gaussMap =ᶠ[𝓝 x] fun y => y⁻¹ - n := by
    have := (continuousAt_inv₀ hx.ne').eventually (Ioo_mem_nhds h1 h2)
    filter_upwards [this] with y hy
    have hf : ⌊y⁻¹⌋ = n := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
    rw [gaussMap, ← Int.self_sub_floor, hf]
  exact ((hasDerivAt_inv hx.ne').sub_const (n : ℝ)).congr_of_eventuallyEq hev

/-- **The log-stretch of one era**: `log |−1/x²| = −2 log x` for `x > 0`. -/
theorem log_abs_deriv_gaussMap {x : ℝ} (hx : 0 < x) : Real.log |(-(x ^ 2)⁻¹)| = -2 * Real.log x := by
  rw [abs_neg, abs_inv, abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  push_cast
  ring

/-! ## 2. The integral -/

/-- **`∫₀¹ xⁿ log x dx = −1/(n + 1)²`.** -/
theorem integral_pow_mul_log (n : ℕ) : ∫ x in (0 : ℝ)..1, x ^ n * Real.log x = -1 / ((n : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set F : ℝ → ℝ := fun x => x ^ n * (x * Real.log x) / ((n : ℝ) + 1) - x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 with hF_def
  have hF : ContinuousOn F (Icc 0 1) :=
    (((continuous_pow n).mul Real.continuous_mul_log).div_const _ |>.sub
      ((continuous_pow (n + 1)).div_const _)).continuousOn
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt F (x ^ n * Real.log x) (Ioi x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h := ((((hasDerivAt_pow (n + 1) x).mul (Real.hasDerivAt_log hx0)).div_const ((n : ℝ) + 1)).sub
      ((hasDerivAt_pow (n + 1) x).div_const (((n : ℝ) + 1) ^ 2)))
    have h2 := h.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun y => by
      simp only [hF_def, Pi.sub_apply, Pi.mul_apply]
      ring)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => x ^ n * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow n).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hF hd hint]
  simp only [hF_def, one_pow, Real.log_one, mul_zero, zero_div, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, zero_pow, zero_mul, sub_zero]
  ring

/-- **`∑ (−1)ⁿ/(n + 1)² = π²/12`.** -/
theorem hasSum_alt_inv_sq : HasSum (fun n : ℕ => (-1) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2 with hf_def
  have hz : HasSum f (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa [hf_def] using this
  have hodd : HasSum (fun k : ℕ => f (2 * k + 1)) (Real.pi ^ 2 / 24) := by
    have hfe : (fun k : ℕ => f (2 * k + 1)) = fun k => 1 / 4 * f k := by
      funext k
      simp only [hf_def]
      push_cast
      field_simp
      ring
    have := hz.mul_left (1 / 4)
    rw [show (1 : ℝ) / 4 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] at this
    rw [hfe]
    exact this
  have hsev : Summable fun k : ℕ => f (2 * k) :=
    hz.summable.comp_injective (fun a b h => by simpa using h)
  have hev : HasSum (fun k : ℕ => f (2 * k)) (Real.pi ^ 2 / 8) := by
    have e := hz.unique (hsev.hasSum.even_add_odd hodd)
    have e' : ∑' k : ℕ, f (2 * k) = Real.pi ^ 2 / 8 := by linarith
    rw [← e']
    exact hsev.hasSum
  set g : ℕ → ℝ := fun n => (-1) ^ n / ((n : ℝ) + 1) ^ 2 with hg_def
  have hge : (fun k : ℕ => g (2 * k)) = fun k => f (2 * k) := by
    funext k
    simp only [hg_def, hf_def, pow_mul, neg_one_sq, one_pow, one_div]
  have hgo : (fun k : ℕ => g (2 * k + 1)) = fun k => -f (2 * k + 1) := by
    funext k
    simp only [hg_def, hf_def, pow_succ, pow_mul]
    ring
  have h1 : HasSum (fun k : ℕ => g (2 * k)) (Real.pi ^ 2 / 8) := by rw [hge]; exact hev
  have h2 : HasSum (fun k : ℕ => g (2 * k + 1)) (-(Real.pi ^ 2 / 24)) := by rw [hgo]; exact hodd.neg
  have := h1.even_add_odd h2
  rw [show Real.pi ^ 2 / 8 + -(Real.pi ^ 2 / 24) = Real.pi ^ 2 / 12 by ring] at this
  exact this

/-- **`∫₀¹ log x/(1 + x) dx = −π²/12`.** -/
theorem integral_log_div_one_add : ∫ x in (0 : ℝ)..1, Real.log x / (1 + x) = -(Real.pi ^ 2 / 12) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  set f : ℕ → ℝ → ℝ := fun n x => (-1) ^ n * (x ^ n * Real.log x) with hf_def
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, ∑' n, f n x = Real.log x / (1 + x) := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · have hg := (hasSum_geometric_of_abs_lt_one (r := -x)
        (by rw [abs_neg, abs_of_pos hx.1]; exact h)).mul_right (Real.log x)
      have e : (1 - -x)⁻¹ * Real.log x = Real.log x / (1 + x) := by
        rw [sub_neg_eq_add, div_eq_inv_mul]
      rw [e] at hg
      refine (hg.congr_fun fun n => ?_).tsum_eq
      simp only [hf_def, neg_pow x n]
      ring
    · subst h
      simp [hf_def]
  have hint : ∀ n : ℕ, IntegrableOn (fun x => x ^ n * Real.log x) (Ioc 0 1) := fun n =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow n).continuousOn)
  have hval : ∀ n : ℕ, ∫ x in Ioc (0 : ℝ) 1, x ^ n * Real.log x = -1 / ((n : ℝ) + 1) ^ 2 := fun n => by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow_mul_log]
  have hnorm : ∀ n : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1, ‖f n x‖ₑ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_enorm ((hint n).const_mul ((-1) ^ n))]
    congr 1
    have e : ∀ x ∈ Ioc (0 : ℝ) 1, ‖f n x‖ = -(x ^ n * Real.log x) := by
      intro x hx
      have hl : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
      have hp : 0 ≤ x ^ n := pow_nonneg hx.1.le n
      simp only [hf_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
      rw [abs_of_pos hx.1, abs_of_nonpos hl]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc e, integral_neg, hval n]
    ring
  have hfin : ∑' n, ∫⁻ x in Ioc (0 : ℝ) 1, ‖f n x‖ₑ ≠ ⊤ := by
    simp_rw [hnorm]
    have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact_mod_cast this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hmeas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Ioc 0 1)) := fun n =>
    (((continuous_pow n).measurable.mul Real.measurable_log).const_mul _).aestronglyMeasurable
  rw [← setIntegral_congr_fun measurableSet_Ioc hpt, integral_tsum hmeas hfin]
  have hterm : ∀ n : ℕ, ∫ x in Ioc (0 : ℝ) 1, f n x = -((-1) ^ n / ((n : ℝ) + 1) ^ 2) := fun n => by
    simp only [hf_def]
    rw [integral_const_mul, hval n]
    ring
  simp_rw [hterm]
  rw [tsum_neg, hasSum_alt_inv_sq.tsum_eq]

/-! ## 3. Lévy's mean -/

/-- **Lévy's mean dilation**: the mean of `−2 log x`, the log-stretch of one era, under the Gauss measure is `π²/(6 log 2)`. -/
theorem levy_mean : ∫ x, -2 * Real.log x ∂gaussMeasure = Real.pi ^ 2 / (6 * Real.log 2) := by
  have hl : 0 < Real.log 2 := gauss_log_two_pos
  have hmeas : Measurable fun x => ENNReal.ofReal (gaussDensity x) := by
    unfold gaussDensity
    fun_prop
  rw [gaussMeasure, integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hc : ∀ x ∈ Ioc (0 : ℝ) 1,
      (ENNReal.ofReal (gaussDensity x)).toReal • (-2 * Real.log x) = -2 / Real.log 2 * (Real.log x / (1 + x)) := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    rw [ENNReal.toReal_ofReal (show 0 ≤ gaussDensity x from (one_div_pos.2 (mul_pos h1 hl)).le), smul_eq_mul,
      gaussDensity]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log_div_one_add]
  field_simp
  ring

/-- **It is `ζ(2)/log 2`.** -/
theorem levy_mean_zeta : ((∫ x, -2 * Real.log x ∂gaussMeasure : ℝ) : ℂ) = riemannZeta 2 / (Real.log 2 : ℂ) := by
  rw [levy_mean, riemannZeta_two]
  push_cast
  ring

end RH.BilliardBound
