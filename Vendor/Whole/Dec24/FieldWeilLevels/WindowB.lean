import Vendor.Whole.Dec24.FieldWeilLevels.WindowA

/-!
# Vertical-line integrals of window transforms (the `ζ`-free part of the thesis explicit formula, second half)

The `ξ`-free declarations of the zero-side swap, the right-line comb, the pole terms, the line shift and the assembly
bricks of the thesis explicit formula (`Vendor/Whole/Nov05/EFBridge.lean`): majorant integrals for `1/(s − ρ)` against
window decay, the half-line Mellin root of `1/(s − ρ)`, the rectangle shift between vertical lines, digamma growth on
strips. On the proof path they serve the explicit formula on windows of `FieldWeilLevels.Formula`.
-/

set_option autoImplicit false

section
namespace RH.FieldWeilLevels.Xi
open RH.Thesis
open MeasureTheory Complex Filter
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
lemma mellinWindow_vertical_continuous (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) :
    Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  unfold mellinWindow
  set bound : ℝ → ℝ := fun w => ‖g w‖ * Real.exp ((σ - 1/2) * w) with hbound
  apply MeasureTheory.continuous_of_dominated (bound := bound)
  · intro τ
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (by fun_prop))
  · intro τ
    filter_upwards with w
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hzre : (((σ : ℂ) + (τ : ℂ) * Complex.I - 1/2) * (w : ℂ)).re = (σ - 1/2) * w := by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im]
    rw [hzre]
  · exact (hg_cont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  · filter_upwards with w
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- Pointwise majorization skeleton for the window–pole integrand: a quotient of
norms `M·S/(D·R)` is dominated by the elementary envelope once each factor is
bounded (`M ≤ C/t₂`, `S ≤ σ+|τ|`) and the denominator is bounded below through the
`√2`-diagonal estimate `Dp/√2 ≤ D`. -/
lemma windowPole_pointwise {M S D R C sig aτ Dp t2 : ℝ}
    (hM : M ≤ C / t2) (hSnn : 0 ≤ S) (hS : S ≤ sig + aτ)
    (hD : Dp / Real.sqrt 2 ≤ D) (hDp : 0 < Dp) (hR : 0 < R) (ht2 : 0 < t2)
    (hCnn : 0 ≤ C) (hsig : 0 ≤ sig + aτ) :
    M * S / (D * R) ≤ Real.sqrt 2 * C * (sig + aτ) / (t2 * Dp * R) := by
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hnum : 0 ≤ C / t2 * (sig + aτ) := by positivity
  calc M * S / (D * R)
      ≤ (C / t2) * (sig + aτ) / (D * R) := by gcongr
    _ ≤ (C / t2) * (sig + aτ) / ((Dp / Real.sqrt 2) * R) :=
        div_le_div_of_nonneg_left hnum (by positivity) (by nlinarith [hR.le, hD])
    _ = Real.sqrt 2 * C * (sig + aτ) / (t2 * Dp * R) := by field_simp

/-- The explicit elementary envelope dominating the window–pole integrand on the
line `Re = σ`: `√2·C·(σ+|τ|)` over `(1+τ²)·((σ−ρ.re)+|τ−ρ.im|)·‖ρ‖`. It absorbs the
window decay constant `C` (`‖M_g‖ ≤ C/(1+τ²)`), the growth `‖s‖ ≤ σ+|τ|`, and the
`√2`-diagonal lower bound on `‖s−ρ‖`. -/
noncomputable def windowPoleMajorant (C σ : ℝ) (ρ : ℂ) (τ : ℝ) : ℝ :=
  Real.sqrt 2 * C * (σ + |τ|) /
    ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)

/-- `|re z| + |im z| ≤ √2 · ‖z‖` (reverse Cauchy–Schwarz diagonal bound). A standalone
copy of the inline fact already used in `window_pole_integral_bound`'s `hkey`, needed
again for the separation-vs-norm comparisons below. -/
lemma abs_re_add_abs_im_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hL : (0 : ℝ) ≤ |z.re| + |z.im| := by positivity
  have hRnn : (0 : ℝ) ≤ Real.sqrt 2 * ‖z‖ := by positivity
  have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, add_sq_le (a := |z.re|) (b := |z.im|)]
  calc |z.re| + |z.im| = Real.sqrt ((|z.re| + |z.im|) ^ 2) := (Real.sqrt_sq hL).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hRnn

/-- **Separation lower bound.** `‖ρ‖ ≤ 2·((σ−ρ.re) + |ρ.im|)`, given `ρ.re < 1 < σ` and
`‖ρ‖ ≥ 2`. Case split on the sign of `ρ.re`: if `ρ.re ≤ 0` then `σ - ρ.re ≥ |ρ.re|`, so
the separation already dominates `‖ρ‖` outright (no factor of 2 needed); if `0 < ρ.re < 1`
then `‖ρ‖ ≥ 2` forces `ρ.im² > 3`, which together with `σ - ρ.re > σ - 1 > 0` swamps the
`ρ.re < 1` deficit. -/
lemma windowPole_norm_le_two_mul_sep {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρre : ρ.re < 1) (hρnorm : 2 ≤ ‖ρ‖) :
    ‖ρ‖ ≤ 2 * ((σ - ρ.re) + |ρ.im|) := by
  rcases le_total ρ.re 0 with h | h
  · have ha : |ρ.re| ≤ σ - ρ.re := by rw [abs_of_nonpos h]; linarith
    have hle : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    have hnn : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
    linarith
  · have hRsq : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re ρ]; ring
    have hR2 : (4 : ℝ) ≤ ‖ρ‖ ^ 2 := by nlinarith [hρnorm]
    have hgamma_sq : (3 : ℝ) < ρ.im ^ 2 := by nlinarith [hRsq, hR2, h, hρre]
    have habs : |ρ.im| ^ 2 = ρ.im ^ 2 := sq_abs ρ.im
    have hnorm_nonneg : (0 : ℝ) ≤ ‖ρ‖ := norm_nonneg _
    have hRHS_nonneg : (0 : ℝ) ≤ 2 * ((σ - ρ.re) + |ρ.im|) := by
      have := abs_nonneg ρ.im; linarith
    have hsq_goal : ‖ρ‖ ^ 2 ≤ (2 * ((σ - ρ.re) + |ρ.im|)) ^ 2 := by
      nlinarith [hRsq, hgamma_sq, habs, h, hρre, hσ, abs_nonneg ρ.im,
        mul_nonneg (show (0:ℝ) ≤ σ - ρ.re by linarith) (abs_nonneg ρ.im)]
    calc ‖ρ‖ = Real.sqrt (‖ρ‖ ^ 2) := (Real.sqrt_sq hnorm_nonneg).symm
      _ ≤ Real.sqrt ((2 * ((σ - ρ.re) + |ρ.im|)) ^ 2) := Real.sqrt_le_sqrt hsq_goal
      _ = 2 * ((σ - ρ.re) + |ρ.im|) := Real.sqrt_sq hRHS_nonneg

/-- **Separation upper bound.** `(σ−ρ.re) + |ρ.im| ≤ (σ/2 + √2)·‖ρ‖`, given `‖ρ‖ ≥ 2`
(no hypothesis on `ρ.re`'s sign needed): `σ - ρ.re ≤ σ + |ρ.re|` always, and
`|ρ.re| + |ρ.im| ≤ √2·‖ρ‖`. -/
lemma windowPole_sep_le_const_mul_norm {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρnorm : 2 ≤ ‖ρ‖) :
    (σ - ρ.re) + |ρ.im| ≤ (σ / 2 + Real.sqrt 2) * ‖ρ‖ := by
  have h1 : (σ - ρ.re) + |ρ.im| ≤ σ + (|ρ.re| + |ρ.im|) := by
    have : -ρ.re ≤ |ρ.re| := neg_le_abs _
    linarith
  have h2 : |ρ.re| + |ρ.im| ≤ Real.sqrt 2 * ‖ρ‖ :=
    abs_re_add_abs_im_le_sqrt_two_mul_norm ρ
  have h3 : σ ≤ (σ / 2) * ‖ρ‖ := by
    have hh := mul_le_mul_of_nonneg_left hρnorm (by linarith : (0 : ℝ) ≤ σ / 2)
    nlinarith [hh]
  nlinarith [h1, h2, h3]

/-- **Collapse inequality**: `(σ+|τ|)/(1+τ²) ≤ 2σ/(1+|τ|)` for `σ ≥ 1`. Cross-multiplied
this is the quadratic `(2σ-1)t² - (σ+1)t + σ ≥ 0` in `t = |τ|`; completing the square,
`4(2σ-1)·[(2σ-1)t²-(σ+1)t+σ] = (2(2σ-1)t-(σ+1))² + (7σ+1)(σ-1) ≥ 0`. -/
lemma windowPole_collapse_ineq {σ : ℝ} (hσ : 1 ≤ σ) (τ : ℝ) :
    (σ + |τ|) / (1 + τ ^ 2) ≤ 2 * σ / (1 + |τ|) := by
  have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have h1t : (0 : ℝ) < 1 + |τ| := by positivity
  rw [div_le_div_iff₀ ht2 h1t]
  set t : ℝ := |τ| with htdef
  have habs : t ^ 2 = τ ^ 2 := by rw [htdef]; exact sq_abs τ
  have htnn : (0 : ℝ) ≤ t := abs_nonneg τ
  have hpos : (0 : ℝ) < 4 * (2 * σ - 1) := by linarith
  have hkey : 4 * (2 * σ - 1) * ((2 * σ - 1) * t ^ 2 - (σ + 1) * t + σ)
      = (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 + (7 * σ + 1) * (σ - 1) := by ring
  have hnn : (0 : ℝ) ≤ (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 + (7 * σ + 1) * (σ - 1) := by
    have h1 : (0 : ℝ) ≤ (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) ≤ (7 * σ + 1) * (σ - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hX : (0 : ℝ) ≤ (2 * σ - 1) * t ^ 2 - (σ + 1) * t + σ := by nlinarith [hkey, hnn, hpos]
  nlinarith [hX, habs]

/-- Elementary partial-fraction identity: `1/(xy) = (1/(x+y))·(x⁻¹+y⁻¹)` for `x,y>0`.
The workhorse behind every exact antiderivative computation below (both the middle-piece
partial fraction and the tail majorant). -/
lemma inv_mul_eq_const_mul_add_inv (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1 : ℝ) / (x * y) = (1 / (x + y)) * (x⁻¹ + y⁻¹) := by
  have hxn : x ≠ 0 := hx.ne'
  have hyn : y ≠ 0 := hy.ne'
  have hDn : x + y ≠ 0 := by positivity
  field_simp
  ring

/-- **The middle-piece exact value.** On `τ ∈ [min 0 γ, max 0 γ]` (the interval between `0`
and `γ`), `|τ| + |τ-γ| = |γ|` is constant, so `(1+|τ|)+(a+|τ-γ|) = 1+a+|γ|` is constant and
`inv_mul_eq_const_mul_add_inv` collapses the integrand to a sum of two elementary logs.
Both signs of `γ` give the same closed form via `log(1+|γ|)` and `log(1+|γ|/a)`. -/
lemma windowPole_middle_integral_eq (a γ : ℝ) (ha : 0 < a) :
    IntegrableOn (fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) (Set.Ioc (min 0 γ) (max 0 γ)) ∧
    ∫ τ in (min 0 γ)..(max 0 γ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
  have hval : ∫ τ in (min 0 γ)..(max 0 γ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
    rcases le_total 0 γ with hγ | hγ
    · rw [min_eq_left hγ, max_eq_right hγ, abs_of_nonneg hγ]
      have heq : ∀ τ ∈ Set.uIcc (0 : ℝ) γ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
          = (1 / (1 + a + γ)) * ((1 + τ)⁻¹ + (a + γ - τ)⁻¹) := by
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        rw [abs_of_nonneg hτ.1, abs_of_nonpos (by linarith [hτ.2] : τ - γ ≤ 0), neg_sub,
          show a + (γ - τ) = a + γ - τ by ring]
        have hx : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
        have hy : (0 : ℝ) < a + γ - τ := by linarith [hτ.2]
        rw [inv_mul_eq_const_mul_add_inv _ _ hx hy, show (1 + τ) + (a + γ - τ) = 1 + a + γ by ring]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun τ : ℝ => (1 + τ)⁻¹) (Set.uIcc (0 : ℝ) γ) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.1])
      have hcont2 : ContinuousOn (fun τ : ℝ => (a + γ - τ)⁻¹) (Set.uIcc (0 : ℝ) γ) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.2])
      have hi1 : ∫ τ in (0 : ℝ)..γ, (1 + τ)⁻¹ = Real.log (1 + γ) := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) γ,
            HasDerivAt (fun x => Real.log (1 + x)) ((1 + τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 τ := (hasDerivAt_id τ).const_add 1
          have h2 : HasDerivAt Real.log (1 + τ)⁻¹ (1 + τ) := Real.hasDerivAt_log hpos.ne'
          exact (h2.comp τ h1).congr_deriv (by simp)
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable
        simpa using this
      have hi2 : ∫ τ in (0 : ℝ)..γ, (a + γ - τ)⁻¹ = Real.log (1 + γ / a) := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) γ,
            HasDerivAt (fun x => -Real.log (a + γ - x)) ((a + γ - τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < a + γ - τ := by linarith [hτ.2]
          have h1 : HasDerivAt (fun x : ℝ => a + γ - x) (-1) τ :=
            (hasDerivAt_id τ).const_sub (a + γ)
          have h2 : HasDerivAt Real.log (a + γ - τ)⁻¹ (a + γ - τ) := Real.hasDerivAt_log hpos.ne'
          have h3 := (h2.comp τ h1).neg
          exact h3.congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
        rw [show a + γ - γ = a by ring, show a + γ - 0 = a + γ by ring] at heval
        rw [heval, show (-Real.log a - -Real.log (a + γ)) = Real.log (a + γ) - Real.log a by ring,
          ← Real.log_div (by positivity) ha.ne', show (a + γ) / a = 1 + γ / a by field_simp]
      rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable, hi1, hi2]
    · rw [min_eq_right hγ, max_eq_left hγ, abs_of_nonpos hγ,
        show (1 : ℝ) + -γ = 1 - γ by ring, show (-γ) / a = -(γ / a) by ring,
        show (1 : ℝ) + -(γ / a) = 1 - γ / a by ring, show (1 : ℝ) + a + -γ = 1 + a - γ by ring]
      have heq : ∀ τ ∈ Set.uIcc γ (0 : ℝ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
          = (1 / (1 + a - γ)) * ((1 - τ)⁻¹ + (a + τ - γ)⁻¹) := by
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        rw [abs_of_nonpos hτ.2, abs_of_nonneg (by linarith [hτ.1] : (0 : ℝ) ≤ τ - γ),
          show a + (τ - γ) = a + τ - γ by ring, show (1 : ℝ) + -τ = 1 - τ by ring]
        have hx : (0 : ℝ) < 1 - τ := by linarith [hτ.2]
        have hy : (0 : ℝ) < a + τ - γ := by linarith [hτ.1]
        rw [inv_mul_eq_const_mul_add_inv _ _ hx hy, show (1 - τ) + (a + τ - γ) = 1 + a - γ by ring]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun τ : ℝ => (1 - τ)⁻¹) (Set.uIcc γ (0 : ℝ)) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.2])
      have hcont2 : ContinuousOn (fun τ : ℝ => (a + τ - γ)⁻¹) (Set.uIcc γ (0 : ℝ)) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.1])
      have hi1 : ∫ τ in γ..(0 : ℝ), (1 - τ)⁻¹ = Real.log (1 - γ) := by
        have hderiv : ∀ τ ∈ Set.uIcc γ (0 : ℝ),
            HasDerivAt (fun x => -Real.log (1 - x)) ((1 - τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < 1 - τ := by linarith [hτ.2]
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := (hasDerivAt_id τ).const_sub 1
          have h2 : HasDerivAt Real.log (1 - τ)⁻¹ (1 - τ) := Real.hasDerivAt_log hpos.ne'
          have h3 := (h2.comp τ h1).neg
          exact h3.congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable
        rw [show (1 : ℝ) - 0 = 1 by ring, Real.log_one] at heval
        rw [heval]; ring
      have hi2 : ∫ τ in γ..(0 : ℝ), (a + τ - γ)⁻¹ = Real.log (1 - γ / a) := by
        have hderiv : ∀ τ ∈ Set.uIcc γ (0 : ℝ),
            HasDerivAt (fun x => Real.log (a + x - γ)) ((a + τ - γ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < a + τ - γ := by linarith [hτ.1]
          have h1 : HasDerivAt (fun x : ℝ => a + x - γ) 1 τ :=
            ((hasDerivAt_id τ).const_add a).sub_const γ
          have h2 : HasDerivAt Real.log (a + τ - γ)⁻¹ (a + τ - γ) := Real.hasDerivAt_log hpos.ne'
          refine (h2.comp τ h1).congr_deriv ?_
          simp
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
        rw [show a + (0 : ℝ) - γ = a - γ by ring, show a + γ - γ = a by ring] at heval
        rw [heval, ← Real.log_div (by linarith) ha.ne', show (a - γ) / a = 1 - γ / a by field_simp]
      rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable, hi1, hi2]
  refine ⟨?_, hval⟩
  have hcont : ContinuousOn (fun τ : ℝ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)))
      (Set.Icc (min 0 γ) (max 0 γ)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ _
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    have h1t : (0 : ℝ) < 1 + |τ| := by positivity
    positivity
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- **The tail majorant integral (ordered form).** For `c,p,q` real with `0<p≤q`, the
"double-pole" tail `1/((τ-c+p)(τ-c+q))` on `Set.Ioi c` is integrable with integral
`≤ (1/q)·(log(1+q/p)+1)`: split at `c+q` into the finite piece (dominated by
`1/(q(τ-c+p))`, exact log via `inv_mul_eq_const_mul_add_inv`'s antiderivative) and the
far tail (dominated by `1/(τ-c)²`, exact value `1/q` via FTC on `Ioi`). -/
lemma windowPole_tail_integral_bound (c p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    IntegrableOn (fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q))) (Set.Ioi c) ∧
    ∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + p) * (τ - c + q))
      ≤ (1 / q) * (Real.log (1 + q / p) + 1) := by
  have hq : (0 : ℝ) < q := lt_of_lt_of_le hp hpq
  set f : ℝ → ℝ := fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q)) with hfdef
  have hden_pos : ∀ τ, c ≤ τ → 0 < (τ - c + p) * (τ - c + q) := by
    intro τ hτ
    have h1 : 0 < τ - c + p := by linarith
    have h2 : 0 < τ - c + q := by linarith
    positivity
  have hcont : ContinuousOn f (Set.Ici c) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ hτ
    exact (hden_pos τ hτ).ne'
  have hsplit : Set.Ioc c (c + q) ∪ Set.Ioi (c + q) = Set.Ioi c :=
    Set.Ioc_union_Ioi_eq_Ioi (by linarith)
  -- Piece 1: the finite near piece `[c, c+q]`, dominated by `1/(q(τ-c+p))`.
  have hI1 : IntegrableOn f (Set.Ioc c (c + q)) :=
    ((hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hbound1 : ∀ τ, c ≤ τ → f τ ≤ 1 / (q * (τ - c + p)) := by
    intro τ hτ
    have h1 : 0 < τ - c + p := by linarith
    have h2 : q ≤ τ - c + q := by linarith
    have hle : q * (τ - c + p) ≤ (τ - c + p) * (τ - c + q) := by nlinarith [h1.le]
    show (1 : ℝ) / ((τ - c + p) * (τ - c + q)) ≤ 1 / (q * (τ - c + p))
    exact one_div_le_one_div_of_le (by positivity) hle
  have hmaj1cont : ContinuousOn (fun τ : ℝ => 1 / (q * (τ - c + p))) (Set.Ici c) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ hτ
    have : 0 < τ - c + p := by simp only [Set.mem_Ici] at hτ; linarith
    positivity
  have hImaj1 : IntegrableOn (fun τ : ℝ => 1 / (q * (τ - c + p))) (Set.Ioc c (c + q)) :=
    ((hmaj1cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hival1 : ∫ τ in c..(c + q), (τ - c + p)⁻¹ = Real.log (1 + q / p) := by
    have heq : (fun τ : ℝ => (τ - c + p)⁻¹) = (fun τ : ℝ => (τ + (p - c))⁻¹) := by
      funext τ; congr 1; ring
    rw [heq, intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (p - c)]
    have harg1 : c + (p - c) = p := by ring
    have harg2 : c + q + (p - c) = p + q := by ring
    rw [harg1, harg2]
    have hmem : (0 : ℝ) ∉ Set.uIcc p (p + q) := by
      rw [Set.uIcc_of_le (by linarith : p ≤ p + q), Set.mem_Icc]
      push_neg; intro h; linarith
    rw [integral_inv hmem, show (p + q) / p = 1 + q / p by field_simp]
  have hpiece1_le : ∫ τ in Set.Ioc c (c + q), f τ ≤ (1 / q) * Real.log (1 + q / p) := by
    have hstep : ∫ τ in Set.Ioc c (c + q), f τ ≤ ∫ τ in Set.Ioc c (c + q), 1 / (q * (τ - c + p)) := by
      apply setIntegral_mono_on hI1 hImaj1 measurableSet_Ioc
      intro τ hτ
      exact hbound1 τ hτ.1.le
    refine hstep.trans_eq ?_
    have heqm : (fun τ : ℝ => 1 / (q * (τ - c + p))) = fun τ : ℝ => (1 / q) * (τ - c + p)⁻¹ := by
      funext τ; rw [one_div, mul_inv, one_div]
    rw [heqm, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith : c ≤ c + q), hival1]
  -- Piece 2: the far tail beyond `c+q`, dominated by `1/(τ-c)²`.
  have hderiv2 : ∀ τ ∈ Set.Ici (c + q), HasDerivAt (fun x => -(x - c)⁻¹) (((τ - c) ^ 2)⁻¹) τ := by
    intro τ hτ
    have hpos : 0 < τ - c := by simp only [Set.mem_Ici] at hτ; linarith
    have hne : τ - c ≠ 0 := hpos.ne'
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-((τ - c) ^ 2)⁻¹) (τ - c) := hasDerivAt_inv hne
    have h2 : HasDerivAt (fun x : ℝ => x - c) 1 τ := (hasDerivAt_id τ).sub_const c
    have h3 := h1.comp τ h2
    have h4 := h3.neg
    exact h4.congr_deriv (by ring)
  have htendsto : Filter.Tendsto (fun x : ℝ => -(x - c)⁻¹) Filter.atTop (nhds 0) := by
    have hh : Filter.Tendsto (fun x : ℝ => (x - c)⁻¹) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.comp tendsto_inv_atTop_zero
      exact tendsto_atTop_add_const_right Filter.atTop (-c) tendsto_id
    simpa using hh.neg
  have hpos2 : ∀ τ ∈ Set.Ioi (c + q), (0 : ℝ) ≤ ((τ - c) ^ 2)⁻¹ := by
    intro τ _; positivity
  have hival2 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv2 hpos2 htendsto
  have hImaj2 := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv2 hpos2 htendsto
  have heq2val : -(c + q - c)⁻¹ = -(q⁻¹) := by rw [show c + q - c = q by ring]
  rw [heq2val] at hival2
  have hval2 : ∫ τ in Set.Ioi (c + q), ((τ - c) ^ 2)⁻¹ = 1 / q := by rw [hival2]; ring
  have hbound2 : ∀ τ, c < τ → f τ ≤ ((τ - c) ^ 2)⁻¹ := by
    intro τ hτ
    have h1 : 0 < τ - c := by linarith
    have h2 : τ - c ≤ τ - c + p := by linarith
    have h3 : τ - c ≤ τ - c + q := by linarith
    have hle : (τ - c) * (τ - c) ≤ (τ - c + p) * (τ - c + q) := mul_le_mul h2 h3 h1.le (by linarith)
    show (1 : ℝ) / ((τ - c + p) * (τ - c + q)) ≤ ((τ - c) ^ 2)⁻¹
    have h := one_div_le_one_div_of_le (mul_pos h1 h1) hle
    simpa [sq, one_div] using h
  have hsub : Set.Ioi (c + q) ⊆ Set.Ici c := by
    intro τ hτ
    simp only [Set.mem_Ioi] at hτ
    simp only [Set.mem_Ici]
    linarith
  have hmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi (c + q))) :=
    (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hI2 : IntegrableOn f (Set.Ioi (c + q)) := by
    apply MeasureTheory.Integrable.mono' hImaj2 hmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hcq : c < τ := by simp only [Set.mem_Ioi] at hτ; linarith
    have hfnn : (0 : ℝ) ≤ f τ := by
      show (0 : ℝ) ≤ 1 / ((τ - c + p) * (τ - c + q))
      exact div_nonneg zero_le_one (hden_pos τ hcq.le).le
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    exact hbound2 τ hcq
  have hpiece2_le : ∫ τ in Set.Ioi (c + q), f τ ≤ 1 / q := by
    rw [← hval2]
    apply setIntegral_mono_on hI2 hImaj2 measurableSet_Ioi
    intro τ hτ
    have hcq : c < τ := by simp only [Set.mem_Ioi] at hτ; linarith
    exact hbound2 τ hcq
  refine ⟨?_, ?_⟩
  · rw [← hsplit]; exact hI1.union hI2
  · rw [← hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
    have hfin : (1 / q) * (Real.log (1 + q / p) + 1) = (1 / q) * Real.log (1 + q / p) + 1 / q := by
      ring
    rw [hfin]
    exact add_le_add hpiece1_le hpiece2_le

/-- **The tail majorant integral (symmetric form).** Removes the `p ≤ q` ordering
requirement from `windowPole_tail_integral_bound` by applying it to whichever of `p,q`
is smaller and crudely re-bounding: `1/max(p,q) ≤ 2/(p+q)` and
`log(1+min(p,q)⁻¹·max(p,q)) ≤ log(1+(p+q)/min(p,q))`. -/
lemma windowPole_tail_integral_bound' (c p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q))) (Set.Ioi c) ∧
    ∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + p) * (τ - c + q))
      ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / (min p q)) + 1) := by
  rcases le_total p q with h | h
  · obtain ⟨hI, hB⟩ := windowPole_tail_integral_bound c p q hp h
    refine ⟨hI, hB.trans ?_⟩
    rw [min_eq_left h]
    have hfrac_le : (1 : ℝ) / q ≤ 2 / (p + q) := by
      rw [div_le_div_iff₀ hq (by linarith)]; linarith
    have hlog_le : Real.log (1 + q / p) ≤ Real.log (1 + (p + q) / p) := by
      apply Real.log_le_log (by positivity)
      have : q / p ≤ (p + q) / p := by rw [div_le_div_iff₀ hp hp]; nlinarith
      linarith
    have hpos1 : (0 : ℝ) ≤ Real.log (1 + q / p) + 1 := by
      have hh : (1 : ℝ) ≤ 1 + q / p := le_add_of_nonneg_right (by positivity)
      have := Real.log_nonneg hh
      linarith
    calc (1 / q) * (Real.log (1 + q / p) + 1) ≤ (2 / (p + q)) * (Real.log (1 + q / p) + 1) :=
          mul_le_mul_of_nonneg_right hfrac_le hpos1
      _ ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / p) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  · obtain ⟨hI, hB⟩ := windowPole_tail_integral_bound c q p hq h
    have hIeq : (fun τ : ℝ => (1 : ℝ) / ((τ - c + p) * (τ - c + q)))
        = (fun τ => (1 : ℝ) / ((τ - c + q) * (τ - c + p))) := by
      funext τ; ring_nf
    rw [hIeq]
    refine ⟨hI, ?_⟩
    have hBeq : (∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + q) * (τ - c + p)))
        ≤ (1 / p) * (Real.log (1 + p / q) + 1) := hB
    refine hBeq.trans ?_
    rw [min_eq_right h]
    have hfrac_le : (1 : ℝ) / p ≤ 2 / (p + q) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hlog_le : Real.log (1 + p / q) ≤ Real.log (1 + (p + q) / q) := by
      apply Real.log_le_log (by positivity)
      have : p / q ≤ (p + q) / q := by rw [div_le_div_iff₀ hq hq]; nlinarith
      linarith
    have hpos1 : (0 : ℝ) ≤ Real.log (1 + p / q) + 1 := by
      have hh : (1 : ℝ) ≤ 1 + p / q := le_add_of_nonneg_right (by positivity)
      have := Real.log_nonneg hh
      linarith
    calc (1 / p) * (Real.log (1 + p / q) + 1) ≤ (2 / (p + q)) * (Real.log (1 + p / q) + 1) :=
          mul_le_mul_of_nonneg_right hfrac_le hpos1
      _ ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / q) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

/-- **Reflection transfer of integrability**: if `f∘neg` is integrable on `Ioi (-lo)`
then `f` is integrable on `Iic lo`, via the measure-preserving embedding `x ↦ -x`. -/
lemma integrableOn_Iic_of_integrableOn_Ioi_comp_neg (lo : ℝ) (f : ℝ → ℝ)
    (h : IntegrableOn (fun x => f (-x)) (Set.Ioi (-lo))) :
    IntegrableOn f (Set.Iic lo) := by
  have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap : (MeasureTheory.volume : MeasureTheory.Measure ℝ).map (fun x => -x)
      = MeasureTheory.volume := MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume
  have hiff := @MeasurableEmbedding.integrableOn_map_iff ℝ ℝ ℝ _ _ _ _
    (fun x => -x) hA f MeasureTheory.volume (Set.Iic lo)
  rw [hmap] at hiff
  rw [hiff]
  have hpreim : (fun x : ℝ => -x) ⁻¹' (Set.Iic lo) = Set.Ici (-lo) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpreim]
  show IntegrableOn (fun x => f (-x)) (Set.Ici (-lo))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact h

/-- **The window-pole envelope `G`, integrated over the whole line.** Splits `ℝ` at
`lo := min 0 γ` and `hi := max 0 γ` into the left tail (reflected onto `windowPole_tail_
integral_bound'` via `integral_comp_neg_Iic`), the middle piece (`windowPole_middle_
integral_eq`), and the right tail (`windowPole_tail_integral_bound'` directly). Both tails
share the exact identity `(1+hi)+(a+hi-γ) = (1-lo)+(a+γ-lo) = 1+a+|γ|`. -/
lemma windowPole_G_integral_bound (a γ : ℝ) (ha : 0 < a) :
    Integrable (fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) ∧
    (∫ τ : ℝ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)))
      ≤ (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        + (2 / ((1 + max 0 γ) + (a + max 0 γ - γ))) *
            (Real.log (1 + ((1 + max 0 γ) + (a + max 0 γ - γ)) / (min (1 + max 0 γ) (a + max 0 γ - γ))) + 1)
        + (2 / ((1 - min 0 γ) + (a + γ - min 0 γ))) *
            (Real.log (1 + ((1 - min 0 γ) + (a + γ - min 0 γ)) / (min (1 - min 0 γ) (a + γ - min 0 γ))) + 1) := by
  set lo : ℝ := min 0 γ with hlodef
  set hi : ℝ := max 0 γ with hidef
  have hlohi : lo ≤ hi := min_le_max
  have hhi0 : (0 : ℝ) ≤ hi := hidef ▸ le_max_left 0 γ
  have hhiγ : γ ≤ hi := hidef ▸ le_max_right 0 γ
  have hlo0 : lo ≤ (0 : ℝ) := hlodef ▸ min_le_left 0 γ
  have hloγ : lo ≤ γ := hlodef ▸ min_le_right 0 γ
  set G : ℝ → ℝ := fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)) with hGdef
  -- Right tail
  have hRp : (0 : ℝ) < 1 + hi := by linarith
  have hRq : (0 : ℝ) < a + hi - γ := by linarith
  obtain ⟨hRI, hRB⟩ := windowPole_tail_integral_bound' hi (1 + hi) (a + hi - γ) hRp hRq
  have hReq : (fun τ : ℝ => (1 : ℝ) / ((τ - hi + (1 + hi)) * (τ - hi + (a + hi - γ))))
      =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi hi))] G := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    simp only [Set.mem_Ioi] at hτ
    have hτ0 : (0 : ℝ) ≤ τ := by linarith
    show (1 : ℝ) / ((τ - hi + (1 + hi)) * (τ - hi + (a + hi - γ))) = 1 / ((1 + |τ|) * (a + |τ - γ|))
    rw [abs_of_nonneg hτ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ - γ)]
    congr 2 <;> ring
  have hGI_right : IntegrableOn G (Set.Ioi hi) := by
    rw [IntegrableOn, ← MeasureTheory.integrable_congr hReq]; exact hRI
  have hGB_right : ∫ τ in Set.Ioi hi, G τ
      ≤ (2 / ((1 + hi) + (a + hi - γ))) * (Real.log (1 + ((1 + hi) + (a + hi - γ)) / (min (1 + hi) (a + hi - γ))) + 1) := by
    rw [← MeasureTheory.integral_congr_ae hReq]; exact hRB
  -- Left tail (via reflection)
  have hLp : (0 : ℝ) < 1 - lo := by linarith
  have hLq : (0 : ℝ) < a + γ - lo := by linarith
  obtain ⟨hLI, hLB⟩ := windowPole_tail_integral_bound' (-lo) (1 - lo) (a + γ - lo) hLp hLq
  have hrefl : ∫ τ in Set.Iic lo, G τ = ∫ x in Set.Ioi (-lo), G (-x) := by
    have h := integral_comp_neg_Iic lo (fun x : ℝ => G (-x))
    simpa using h
  have hGmx_eq : (fun x : ℝ => G (-x))
      =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi (-lo)))]
      (fun x : ℝ => (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Set.mem_Ioi] at hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hxγ : (0 : ℝ) ≤ x + γ := by linarith
    show G (-x) = (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))
    show (1 : ℝ) / ((1 + |(-x)|) * (a + |(-x) - γ|))
        = (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))
    rw [abs_neg, abs_of_nonneg hx0, show -x - γ = -(x + γ) by ring, abs_neg, abs_of_nonneg hxγ]
    congr 2 <;> ring
  have hGI_reflected : IntegrableOn (fun x : ℝ => G (-x)) (Set.Ioi (-lo)) := by
    rw [IntegrableOn, MeasureTheory.integrable_congr hGmx_eq]; exact hLI
  have hGI_left : IntegrableOn G (Set.Iic lo) :=
    integrableOn_Iic_of_integrableOn_Ioi_comp_neg lo G hGI_reflected
  have hGB_left : ∫ τ in Set.Iic lo, G τ
      ≤ (2 / ((1 - lo) + (a + γ - lo))) * (Real.log (1 + ((1 - lo) + (a + γ - lo)) / (min (1 - lo) (a + γ - lo))) + 1) := by
    rw [hrefl, MeasureTheory.integral_congr_ae hGmx_eq]; exact hLB
  -- Middle piece
  obtain ⟨hMI, hMV⟩ := windowPole_middle_integral_eq a γ ha
  have hMI' : IntegrableOn G (Set.Ioc lo hi) := hMI
  have hMV' : ∫ τ in Set.Ioc lo hi, G τ
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
    rw [← intervalIntegral.integral_of_le hlohi]; exact hMV
  -- Combine
  have hset1 : Set.Iic lo ∪ Set.Ioc lo hi = Set.Iic hi := Set.Iic_union_Ioc_eq_Iic hlohi
  have hset2 : Set.Iic hi ∪ Set.Ioi hi = Set.univ := Set.Iic_union_Ioi
  have hGI_below : IntegrableOn G (Set.Iic hi) := by rw [← hset1]; exact hGI_left.union hMI'
  have hGI_univ : IntegrableOn G Set.univ := by rw [← hset2]; exact hGI_below.union hGI_right
  have hGintegrable : Integrable G := MeasureTheory.integrableOn_univ.mp hGI_univ
  refine ⟨hGintegrable, ?_⟩
  have hval_below : (∫ τ in Set.Iic hi, G τ)
      = (∫ τ in Set.Iic lo, G τ) + ∫ τ in Set.Ioc lo hi, G τ := by
    rw [← hset1,
      setIntegral_union (Set.Iic_disjoint_Ioc (le_refl lo)) measurableSet_Ioc hGI_left hMI']
  have hval_univ : (∫ τ : ℝ, G τ) = (∫ τ in Set.Iic hi, G τ) + ∫ τ in Set.Ioi hi, G τ := by
    rw [← MeasureTheory.setIntegral_univ, ← hset2,
      setIntegral_union (Set.Iic_disjoint_Ioi (le_refl hi)) measurableSet_Ioi hGI_below hGI_right]
  rw [hval_univ, hval_below, hMV']
  linarith [hGB_left, hGB_right]

/-- **The `log(1+x)` growth bound**: if `0 ≤ x ≤ c(2+R)` then `log(1+x) ≤ (1+log(1+c)/log 2)
·log(2+R)`, uniformly (the constant depends on `c` only). Reused for every log term below
(`log(1+|γ|)`, `log(1+|γ|/a)`, `log(1+D/m₀)`) by exhibiting the right linear-in-`R` bound `c`. -/
lemma log_one_add_le_of_le (x R c : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hxle : x ≤ c * (2 + R)) :
    Real.log (1 + x) ≤ (1 + Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by
  have h2R : (0 : ℝ) < 2 + R := by linarith
  have hstep1 : (1 : ℝ) + x ≤ (1 + c) * (2 + R) := by nlinarith [hxle]
  have hstep2 : Real.log (1 + x) ≤ Real.log ((1 + c) * (2 + R)) :=
    Real.log_le_log (by linarith) hstep1
  have hstep3 : Real.log ((1 + c) * (2 + R)) = Real.log (1 + c) + Real.log (2 + R) :=
    Real.log_mul (by linarith) (by linarith)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1c_nonneg : (0 : ℝ) ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hratio_ge1 : (1 : ℝ) ≤ Real.log (2 + R) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hkey : Real.log (1 + c) ≤ (Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by
    have heq : (Real.log (1 + c) / Real.log 2) * Real.log (2 + R)
        = Real.log (1 + c) * (Real.log (2 + R) / Real.log 2) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hratio_ge1 hlog1c_nonneg]
  calc Real.log (1 + x) ≤ Real.log (1 + c) + Real.log (2 + R) := by rw [← hstep3]; exact hstep2
    _ ≤ (Real.log (1 + c) / Real.log 2) * Real.log (2 + R) + Real.log (2 + R) := by linarith
    _ = (1 + Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by ring

/-- **The per-tail numeric bound.** `(2/D)·(log(1+D/minval)+1) ≤ Kt·log(2+R)/R`, given
`D ≤ 1+c₂R`, `1/D ≤ 2/R`, and `minval ≥ m₀`: the `log`-growth bound `log_one_add_le_of_le`
absorbs `D/minval`, and `1 ≤ log(2+R)/log 4` (from `R ≥ 2`) absorbs the `+1`. -/
lemma windowPole_tail_numeric_bound (R c₂ a₀ D m₀ minval : ℝ) (hR2 : 2 ≤ R)
    (hc₂pos : 0 < c₂) (hDR_hi : D ≤ 1 + c₂ * R) (hD_le_R : 1 / D ≤ 2 / R) (hDpos : 0 < D)
    (hm₀pos : 0 < m₀) (hminval_pos : 0 < minval) (hmin_ge : m₀ ≤ minval) :
    let Ktc := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2
    let Kt := 4 * (Ktc + 1 / Real.log 4)
    (2 / D) * (Real.log (1 + D / minval) + 1) ≤ Kt * Real.log (2 + R) / R := by
  intro Ktc Kt
  have hRpos : (0 : ℝ) < R := by linarith
  have hRnn : (0 : ℝ) ≤ R := hRpos.le
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2Rge : Real.log 4 ≤ Real.log (2 + R) := Real.log_le_log (by norm_num) (by linarith)
  have hone_le : (1 : ℝ) ≤ Real.log (2 + R) / Real.log 4 := by
    rw [le_div_iff₀ hlog4pos, one_mul]; exact hlog2Rge
  have hDminval_le : D / minval ≤ ((1 + c₂) / m₀) * (2 + R) := by
    have h1 : D / minval ≤ D / m₀ := div_le_div_of_nonneg_left hDpos.le hm₀pos hmin_ge
    have h2 : D / m₀ ≤ (1 + c₂ * R) / m₀ := div_le_div_of_nonneg_right hDR_hi hm₀pos.le
    have h3 : (1 + c₂ * R) / m₀ ≤ ((1 + c₂) / m₀) * (2 + R) := by
      rw [div_le_iff₀ hm₀pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm₀pos]
      nlinarith
    linarith
  have hlogD : Real.log (1 + D / minval) ≤ Ktc * Real.log (2 + R) :=
    log_one_add_le_of_le (D / minval) R ((1 + c₂) / m₀) (by positivity) hRnn (by positivity)
      hDminval_le
  have h2D_le : 2 / D ≤ 4 / R := by
    have : 2 * (1 / D) ≤ 2 * (2 / R) := mul_le_mul_of_nonneg_left hD_le_R (by norm_num)
    calc (2 : ℝ) / D = 2 * (1 / D) := by ring
      _ ≤ 2 * (2 / R) := this
      _ = 4 / R := by ring
  have hnn : (0 : ℝ) ≤ Real.log (1 + D / minval) + 1 := by
    have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + D / minval)
    linarith
  have hstep1 : (2 / D) * (Real.log (1 + D / minval) + 1) ≤ (4 / R) * (Real.log (1 + D / minval) + 1) :=
    mul_le_mul_of_nonneg_right h2D_le hnn
  have hstep2 : (4 / R) * (Real.log (1 + D / minval) + 1)
      ≤ (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hlogD, hone_le]
  have hfin : (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4)
      = Kt * Real.log (2 + R) / R := by
    show (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4)
      = 4 * (Ktc + 1 / Real.log 4) * Real.log (2 + R) / R
    field_simp
  linarith [hstep1, hstep2, hfin.le, hfin.ge]

/-- **The middle-piece numeric bound.** `(1/D)·(log(1+|γ|)+log(1+|γ|/a)) ≤ (2/R)(Km1c+Km2c)
·log(2+R)`, given `D=1+a+|γ|`, `a+|γ| ≤ c₂R`, `1/D ≤ 2/R`, and `a > a₀`: both log arguments
are bounded linearly in `R` (`|γ| ≤ c₂(2+R)`, `|γ|/a ≤ (c₂/a₀)(2+R)`) via `a₀ < a`. -/
lemma windowPole_mid_numeric_bound (a γ R c₂ a₀ D : ℝ) (ha₀pos : 0 < a₀) (ha : a₀ < a)
    (hc₂pos : 0 < c₂) (hFactB : a + |γ| ≤ c₂ * R) (hDdef : D = 1 + a + |γ|)
    (hD_le_R : 1 / D ≤ 2 / R) (hRnn : 0 ≤ R) :
    let Km1c := 1 + Real.log (1 + c₂) / Real.log 2
    let Km2c := 1 + Real.log (1 + c₂ / a₀) / Real.log 2
    (1 / D) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) ≤ (2 / R) * (Km1c + Km2c) * Real.log (2 + R) := by
  intro Km1c Km2c
  have hapos : (0 : ℝ) < a := by linarith
  have hγabs_le : |γ| ≤ c₂ * (2 + R) := by nlinarith [hFactB, abs_nonneg γ]
  have hγdiva_le : |γ| / a ≤ (c₂ / a₀) * (2 + R) := by
    have h1 : |γ| / a ≤ (a + |γ|) / a₀ := by
      rw [div_le_div_iff₀ hapos ha₀pos]
      nlinarith [ha.le, abs_nonneg γ]
    have h2 : (a + |γ|) / a₀ ≤ (c₂ * R) / a₀ := div_le_div_of_nonneg_right hFactB ha₀pos.le
    have h3 : (c₂ * R) / a₀ ≤ (c₂ / a₀) * (2 + R) := by
      have heq : (c₂ * R) / a₀ = (c₂ / a₀) * R := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlog1 : Real.log (1 + |γ|) ≤ Km1c * Real.log (2 + R) :=
    log_one_add_le_of_le |γ| R c₂ (abs_nonneg γ) hRnn hc₂pos.le hγabs_le
  have hlog2 : Real.log (1 + |γ| / a) ≤ Km2c * Real.log (2 + R) :=
    log_one_add_le_of_le (|γ| / a) R (c₂ / a₀) (by positivity) hRnn (by positivity) hγdiva_le
  have hh1 : (0 : ℝ) ≤ Real.log (1 + |γ|) := Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg γ))
  have hh2 : (0 : ℝ) ≤ Real.log (1 + |γ| / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hstep1 : (1 / D) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
      ≤ (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) :=
    mul_le_mul_of_nonneg_right hD_le_R (by linarith)
  have hstep2 : (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
      ≤ (2 / R) * (Km1c + Km2c) * Real.log (2 + R) := by
    have : (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        ≤ (2 / R) * ((Km1c + Km2c) * Real.log (2 + R)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [this]
  linarith [hstep1, hstep2]

/-- **The window-pole envelope, fully quantified.** Converts `windowPole_G_integral_bound`'s
`(a,γ)`-shaped estimate into `K'·log(2+R)/R` via the geometric facts `windowPole_norm_le_
two_mul_sep` / `windowPole_sep_le_const_mul_norm` (giving `R/2 ≤ D ≤ 1+c₂R`) and the two
numeric lemmas above, applied once to the middle piece and twice (same `D`) to the tails. -/
lemma windowPole_G_numeric_bound (a γ R c₂ a₀ : ℝ) (ha₀pos : 0 < a₀) (ha : a₀ < a)
    (hR2 : 2 ≤ R) (hc₂pos : 0 < c₂) (hFactA : R ≤ 2 * (a + |γ|)) (hFactB : a + |γ| ≤ c₂ * R) :
    let hi := max 0 γ
    let lo := min 0 γ
    let m₀ := min 1 a₀
    let Ktc := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2
    let Kt := 4 * (Ktc + 1 / Real.log 4)
    let Km1c := 1 + Real.log (1 + c₂) / Real.log 2
    let Km2c := 1 + Real.log (1 + c₂ / a₀) / Real.log 2
    let Km := 2 * (Km1c + Km2c)
    (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        + (2 / ((1 + hi) + (a + hi - γ))) * (Real.log (1 + ((1 + hi) + (a + hi - γ)) / (min (1 + hi) (a + hi - γ))) + 1)
        + (2 / ((1 - lo) + (a + γ - lo))) * (Real.log (1 + ((1 - lo) + (a + γ - lo)) / (min (1 - lo) (a + γ - lo))) + 1)
      ≤ (Km + 2 * Kt) * Real.log (2 + R) / R := by
  intro hi lo m₀ Ktc Kt Km1c Km2c Km
  have hapos : (0 : ℝ) < a := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hRnn : (0 : ℝ) ≤ R := hRpos.le
  have hm₀pos : (0 : ℝ) < m₀ := lt_min one_pos ha₀pos
  have hDdef1 : (1 + hi) + (a + hi - γ) = 1 + a + |γ| := by
    show (1 + max 0 γ) + (a + max 0 γ - γ) = 1 + a + |γ|
    rcases le_total 0 γ with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have hDdef2 : (1 - lo) + (a + γ - lo) = 1 + a + |γ| := by
    show (1 - min 0 γ) + (a + γ - min 0 γ) = 1 + a + |γ|
    rcases le_total 0 γ with h | h
    · rw [min_eq_left h, abs_of_nonneg h]; ring
    · rw [min_eq_right h, abs_of_nonpos h]; ring
  set D : ℝ := 1 + a + |γ| with hDdef
  have hDR_lo : R / 2 ≤ D := by rw [hDdef]; have := abs_nonneg γ; linarith
  have hDR_hi : D ≤ 1 + c₂ * R := by rw [hDdef]; linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hD_le_R : 1 / D ≤ 2 / R := by rw [div_le_div_iff₀ hDpos hRpos]; linarith
  have hminp1 : min (1 : ℝ) a ≤ 1 + hi := by
    have hhi0 : (0 : ℝ) ≤ hi := le_max_left 0 γ
    calc min (1 : ℝ) a ≤ 1 := min_le_left _ _
      _ ≤ 1 + hi := by linarith
  have hminq1 : min (1 : ℝ) a ≤ a + hi - γ := by
    have hhiγ : γ ≤ hi := le_max_right 0 γ
    calc min (1 : ℝ) a ≤ a := min_le_right _ _
      _ ≤ a + hi - γ := by linarith
  have hminp2 : min (1 : ℝ) a ≤ 1 - lo := by
    have hlo0 : lo ≤ (0 : ℝ) := min_le_left 0 γ
    calc min (1 : ℝ) a ≤ 1 := min_le_left _ _
      _ ≤ 1 - lo := by linarith
  have hminq2 : min (1 : ℝ) a ≤ a + γ - lo := by
    have hloγ : lo ≤ γ := min_le_right 0 γ
    calc min (1 : ℝ) a ≤ a := min_le_right _ _
      _ ≤ a + γ - lo := by linarith
  have hm0_le : m₀ ≤ min (1 : ℝ) a := min_le_min (le_refl 1) ha.le
  have hmin_ge1 : m₀ ≤ min (1 + hi) (a + hi - γ) := hm0_le.trans (le_min hminp1 hminq1)
  have hmin_ge2 : m₀ ≤ min (1 - lo) (a + γ - lo) := hm0_le.trans (le_min hminp2 hminq2)
  have hminval1_pos : (0 : ℝ) < min (1 + hi) (a + hi - γ) := lt_of_lt_of_le hm₀pos hmin_ge1
  have hminval2_pos : (0 : ℝ) < min (1 - lo) (a + γ - lo) := lt_of_lt_of_le hm₀pos hmin_ge2
  have hmid := windowPole_mid_numeric_bound a γ R c₂ a₀ D ha₀pos ha hc₂pos hFactB hDdef hD_le_R hRnn
  have htail1 := windowPole_tail_numeric_bound R c₂ a₀ D m₀ (min (1 + hi) (a + hi - γ)) hR2 hc₂pos
    hDR_hi hD_le_R hDpos hm₀pos hminval1_pos hmin_ge1
  have htail2 := windowPole_tail_numeric_bound R c₂ a₀ D m₀ (min (1 - lo) (a + γ - lo)) hR2 hc₂pos
    hDR_hi hD_le_R hDpos hm₀pos hminval2_pos hmin_ge2
  rw [hDdef1, hDdef2]
  have heq : (Km + 2 * Kt) * Real.log (2 + R) / R
      = (2 / R) * (Km1c + Km2c) * Real.log (2 + R) + Kt * Real.log (2 + R) / R + Kt * Real.log (2 + R) / R := by
    show (2 * (Km1c + Km2c) + 2 * Kt) * Real.log (2 + R) / R
      = (2 / R) * (Km1c + Km2c) * Real.log (2 + R) + Kt * Real.log (2 + R) / R + Kt * Real.log (2 + R) / R
    field_simp
    ring
  rw [heq]
  linarith [hmid, htail1, htail2]

lemma windowPoleMajorant_integral_bound (C σ : ℝ) (hC : 0 ≤ C) (hσ : 1 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      Integrable (windowPoleMajorant C σ ρ) ∧
      (∫ τ : ℝ, windowPoleMajorant C σ ρ τ) ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2 := by
  set a₀ : ℝ := σ - 1 with ha₀def
  have ha₀pos : 0 < a₀ := by rw [ha₀def]; linarith
  set c₂ : ℝ := σ / 2 + Real.sqrt 2 with hc₂def
  have hc₂pos : 0 < c₂ := by rw [hc₂def]; positivity
  set m₀ : ℝ := min 1 a₀ with hm₀def
  set Ktc : ℝ := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2 with hKtcdef
  set Kt : ℝ := 4 * (Ktc + 1 / Real.log 4) with hKtdef
  set Km1c : ℝ := 1 + Real.log (1 + c₂) / Real.log 2 with hKm1cdef
  set Km2c : ℝ := 1 + Real.log (1 + c₂ / a₀) / Real.log 2 with hKm2cdef
  set Km : ℝ := 2 * (Km1c + Km2c) with hKmdef
  set K : ℝ := 2 * Real.sqrt 2 * C * σ * (Km + 2 * Kt) with hKdef
  have hKnn : 0 ≤ K := by
    have h1 : (0 : ℝ) ≤ Ktc := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + (1 + c₂) / m₀)
      have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      rw [hKtcdef]; positivity
    have h2 : (0 : ℝ) ≤ Km1c := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + c₂)
      rw [hKm1cdef]; positivity
    have h3 : (0 : ℝ) ≤ Km2c := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + c₂ / a₀)
      rw [hKm2cdef]; positivity
    have h4 : (0 : ℝ) ≤ Kt := by rw [hKtdef]; positivity
    have h5 : (0 : ℝ) ≤ Km := by rw [hKmdef]; linarith
    rw [hKdef]; positivity
  refine ⟨K, hKnn, fun ρ hρre hρnorm => ?_⟩
  set a : ℝ := σ - ρ.re with hadef
  set γ : ℝ := ρ.im with hγdef
  set R : ℝ := ‖ρ‖ with hRdef
  have hapos : 0 < a := by rw [hadef]; linarith
  have hRpos : 0 < R := by rw [hRdef]; linarith [hρnorm]
  have hFactA : R ≤ 2 * (a + |γ|) := windowPole_norm_le_two_mul_sep hσ hρre hρnorm
  have hFactB : a + |γ| ≤ c₂ * R := windowPole_sep_le_const_mul_norm hσ hρnorm
  obtain ⟨hGI, hGB⟩ := windowPole_G_integral_bound a γ hapos
  have hGnum := windowPole_G_numeric_bound a γ R c₂ a₀ ha₀pos (by rw [hadef]; linarith [hρre])
    hρnorm hc₂pos hFactA hFactB
  have hGtot : (∫ τ : ℝ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) ≤ (Km + 2 * Kt) * Real.log (2 + R) / R :=
    hGB.trans hGnum
  have hdom : ∀ τ : ℝ, windowPoleMajorant C σ ρ τ
      ≤ (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|))) := by
    intro τ
    have hcollapse := windowPole_collapse_ineq hσ.le τ
    have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have h1t : (0 : ℝ) < 1 + |τ| := by positivity
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    have hkey : (σ + |τ|) * (1 + |τ|) ≤ (2 * σ) * (1 + τ ^ 2) := by
      rw [div_le_div_iff₀ ht2 h1t] at hcollapse; linarith
    have hsqrt2nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    show Real.sqrt 2 * C * (σ + |τ|) / ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)
      ≤ (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|)))
    rw [← hadef, ← hγdef, ← hRdef, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg hsqrt2nn hC) hDpos.le),
      mul_pos hDpos hRpos]
  have hnn : ∀ τ : ℝ, 0 ≤ windowPoleMajorant C σ ρ τ := by
    intro τ
    show (0 : ℝ) ≤ Real.sqrt 2 * C * (σ + |τ|) / ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)
    rw [← hadef, ← hγdef, ← hRdef]
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    positivity
  have hmajI : Integrable (fun τ => (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|)))) :=
    hGI.const_mul _
  have hmeas : AEStronglyMeasurable (windowPoleMajorant C σ ρ) MeasureTheory.volume := by
    apply Continuous.aestronglyMeasurable
    unfold windowPoleMajorant
    have hden_cont : Continuous (fun τ : ℝ => (1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖) := by
      fun_prop
    have hden_ne : ∀ τ, (1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖ ≠ 0 := by
      intro τ
      have hDpos : (0 : ℝ) < (σ - ρ.re) + |τ - ρ.im| := by
        rw [show (σ - ρ.re) = a from hadef.symm, show ρ.im = γ from hγdef.symm]
        have := abs_nonneg (τ - γ); linarith
      have hRnn : (0 : ℝ) < ‖ρ‖ := by rw [← hRdef]; exact hRpos
      positivity
    exact (continuous_const.mul (by fun_prop)).div hden_cont hden_ne
  refine ⟨MeasureTheory.Integrable.mono' hmajI hmeas (Filter.Eventually.of_forall (fun τ => by
    rw [Real.norm_of_nonneg (hnn τ)]; exact hdom τ)), ?_⟩
  calc (∫ τ : ℝ, windowPoleMajorant C σ ρ τ)
      ≤ ∫ τ : ℝ, (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|))) :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hmajI
          (Filter.Eventually.of_forall hdom)
    _ = (2 * Real.sqrt 2 * C * σ / R) * ∫ τ : ℝ, (1 / ((1 + |τ|) * (a + |τ - γ|))) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * Real.sqrt 2 * C * σ / R) * ((Km + 2 * Kt) * Real.log (2 + R) / R) := by
        apply mul_le_mul_of_nonneg_left hGtot (by positivity)
    _ = K * Real.log (2 + R) / R ^ 2 := by
        rw [hKdef]; field_simp

/-- **The two-parameter window–pole integral estimate (the isolated residue).**
On a vertical line `Re = σ` with `σ > 1`, the window envelope `‖M_g(σ+iτ)‖`
(`C/(1+τ²)` decay) integrated against the moved pole `‖s‖/(‖s−ρ‖·‖ρ‖)` is bounded
by `K·log(2+‖ρ‖)/‖ρ‖²`, uniformly over zeros `ρ` (`Re ρ < 1`, `‖ρ‖ ≥ 2`).

Mechanism (the honest gap): the cancellation `1/(s−ρ)+1/ρ = s/((s−ρ)ρ)` has
already been applied, so the integrand is `‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖)`. Split at
`|τ − Im ρ| ≤ 1`: on the *near* piece `‖s−ρ‖ ≥ σ−1` (uniform, from `Re ρ < 1 < σ`)
and the window's `C/(1+τ²)` decay controls the mass; on the *far* piece
`‖s−ρ‖ ≥ |τ − Im ρ|` and the `1/((1+|τ|)|τ−γ|)` convolution produces the `log`.
Mathlib lacks `∫ 1/√(a²+x²)`, so the sharp bound must be built by hand; this is
the single named residue of stage 3b. -/
lemma window_pole_integral_bound
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      (∫ τ : ℝ, ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ‖ * ‖ρ‖))
        ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2 := by
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hC0 : 0 ≤ C := by
    have := le_trans (norm_nonneg _) (hC 0); simpa using this
  obtain ⟨K, hK0, hcore⟩ := windowPoleMajorant_integral_bound C σ hC0 hσ
  refine ⟨K, hK0, fun ρ hρre hρnorm => ?_⟩
  obtain ⟨hInt, hBound⟩ := hcore ρ hρre hρnorm
  have hσnn : (0 : ℝ) ≤ σ := by linarith
  have hσρ : ρ.re < σ := lt_trans hρre hσ
  have hRpos : 0 < ‖ρ‖ := lt_of_lt_of_le (by norm_num) hρnorm
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun τ => ?_) hInt
    (ae_of_all _ fun τ => ?_)) hBound
  · positivity
  · have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hDp : (0 : ℝ) < (σ - ρ.re) + |τ - ρ.im| :=
      add_pos_of_pos_of_nonneg (by linarith) (abs_nonneg _)
    have hSbound : ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ≤ σ + |τ| := by
      rw [Complex.norm_add_mul_I,
        show σ + |τ| = Real.sqrt ((σ + |τ|) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt; nlinarith [abs_nonneg τ, sq_abs τ, hσnn]
    have hDbound : ((σ - ρ.re) + |τ - ρ.im|) / Real.sqrt 2
        ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - ρ‖ := by
      set z : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I - ρ with hz
      have hre : z.re = σ - ρ.re := by
        rw [hz]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have him : z.im = τ - ρ.im := by
        rw [hz]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
      have hkey : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
        have hL : (0 : ℝ) ≤ |z.re| + |z.im| := by positivity
        have hRnn : (0 : ℝ) ≤ Real.sqrt 2 * ‖z‖ := by positivity
        have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
            Complex.normSq_apply]
          nlinarith [sq_abs z.re, sq_abs z.im, add_sq_le (a := |z.re|) (b := |z.im|)]
        calc |z.re| + |z.im| = Real.sqrt ((|z.re| + |z.im|) ^ 2) := (Real.sqrt_sq hL).symm
          _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hRnn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
      calc (σ - ρ.re) + |τ - ρ.im| ≤ |z.re| + |z.im| := by
            rw [hre, him]; gcongr; exact le_abs_self _
        _ ≤ Real.sqrt 2 * ‖z‖ := hkey
        _ = ‖z‖ * Real.sqrt 2 := by ring
    have hgeom := windowPole_pointwise (hC τ) (norm_nonneg _) hSbound
      hDbound hDp hRpos ht2 hC0 (add_nonneg hσnn (abs_nonneg τ))
    simpa only [windowPoleMajorant] using hgeom

end RH.FieldWeilLevels.Xi
end
section
open MeasureTheory Complex Real
open scoped ArithmeticFunction
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
namespace RH.FieldWeilLevels.GuinandWeil
open RH.Thesis
/-- Continuity of the window transform along a vertical line, as a function of the
imaginary part `τ`.  By `continuous_of_dominated`: the integrand is dominated by the
`τ`-independent envelope `‖g w‖·e^{(σ-½)w}` (the `τ` only contributes phase). -/
lemma mellinWindow_vert_continuous {x : ℝ} (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) :
    Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => hw (hg.support w hlt))
  set F : ℝ → ℝ → ℂ :=
    fun τ w => (g w : ℂ) * Complex.exp (((σ:ℂ) + (τ:ℂ)*Complex.I - 1/2) * (w:ℂ)) with hF
  have hEq : (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I))
      = fun τ => ∫ w : ℝ, F τ w := by
    funext τ; rfl
  rw [hEq]
  set bound : ℝ → ℝ := fun w => ‖g w‖ * Real.exp ((σ - 1/2) * w) with hbound
  have hre : ∀ (τ w : ℝ),
      (((σ:ℂ) + (τ:ℂ)*Complex.I - 1/2) * (w:ℂ)).re = (σ - 1/2) * w := by
    intro τ w
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  apply continuous_of_dominated (bound := bound)
  · intro τ
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (by fun_prop))
  · intro τ
    filter_upwards with w
    rw [hF]
    simp only
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre τ w]
  · rw [hbound]
    exact ((hg_cont.norm).mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      ((hgcs.norm).mul_right)
  · filter_upwards with w
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- Absolute convergence of the prime comb weights `Λ(n)·n^{-(1+ε)}` for `ε > 0`,
from `LSeriesSummable_vonMangoldt` on `Re s > 1`. -/
lemma comb_summable (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (1 + ε : ℂ))
    (by simp; linarith)).norm
  refine h.congr ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · rw [LSeries.term_def]
    simp only [hn, if_false, norm_div]
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    congr 1

/-- **W3 stage 3c — the right line becomes the comb.**  On the vertical line
`σ = 1+ε`, the vertical integral of the window transform `mellinWindow g` against
the log-derivative Dirichlet series `-ζ'/ζ = Σ Λ(n) n^{-s}` evaluates term by term
(via the right-line atom `mellinWindow_inversion`) to the prime comb.  The swap of
`∫` and `Σ` is `integral_tsum_of_summable_integral_norm`; its side conditions are
per-term integrability (window decay) and `Σ_n Λ(n) n^{-(1+ε)} < ∞`
(`LSeriesSummable_vonMangoldt`). -/
theorem rightLine_eq_comb {x : ℝ} (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
  classical
  have hcast : ((1 + ε : ℝ) : ℂ) = (1 + ε : ℂ) := by push_cast; ring
  have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
  -- ‖(n)^{-(1+ε)-iτ}‖ = n^{-(1+ε)}, uniformly in τ and for every n (including 0).
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(1 + ε) : ℝ) := by
    intro n τ
    have hre : (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)).re = -(1 + ε) := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre]; intro h; linarith), hre]
  -- continuity of the vertical window transform on this line
  have contMW : Continuous (fun τ : ℝ => mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)) := by
    have := mellinWindow_vert_continuous g hg (1 + ε)
    simp only [hcast] at this
    exact this
  -- continuity of each summand
  have hContF : ∀ n : ℕ, Continuous (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [hΛ0, zero_mul, mul_zero]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact contMW.mul (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hncne)))
  -- pointwise norm of the summand
  have hnormF : ∀ (n : ℕ) (τ : ℝ),
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖
      = (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
          ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖ := by
    intro n τ
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnormcpow n τ]
    ring
  -- each summand is integrable
  have hFint : ∀ n : ℕ, Integrable (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    obtain ⟨Cd, hCd⟩ := mellinWindow_decay x hx g hg (1 + ε)
    simp only [hcast] at hCd
    apply Integrable.mono' (g := fun τ : ℝ => (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) * (Cd / (1 + τ ^ 2)))
    · apply Integrable.const_mul
      have he : (fun τ : ℝ => Cd / (1 + τ ^ 2)) = fun τ => Cd * (1 + τ ^ 2)⁻¹ := by
        funext τ; rw [div_eq_mul_inv]
      rw [he]; exact integrable_inv_one_add_sq.const_mul Cd
    · exact (hContF n).aestronglyMeasurable
    · filter_upwards with τ
      rw [hnormF n τ]
      apply mul_le_mul_of_nonneg_left (hCd τ)
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- the per-term integral norms are summable
  have hFsum : Summable (fun n : ℕ => ∫ τ : ℝ,
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖) := by
    have hB0 : ∀ n : ℕ, (∫ τ : ℝ,
        ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖)
        = (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
            (∫ τ : ℝ, ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖) := by
      intro n
      simp_rw [hnormF n]
      rw [integral_const_mul]
    simp_rw [hB0]
    exact (comb_summable ε hε).mul_right _
  -- per-term evaluation via the right-line atom
  have hB : ∀ n : ℕ, (∫ τ : ℝ,
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))))
      = (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) := by
    intro n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn; simp
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpt : ∀ τ : ℝ,
          mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
            ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
          = ((Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ))) *
              (mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I)) := by
        intro τ
        have hcpow : (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))
            = (n : ℂ) ^ (-(1 + ε : ℂ)) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I) := by
          rw [show -((1 + ε : ℂ) + (τ : ℂ) * Complex.I)
                = (-(1 + ε : ℂ)) + (-((τ : ℂ) * Complex.I)) from by ring,
            Complex.cpow_add _ _ hncne]
          congr 1
          rw [Complex.cpow_def_of_ne_zero hncne,
            show Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) from by
              rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity)]]
          congr 1
          push_cast; ring
        rw [hcpow]; ring
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hatom := mellinWindow_inversion x hx g hg (1 + ε) (Real.log n)
      simp only [hcast] at hatom
      have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      rw [show ((1 : ℝ) / 2 + ε) = 1 + ε - 1 / 2 from by ring]
      apply mul_left_cancel₀ hne
      rw [hatom, ← mul_assoc,
        one_div_mul_cancel (show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 from
          mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)), one_mul]
  -- assemble
  calc ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = ∫ τ : ℝ, ∑' n : ℕ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) := by
        apply MeasureTheory.integral_congr_ae; filter_upwards with τ; rw [← tsum_mul_left]
    _ = ∑' n : ℕ, ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) :=
        (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) :=
        tsum_congr hB
    _ = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
        rw [← tsum_mul_left]; apply tsum_congr; intro n; ring

end RH.FieldWeilLevels.GuinandWeil
end
section
open Complex MeasureTheory
open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.FieldWeilLevels.GuinandWeil
namespace RH.FieldWeilLevels.PoleTerms
open RH.Thesis
/-- **The half-line decomposition of the pole moment.** For an even window, `M₀`
splits into the two `e^{±w/2}` half-line integrals — exactly the closed forms the
two pole line-integrals reduce to (the `1/s` twin gives `∫₀^∞ g e^{-w/2}`, the
`1/(s-1)` twin gives `∫₀^∞ g e^{+w/2}`), and their sum is `M₀`. -/
theorem poleMoment_halfline (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    poleMoment g
      = (∫ w in Set.Ioi (0:ℝ), g w * Real.exp (-w / 2))
        + (∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2)) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hfcont : Continuous (fun w : ℝ => g w * Real.exp (-w / 2)) :=
    hcont.mul (Real.continuous_exp.comp (by fun_prop))
  have hfcs : HasCompactSupport (fun w : ℝ => g w * Real.exp (-w / 2)) := hgcs.mul_right
  have hfint : Integrable (fun w : ℝ => g w * Real.exp (-w / 2)) :=
    hfcont.integrable_of_hasCompactSupport hfcs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    (hfint.integrableOn) (hfint.integrableOn)
  have hpm : poleMoment g = ∫ w, g w * Real.exp (-w / 2) := by unfold poleMoment; rfl
  have hrefl : (∫ w in Set.Iic (0:ℝ), g w * Real.exp (-w / 2))
      = ∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y : ℝ => g y * Real.exp (y / 2))
    simp only [neg_zero] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Iic
    intro w _
    simp only
    rw [hg.even w]
  rw [hpm, ← hsplit, hrefl, add_comm]

/-- **(D1) the `1/s` integral representation on the line** `Re s = σ > 0`:
`1/(σ+iτ) = ∫₀^∞ e^{-(σ+iτ)u} du`. -/
theorem inv_s_integral_rep (σ τ : ℝ) (hσ : 0 < σ) :
    (∫ u in Set.Ioi (0:ℝ),
        Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)))
      = (1 : ℂ) / ((σ:ℂ) + (τ:ℂ) * Complex.I) := by
  have hare : (-((σ:ℂ) + (τ:ℂ) * Complex.I)).re < 0 := by
    rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using hσ
  have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- **(D2) the inner τ-integral, per u**: `∫_τ M_g(σ+iτ) e^{-(σ+iτ)u} dτ = 2π·g(u)·e^{-u/2}`.
The `e^{-σu}` factors out and the remaining kernel is exactly the Mellin inversion. -/
theorem inner_tau_integral (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ u : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2) := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  -- factor the u-part: exp(-(σ+iτ)u) = exp(-σu) · exp(-iτu)
  have hpt : ∀ τ : ℝ,
      mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I) * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))
        = Complex.exp (-(σ:ℂ) * (u:ℂ)) *
            (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
              * Complex.exp (-(τ:ℂ) * (u:ℂ) * Complex.I)) := by
    intro τ
    rw [show -((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)
          = (-(σ:ℂ) * (u:ℂ)) + (-(τ:ℂ) * (u:ℂ) * Complex.I) from by ring, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  -- the remaining τ-integral is 2π · g(u) · e^{(σ-1/2)u} by Mellin inversion
  have hinv := mellinWindow_inversion x hx g hg σ u
  have hπc : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have hpne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ
    simp [hpne]
  have hint : (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(τ:ℂ) * (u:ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * ((g u : ℂ) * (Real.exp ((σ - 1/2) * u) : ℂ)) := by
    rw [← hinv]
    push_cast
    rw [← mul_assoc, mul_one_div, div_self hπc, one_mul]
  rw [hint, Complex.ofReal_exp]
  rw [show Complex.exp (-(σ:ℂ) * (u:ℂ)) * (((2 * Real.pi : ℝ) : ℂ) *
      ((g u : ℂ) * Complex.exp (((σ - 1/2) * u : ℝ) : ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) *
          (Complex.exp (-(σ:ℂ) * (u:ℂ)) * Complex.exp (((σ - 1/2) * u : ℝ) : ℂ)) from by ring]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **(D3) THE BRICK — the `1/s` pole line-integral.** For `σ > 0`,
`∫_τ M_g((σ)+iτ)·(1/((σ)+iτ)) dτ = 2π · ∫₀^∞ g(w) e^{-w/2} dw`.
Route: `1/s = ∫₀^∞ e^{-su}` (D1) → Fubini (product-integrable domination
`‖M_g‖·e^{-σu} ≤ (C/(1+τ²))·e^{-σu}`) → inner τ-integral (D2). -/
theorem pole_lineIntegral_pos (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 0 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / ((σ:ℂ) + (τ:ℂ) * Complex.I)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ((∫ w in Set.Ioi (0:ℝ), g w * Real.exp (-w / 2) : ℝ) : ℂ) := by
  classical
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  -- (i) vertical-section continuity of the Mellin root (τ-uniform bound `|g|·e^{(σ-½)w}`)
  have hbound_int : Integrable (fun w : ℝ => ‖g w‖ * Real.exp ((σ - 1 / 2) * w)) :=
    (hcont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) := by
    have hEq : (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I))
        = fun τ : ℝ => ∫ w, (g w : ℂ) *
            Complex.exp (((σ:ℂ) + (τ:ℂ) * Complex.I - 1 / 2) * (w:ℂ)) := by
      funext τ; rfl
    rw [hEq]
    apply MeasureTheory.continuous_of_dominated
      (bound := fun w => ‖g w‖ * Real.exp ((σ - 1 / 2) * w))
    · intro τ
      exact ((Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable
    · intro τ
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_of_eq
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · exact hbound_int
    · filter_upwards with w
      exact (Complex.continuous_ofReal.comp continuous_const).mul (Complex.continuous_exp.comp
        (by fun_prop))
  -- (ii) product-integrable domination for Fubini
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-σ * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := exp_neg_integrableOn_Ioi 0 hσ
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))‖ = Real.exp (-σ * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.mul_im, Complex.neg_im,
          Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- (iii) assemble: rep → pull-in → swap → inner → scale
  simp_rw [show ∀ τ : ℝ, (1 : ℂ) / ((σ:ℂ) + (τ:ℂ) * Complex.I)
      = ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))
      from fun τ => (inv_s_integral_rep σ τ hσ).symm,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [inner_tau_integral x hx g hg σ]
  have hpt : ∀ u : ℝ, ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2)
      = ((2 * Real.pi : ℝ) : ℂ) * (((g u * Real.exp (-u / 2) : ℝ)) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul (g u) (Real.exp (-u / 2)), Complex.ofReal_exp,
      show (((-u / 2 : ℝ)) : ℂ) = -(u:ℂ) / 2 from by push_cast; ring]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

/-- **(D1') the `1/(s-1)` integral representation on the line** `Re s = σ > 1`. -/
theorem inv_s1_integral_rep (σ τ : ℝ) (hσ : 1 < σ) :
    (∫ u in Set.Ioi (0:ℝ),
        Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)))
      = (1 : ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) := by
  have hare : (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)).re < 0 := by
    simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
    linarith
  have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- **(D2') the twin inner τ-integral** reduces to (D2): the extra `e^{u}` factors
out, so `∫_τ M_g(σ+iτ) e^{-((σ-1)+iτ)u} dτ = 2π·g(u)·e^{+u/2}`. -/
theorem inner_tau_integral_twin (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ u : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((u:ℂ) / 2) := by
  have hpt : ∀ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))
      = Complex.exp (u:ℂ) * (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))) := by
    intro τ
    rw [show -(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)
          = (u:ℂ) + (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)) from by ring, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, inner_tau_integral x hx g hg σ]
  rw [show Complex.exp (u:ℂ) * (((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * (Complex.exp (u:ℂ) * Complex.exp (-(u:ℂ) / 2))
      from by ring, ← Complex.exp_add]
  congr 2
  ring

/-- **(D3') THE TWIN — the `1/(s-1)` pole line-integral.** For `σ > 1`,
`∫_τ M_g((σ)+iτ)·(1/((σ)+iτ-1)) dτ = 2π · ∫₀^∞ g(w) e^{+w/2} dw`. -/
theorem pole_lineIntegral_twin (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ((∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2) : ℝ) : ℂ) := by
  classical
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hbound_int : Integrable (fun w : ℝ => ‖g w‖ * Real.exp ((σ - 1 / 2) * w)) :=
    (hcont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) := by
    have hEq : (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I))
        = fun τ : ℝ => ∫ w, (g w : ℂ) *
            Complex.exp (((σ:ℂ) + (τ:ℂ) * Complex.I - 1 / 2) * (w:ℂ)) := by
      funext τ; rfl
    rw [hEq]
    apply MeasureTheory.continuous_of_dominated
      (bound := fun w => ‖g w‖ * Real.exp ((σ - 1 / 2) * w))
    · intro τ
      exact ((Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable
    · intro τ
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_of_eq
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · exact hbound_int
    · filter_upwards with w
      exact (Complex.continuous_ofReal.comp continuous_const).mul (Complex.continuous_exp.comp
        (by fun_prop))
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-(σ - 1) * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))‖
          = Real.exp (-(σ - 1) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im,
          Complex.sub_im, Complex.add_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  simp_rw [show ∀ τ : ℝ, (1 : ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)
      = ∫ u in Set.Ioi (0:ℝ), Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))
      from fun τ => (inv_s1_integral_rep σ τ hσ).symm,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [inner_tau_integral_twin x hx g hg σ]
  have hpt : ∀ u : ℝ, ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((u:ℂ) / 2)
      = ((2 * Real.pi : ℝ) : ℂ) * (((g u * Real.exp (u / 2) : ℝ)) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul (g u) (Real.exp (u / 2)), Complex.ofReal_exp,
      show (((u / 2 : ℝ)) : ℂ) = (u:ℂ) / 2 from by push_cast; ring]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

/-- **The two pole line-integrals sum to `2π·M₀`** — the honest decomposition:
`(1/s)`-twin + `(s-1)`-twin `= 2π·(∫₀^∞ g e^{-w/2} + ∫₀^∞ g e^{+w/2}) = 2π·M₀`,
by (D3) + (D3') + the half-line split (C). Requires `σ > 1`. -/
theorem pole_lineIntegrals_sum (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / ((σ:ℂ) + (τ:ℂ) * Complex.I)))
      + (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)))
      = ((2 * Real.pi : ℝ) : ℂ) * (poleMoment g : ℂ) := by
  rw [pole_lineIntegral_pos x hx g hg σ (by linarith),
      pole_lineIntegral_twin x hx g hg σ hσ,
      poleMoment_halfline x hx g hg]
  push_cast
  ring

end RH.FieldWeilLevels.PoleTerms
end
section
namespace RH.FieldWeilLevels.GuinandWeil
open RH.Thesis
open Complex MeasureTheory Filter Set
open scoped Topology
/-- W3 stage 2b — line shift for an analytic integrand.  The two whole-line
vertical integrals of an `F` differentiable on the closed strip `a ≤ Re ≤ b`
with `C/(1+τ²)` decay agree.  Rectangle Cauchy–Goursat at heights `±T`, edges
killed as `T → ∞`. -/
theorem lineShift_of_differentiable (F : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ F z)
    (hdecay : ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖F (σ + τ * Complex.I)‖ ≤ C / (1 + τ ^ 2)) :
    (∫ τ : ℝ, F (a + τ * Complex.I)) = ∫ τ : ℝ, F (b + τ * Complex.I) := by
  obtain ⟨C, hC⟩ := hdecay
  set La : ℂ := ∫ τ : ℝ, F (a + τ * Complex.I) with hLa
  set Lb : ℂ := ∫ τ : ℝ, F (b + τ * Complex.I) with hLb
  -- Continuity along the two vertical lines.
  have hcont_a : Continuous (fun τ : ℝ => F (a + τ * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hg : ContinuousAt (fun s : ℝ => (a + s * Complex.I : ℂ)) τ := by fun_prop
    have hre : (a + τ * Complex.I : ℂ).re ∈ Set.Icc a b := by
      have : (a + τ * Complex.I : ℂ).re = a := by simp
      rw [this]; exact Set.mem_Icc.mpr ⟨le_refl a, hab⟩
    have hFat : ContinuousAt F ((fun s : ℝ => (a + s * Complex.I : ℂ)) τ) :=
      (hd _ hre).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (a + s * Complex.I : ℂ)) hFat hg
  have hcont_b : Continuous (fun τ : ℝ => F (b + τ * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hg : ContinuousAt (fun s : ℝ => (b + s * Complex.I : ℂ)) τ := by fun_prop
    have hre : (b + τ * Complex.I : ℂ).re ∈ Set.Icc a b := by
      have : (b + τ * Complex.I : ℂ).re = b := by simp
      rw [this]; exact Set.mem_Icc.mpr ⟨hab, le_refl b⟩
    have hFat : ContinuousAt F ((fun s : ℝ => (b + s * Complex.I : ℂ)) τ) :=
      (hd _ hre).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (b + s * Complex.I : ℂ)) hFat hg
  -- Integrability along the two vertical lines (dominated by `C/(1+τ²)`).
  have hint_a : Integrable (fun τ : ℝ => F (a + τ * Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hcont_a.aestronglyMeasurable ?_
    filter_upwards with τ
    have := hC a (Set.mem_Icc.mpr ⟨le_refl a, hab⟩) τ
    rwa [div_eq_mul_inv] at this
  have hint_b : Integrable (fun τ : ℝ => F (b + τ * Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hcont_b.aestronglyMeasurable ?_
    filter_upwards with τ
    have := hC b (Set.mem_Icc.mpr ⟨hab, le_refl b⟩) τ
    rwa [div_eq_mul_inv] at this
  -- Envelope tendsto helpers.
  have hden : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
  have hinv : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have henv : Tendsto (fun T : ℝ => C / (1 + T ^ 2)) atTop (𝓝 0) := by
    have h := hinv.const_mul C
    simpa [div_eq_mul_inv] using h
  have hg0 : Tendsto (fun T : ℝ => C / (1 + T ^ 2) * |b - a|) atTop (𝓝 0) := by
    simpa using henv.mul_const |b - a|
  -- Horizontal edges die.
  have htop0 : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hg0
    have hpt : ∀ x ∈ Set.uIoc a b, ‖F (x + T * Complex.I)‖ ≤ C / (1 + T ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hC x (Set.Ioc_subset_Icc_self hx) T
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hbot0 : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + (-T) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hg0
    have hpt : ∀ x ∈ Set.uIoc a b, ‖F (x + (-T) * Complex.I)‖ ≤ C / (1 + T ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have h := hC x (Set.Ioc_subset_Icc_self hx) (-T)
      rw [show (1 + (-T) ^ 2 : ℝ) = 1 + T ^ 2 from by ring] at h
      simpa using h
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Vertical truncated integrals converge to the whole-line integrals.
  have hneg : Tendsto (fun T : ℝ => -T) atTop atBot := tendsto_neg_atTop_atBot
  have hpos : Tendsto (fun T : ℝ => T) atTop atTop := tendsto_id
  have hVa : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (a + y * Complex.I)) atTop (𝓝 La) :=
    intervalIntegral_tendsto_integral hint_a hneg hpos
  have hVb : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (b + y * Complex.I)) atTop (𝓝 Lb) :=
    intervalIntegral_tendsto_integral hint_b hneg hpos
  -- The rectangle Cauchy–Goursat identity at heights ±T.
  have hrect : ∀ T : ℝ,
      (∫ x in a..b, F (x + (-T) * Complex.I)) - (∫ x in a..b, F (x + T * Complex.I))
        + Complex.I • (∫ y in (-T)..T, F (b + y * Complex.I))
        - Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I)) = 0 := by
    intro T
    have H := integral_boundary_rect_eq_zero_of_differentiableOn F
      (a + (-T) * Complex.I) (b + T * Complex.I) (by
        intro p hp
        rw [Complex.mem_reProdIm] at hp
        have hre : p.re ∈ Set.Icc a b := by
          have h1 := hp.1
          simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
            mul_zero, mul_one, sub_zero, add_zero] at h1
          rwa [Set.uIcc_of_le hab] at h1
        exact (hd p hre).differentiableWithinAt)
    simpa only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, neg_zero, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_neg] using H
  -- Combine: left vertical edge tends to two limits, hence they agree.
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ x in a..b, F (x + (-T) * Complex.I)) - (∫ x in a..b, F (x + T * Complex.I))
        + Complex.I • (∫ y in (-T)..T, F (b + y * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I • Lb)) :=
    (hbot0.sub htop0).add (hVb.const_smul Complex.I)
  have e2 : Tendsto (fun T : ℝ => Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I • Lb)) := by
    refine hcomb.congr' ?_
    filter_upwards with T
    exact sub_eq_zero.mp (hrect T)
  have e1 : Tendsto (fun T : ℝ => Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I))) atTop
      (𝓝 (Complex.I • La)) := hVa.const_smul Complex.I
  have huniq : Complex.I • La = 0 - 0 + Complex.I • Lb := tendsto_nhds_unique e1 e2
  simp only [smul_eq_mul, sub_zero, zero_add] at huniq
  exact mul_left_cancel₀ Complex.I_ne_zero huniq

end RH.FieldWeilLevels.GuinandWeil
end
section
open Complex MeasureTheory
open RH.Thesis RH.FieldWeilLevels.Xi
open RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
open scoped ArithmeticFunction
namespace RH.FieldWeilLevels.Assembly
open RH.Thesis
/-- The Γ-leg of the right-line evaluation: the autocorrelation transform against
the archimedean place's log-derivative on `Re = 1+ε`. -/
noncomputable def archLine (g : ℝ → ℝ) (ε : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((1+ε:ℂ)+(τ:ℂ)*Complex.I)
    * logDeriv Gammaℝ ((1+ε:ℂ)+(τ:ℂ)*Complex.I)

/-- The per-zero contour integral (the object leg C evaluates). -/
noncomputable def perZeroIntegral (g : ℝ → ℝ) (σ : ℝ) (ρ : ℂ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
    * (1 / (((σ:ℂ)+(τ:ℂ)*Complex.I) - ρ) + 1 / ρ)

/-- The line mass `I₀ = ∫τ M_A(σ+iτ)` — the multiplier of the S4′ constant `B`. -/
noncomputable def lineMass (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)

/-- **Definitional bridge**: the driving multiplier IS the zero transform — the
transform of the autocorrelation `A_g` equals `zeroTransform g`. -/
lemma mellinWindow_autocorr_eq (g : ℝ → ℝ) (ρ : ℂ) :
    mellinWindow (autocorr g) ρ = zeroTransform g ρ := rfl

/-- **The autocorrelation of a window is a window at level `x²`** (even, smooth,
supported in `|t| ≤ log x = log(x²)/2`).  Feeds every leg that applies a corpus
lemma proved for `mellinWindow (·)` to the window `autocorr g`.
-/
lemma autocorr_isWindow (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    IsWindow (x ^ 2) (autocorr g) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [sq, Real.log_mul hx0.ne' hx0.ne']; ring
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc
      (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
    intro w hw
    have habs : Real.log x / 2 < |w| := by
      rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · simp only [Set.mem_Icc, not_and_or, not_le] at hw
          rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
    exact hg.support w habs
  have hloc : MeasureTheory.LocallyIntegrable g := hg.smooth.continuous.locallyIntegrable
  have hgS : ContDiff ℝ (⊤ : ℕ∞) g := hg.smooth
  have hconvDiff : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) :=
    HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hgc hloc hgS
  have heq : MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume
      = autocorr g := by
    funext t
    have step1 : (∫ w : ℝ, g w * g (t - w)) = ∫ w : ℝ, g w * g (w - t) := by
      congr 1
      funext w
      have hev : g (t - w) = g (w - t) := by
        rw [show t - w = -(w - t) by ring, hg.even (w - t)]
      rw [hev]
    have step2 : (∫ w : ℝ, g w * g (w - t)) = ∫ w : ℝ, g w * g (w + t) := by
      calc (∫ w : ℝ, g w * g (w - t))
          = ∫ w : ℝ, g (w + t) * g (w + t - t) :=
            (MeasureTheory.integral_add_right_eq_self (fun w => g w * g (w - t)) t).symm
        _ = ∫ w : ℝ, g w * g (w + t) := by
            congr 1; funext w; rw [add_sub_cancel_right, mul_comm]
    show MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t
        = autocorr g t
    rw [MeasureTheory.convolution_mul, step1, step2]
    rfl
  rw [heq] at hconvDiff
  refine ⟨hconvDiff, autocorr_neg g, ?_⟩
  intro w hw
  rw [hlog2] at hw
  have hw' : Real.log x < |w| := by linarith
  exact autocorr_eq_zero_of_window x hx g hg w hw'

section PrivateBricks
open scoped ArithmeticFunction
/-- Digamma's linear growth on the strip `1/4 ≤ Re z ≤ A` — brick B's helper
(`GuinandWeil.digamma_strip_growth`) re-run with the strip's right edge a
parameter; stands on `ArchKernel.digamma_eq_neg_gamma_add_tail_series`. -/
lemma digamma_growth_strip (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ A →
      ‖Complex.digamma z‖ ≤ C * (1 + |z.im|) := by
  classical
  have hS_summable : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (4 : ℝ)
  set S : ℝ := ∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  set C : ℝ := |Real.eulerMascheroniConstant| + (A + 1) * S + S + 1 with hCdef
  have hApos : (0 : ℝ) < A := by linarith
  refine ⟨C, by rw [hCdef]; positivity, ?_⟩
  intro z hz1 hz2
  have hzre_pos : 0 < z.re := by linarith
  have hterm_eq : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹
      = (z - 1) / (((n : ℂ) + 1) * (z + (n : ℂ))) := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by
      have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact norm_pos_iff.mp (by rw [hnorm]; positivity)
    have hzn : (z + (n : ℂ)) ≠ 0 := by
      intro h
      have hre : (z + (n : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    field_simp
    ring
  have hlow : ∀ n : ℕ, ((n : ℝ) + 1 / 4) ≤ ‖z + (n : ℂ)‖ := by
    intro n
    have h := Complex.re_le_norm (z + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hhigh : ‖z - 1‖ ≤ (A + 1) + |z.im| := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
      conv_lhs => rw [← Complex.re_add_im z]
      calc ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖
          ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |z.re| ≤ A := by rw [abs_le]; constructor <;> linarith
    have h3 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ = ‖z + (-1 : ℂ)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by norm_num
    linarith
  have hterm_bound : ∀ n : ℕ,
      ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖
        ≤ ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [hterm_eq n, norm_div, norm_mul]
    have hn1eq : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hzn_pos : (0 : ℝ) < ‖z + (n : ℂ)‖ := lt_of_lt_of_le (by positivity) (hlow n)
    have hAim : (0 : ℝ) < (A + 1) + |z.im| := by
      have := abs_nonneg z.im; linarith
    rw [hn1eq, show ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2)
        = (((A + 1) + |z.im|) * 4) / ((n : ℝ) + 1) ^ 2 from by ring,
      div_le_div_iff₀ (mul_pos (by positivity) hzn_pos) (by positivity)]
    have h3 : ((n : ℝ) + 1) / 4 ≤ (n : ℝ) + 1 / 4 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 4) ≤ ((n : ℝ) + 1) * ‖z + (n : ℂ)‖ :=
      le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left (hlow n) (by positivity))
    have h5 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by nlinarith [h4]
    have h6 : ‖z - 1‖ * ((n : ℝ) + 1) ^ 2 ≤ ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hhigh (by positivity)
    have h7 : ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2
        ≤ ((A + 1) + |z.im|) * (4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)) :=
      mul_le_mul_of_nonneg_left h5 hAim.le
    calc ‖z - 1‖ * ((n : ℝ) + 1) ^ 2
        ≤ ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2 := h6
      _ ≤ ((A + 1) + |z.im|) * (4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)) := h7
      _ = ((A + 1) + |z.im|) * 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by ring
  have hsummable_terms : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm_bound
      (hS_summable.mul_left ((A + 1) + |z.im|))
  have hsum_le : (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
      ≤ ((A + 1) + |z.im|) * S := by
    calc (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
        ≤ ∑' n : ℕ, ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) :=
          hsummable_terms.tsum_le_tsum hterm_bound (hS_summable.mul_left _)
      _ = ((A + 1) + |z.im|) * S := tsum_mul_left
  have hdig_eq := ArchKernel.digamma_eq_neg_gamma_add_tail_series hzre_pos
  rw [hdig_eq]
  have h1 : ‖(-(Real.eulerMascheroniConstant : ℂ))‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ ≤ ((A + 1) + |z.im|) * S :=
    le_trans (norm_tsum_le_tsum_norm hsummable_terms) hsum_le
  have hmul : S * |z.im| ≤ C * |z.im| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg z.im)
    rw [hCdef]
    nlinarith [abs_nonneg Real.eulerMascheroniConstant, hS0, hApos]
  have hfirst : |Real.eulerMascheroniConstant| + (A + 1) * S ≤ C := by
    rw [hCdef]; linarith
  calc ‖(-(Real.eulerMascheroniConstant : ℂ))
        + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖
      ≤ ‖(-(Real.eulerMascheroniConstant : ℂ))‖
        + ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ := norm_add_le _ _
    _ ≤ |Real.eulerMascheroniConstant| + ((A + 1) + |z.im|) * S := by rw [h1]; linarith [h2]
    _ = (|Real.eulerMascheroniConstant| + (A + 1) * S) + S * |z.im| := by ring
    _ ≤ C + C * |z.im| := add_le_add hfirst hmul
    _ = C * (1 + |z.im|) := by ring

/-- Brick B widened: linear growth of `logDeriv Γℝ` on the strip `1/2 ≤ Re ≤ b`
for an arbitrary right edge (`ArchWeld.logDeriv_Gammaℝ` + the widened digamma
strip growth at `z = s/2`). -/
lemma logDeriv_Gammaℝ_growth_wide (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ b →
      ‖logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := digamma_growth_strip (b / 2 + 1) (by linarith)
  have hlogpi_nonneg : 0 ≤ Real.log Real.pi :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine ⟨Real.log Real.pi / 2 + C₀ / 2, by positivity, ?_⟩
  intro σ τ hσ1 hσ2
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = τ := by rw [hsdef]; simp
  have hsre_pos : 0 < s.re := by rw [hsre]; linarith
  have heq := RH.FieldWeilLevels.ArchWeld.logDeriv_Gammaℝ hsre_pos
  have hzre1 : (1 : ℝ) / 4 ≤ (s / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzre2 : (s / 2).re ≤ b / 2 + 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzim : (s / 2).im = τ / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, hsim]
  have hdig := hC₀ (s / 2) hzre1 hzre2
  rw [hzim] at hdig
  have h1 : ‖(-(Real.log Real.pi : ℂ)) / 2‖ = Real.log Real.pi / 2 := by
    rw [show (-(Real.log Real.pi : ℂ)) / 2 = (((-(Real.log Real.pi) / 2 : ℝ)) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    ring
  have h2 : ‖Complex.digamma (s / 2) / 2‖ ≤ (C₀ * (1 + |τ / 2|)) / 2 := by
    rw [norm_div]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hn2]
    exact div_le_div_of_nonneg_right hdig (by norm_num)
  have h3 : |τ / 2| ≤ |τ| := by
    rw [abs_div, show |(2 : ℝ)| = 2 from by norm_num]
    linarith [abs_nonneg τ]
  calc ‖logDeriv Gammaℝ s‖
      = ‖(-(Real.log Real.pi : ℂ)) / 2 + Complex.digamma (s / 2) / 2‖ := by rw [heq]
    _ ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (s / 2) / 2‖ := norm_add_le _ _
    _ ≤ Real.log Real.pi / 2 + (C₀ * (1 + |τ / 2|)) / 2 := by rw [h1]; linarith [h2]
    _ ≤ (Real.log Real.pi / 2 + C₀ / 2) * (1 + |τ|) := by nlinarith [h3, hC₀0, abs_nonneg τ]

/-- The Γℝ-factor commutes with conjugation (Schwarz reflection of the arch
factor): `Γℝ(conj s) = conj (Γℝ s)`, from `Complex.Gamma_conj` and
`Complex.cpow_conj` at the positive-real base `π`. -/
lemma Gammaℝ_conj_comm (s : ℂ) :
    Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  have h2conj : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  congr 1
  · have harg : ((Real.pi : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact fun h => Real.pi_ne_zero h.symm
    have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) harg
    rw [Complex.conj_ofReal] at h
    rw [show -((starRingEnd ℂ) s) / 2 = (starRingEnd ℂ) (-s / 2) from by
      rw [map_div₀, map_neg, h2conj]]
    exact h
  · rw [show ((starRingEnd ℂ) s) / 2 = (starRingEnd ℂ) (s / 2) from by
      rw [map_div₀, h2conj]]
    exact Complex.Gamma_conj (s / 2)

/-- Conjugation symmetry of the Γ-factor's log-derivative on `Re > 0` — the
reflection lifted through the derivative (`HasDerivAt.conj_conj`). -/
lemma logDeriv_Gammaℝ_conj {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (logDeriv Gammaℝ s) := by
  have hdiff : DifferentiableAt ℂ Gammaℝ s :=
    RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ hs
  have hcc := hdiff.hasDerivAt.conj_conj
  have hfun : (starRingEnd ℂ) ∘ Gammaℝ ∘ (starRingEnd ℂ) = Gammaℝ := by
    funext z
    simp only [Function.comp_apply]
    rw [Gammaℝ_conj_comm z, starRingEnd_self_apply]
  rw [hfun] at hcc
  have hderiv_conj : deriv Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv Gammaℝ s) :=
    hcc.deriv
  rw [logDeriv_apply, logDeriv_apply, hderiv_conj, Gammaℝ_conj_comm s, ← map_div₀]

/-- The cosine transform is even in `τ`. -/
lemma cosTransform_even (g : ℝ → ℝ) (τ : ℝ) :
    cosTransform g (-τ) = cosTransform g τ := by
  unfold cosTransform
  congr 1
  funext w
  rw [show -τ * w = -(τ * w) by ring, Real.cos_neg]

/-- Quartic decay of the driving multiplier on any vertical line — the square
shape `zeroTransform = mellinWindow²` (`zeroTransform_sq`) against
`mellinWindow_decay`. -/
lemma zeroTransform_line_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / ((1 + τ ^ 2) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := mellinWindow_decay x hx g hg σ
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  refine ⟨C₀ ^ 2, sq_nonneg _, fun τ => ?_⟩
  rw [zeroTransform_sq x g hg, norm_pow]
  calc ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2
      ≤ (C₀ / (1 + τ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC₀ τ) 2
    _ = C₀ ^ 2 / (1 + τ ^ 2) ^ 2 := by rw [div_pow]

/-- Continuity of the driving multiplier along any vertical line
(`mellinWindow_vert_continuous` at the window `autocorr g`). -/
lemma zeroTransform_line_continuous (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) :
    Continuous (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)) :=
  mellinWindow_vert_continuous (autocorr g) (autocorr_isWindow x hx g hg) σ

/-- The four line pieces of the driver are individually integrable — window
decay² against bounded (poles, comb) or linear-growth (Γ) multipliers. -/
lemma driver_pieces_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg σ
  have hAcont := zeroTransform_line_continuous x hx g hg σ
  have hline : Continuous (fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
  have hre : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I).re = σ := by
    intro τ; simp
  have hsne : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
    intro τ h
    have := hre τ; rw [h, Complex.zero_re] at this; linarith
  have hs1ne : ∀ τ : ℝ, (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) ≠ 0 := by
    intro τ h
    have h2 : ((((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)).re = σ - 1 := by simp
    rw [h, Complex.zero_re] at h2; linarith
  have hnorm_s : ∀ τ : ℝ, σ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ := by
    intro τ
    have h := Complex.abs_re_le_norm ((σ : ℂ) + (τ : ℂ) * Complex.I)
    rwa [hre τ, abs_of_pos (by linarith : (0 : ℝ) < σ)] at h
  have hnorm_s1 : ∀ τ : ℝ, σ - 1 ≤ ‖((σ : ℂ) + (τ : ℂ) * Complex.I) - 1‖ := by
    intro τ
    have h := Complex.abs_re_le_norm (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)
    have h2 : ((((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)).re = σ - 1 := by simp
    rwa [h2, abs_of_pos (by linarith : (0 : ℝ) < σ - 1)] at h
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hmaj : ∀ K : ℝ, Integrable (fun τ : ℝ => K * (1 + τ ^ 2)⁻¹) :=
    fun K => integrable_inv_one_add_sq.const_mul K
  have h1 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * (1 / σ)))
      ((hAcont.mul (Continuous.div continuous_const hline hsne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb1 : ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 1 / σ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnorm_s τ)
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / (1 + τ ^ 2)) * (1 / σ) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb1 (norm_nonneg _) (by positivity)
      _ = C * (1 / σ) * (1 + τ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  have h2 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1))) := by
    refine Integrable.mono' (hmaj (C * (1 / (σ - 1))))
      ((hAcont.mul (Continuous.div continuous_const (hline.sub continuous_const)
        hs1ne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb2 : ‖(1 : ℂ) / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)‖ ≤ 1 / (σ - 1) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnorm_s1 τ)
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖(1 : ℂ) / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)‖
        ≤ (C / (1 + τ ^ 2)) * (1 / (σ - 1)) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb2 (norm_nonneg _) (by positivity)
      _ = C * (1 / (σ - 1)) * (1 + τ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide σ (by linarith)
  have h3 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hp3cont : Continuous (fun τ : ℝ =>
        zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      have hp3eq : (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I))
          = fun τ : ℝ => (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z)
              ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
        funext τ
        rw [zeroTransform_sq x g hg]
      rw [hp3eq]
      refine continuous_iff_continuousAt.mpr fun τ => ?_
      have hFat : ContinuousAt (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z)
          ((fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) τ) :=
        (mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt x hx g hg _
          (by rw [hre τ]; linarith)).continuousAt
      exact ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I)
        hFat hline.continuousAt
    refine Integrable.mono' (hmaj (2 * C * C₁)) hp3cont.aestronglyMeasurable ?_
    filter_upwards with τ
    rw [norm_mul]
    have hgr := hC₁ σ τ (by linarith) le_rfl
    have ht : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have habs : 1 + |τ| ≤ 2 * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / ((1 + τ ^ 2) ^ 2)) * (C₁ * (1 + |τ|)) :=
          mul_le_mul (hC τ) hgr (norm_nonneg _) (by positivity)
      _ ≤ 2 * C * C₁ * (1 + τ ^ 2)⁻¹ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hmulkey : C * C₁ * (1 + |τ|) ≤ C * C₁ * (2 * (1 + τ ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg hC0 hC₁0.le)
          have hinv : 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
              = 2 * C * C₁ * (1 + τ ^ 2) := by
            rw [show 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
                = 2 * C * C₁ * (1 + τ ^ 2) * ((1 + τ ^ 2)⁻¹ * (1 + τ ^ 2)) from by ring,
              inv_mul_cancel₀ ht.ne', mul_one]
          rw [hinv]
          nlinarith [hmulkey]
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-σ : ℝ) := by
    intro n τ
    have hre' : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre']; intro h; linarith), hre']
  have hZsum : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-σ : ℝ)) := by
    have h := comb_summable (σ - 1) (by linarith)
    refine h.congr fun n => ?_
    rw [show (-(1 + (σ - 1)) : ℝ) = -σ by ring]
  set Z : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ : ℝ) with hZdef
  have hnorm_term : ∀ (τ : ℝ) (n : ℕ),
      ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        = Λ n * (n : ℝ) ^ (-σ : ℝ) := by
    intro τ n
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnormcpow n τ]
  have htsum_bd : ∀ τ : ℝ,
      ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ Z := by
    intro τ
    have hsum_norm : Summable (fun n : ℕ =>
        ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖) :=
      hZsum.congr fun n => (hnorm_term τ n).symm
    calc ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ ∑' n : ℕ, ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = Z := by rw [hZdef]; exact tsum_congr (hnorm_term τ)
  have htsum_cont : Continuous (fun τ : ℝ =>
      ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine continuous_tsum (fun n => ?_) hZsum (fun n τ => le_of_eq (hnorm_term τ n))
    rcases eq_or_ne n 0 with hn | hn
    · have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
      subst hn
      simp only [hΛ0, zero_mul]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact continuous_const.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl hncne))
  have h4 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * Z))
      ((hAcont.mul htsum_cont).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ (C / (1 + τ ^ 2)) * Z := by
          have hZ0 : 0 ≤ Z := tsum_nonneg fun n =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          exact mul_le_mul (le_trans (hC τ) (hquart τ)) (htsum_bd τ) (norm_nonneg _)
            (by positivity)
      _ = C * Z * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  exact ⟨h1, h2, h3, h4⟩

/-- The comb's tsum collapses to `primeComb`: the weights fold
(`n^{−(1+ε)}·e^{(1/2+ε)·log n} = n^{−1/2}`) and the window's own support law
(`autocorr_eq_zero_of_window`) truncates the sum at `n ≤ x`. -/
lemma comb_tsum_eq_primeComb (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (_hε : 0 < ε) :
    (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)))
      = ((primeComb x g : ℝ) : ℂ) := by
  have hvanish : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ)
            * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hbig
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hnx : x < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hbig
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hlog : Real.log x < |Real.log n| := by
        have hlt : Real.log x < Real.log n := Real.log_lt_log (by linarith) hnx
        rwa [abs_of_nonneg (Real.log_nonneg hn1)]
      rw [autocorr_eq_zero_of_window x hx g hg _ hlog]
      simp
  rw [tsum_eq_sum hvanish]
  unfold primeComb
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hcpow : (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) = (((n : ℝ) ^ (-(1 + ε) : ℝ) : ℝ) : ℂ) := by
    rw [show -((1 + ε : ℝ) : ℂ) = ((-(1 + ε) : ℝ) : ℂ) by push_cast; ring,
      show (n : ℂ) = (((n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hn0.le]
  have hexp : Real.exp ((1 / 2 + ε) * Real.log n) = (n : ℝ) ^ ((1 / 2 + ε) : ℝ) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hmulr : (n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)
      = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hsqrt : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hreal : Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
        * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
      = Λ n / Real.sqrt n * autocorr g (Real.log n) := by
    rw [show Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
        = Λ n * ((n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
          * autocorr g (Real.log n) from by ring,
      hmulr, hsqrt]
    ring
  calc (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))
      = ((Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)) : ℝ) : ℂ) := by
        rw [hcpow, hexp]
        push_cast
        ring
    _ = ((Λ n / Real.sqrt n * autocorr g (Real.log n) : ℝ) : ℂ) := by rw [hreal]

end PrivateBricks
section LegCBricks
/-- **(D3ρ) the moved-pole line-integral**: for `Re ρ < 1 < σ`,
`∫τ M_g(σ+iτ)·(1/(s−ρ)) = 2π·∫_{Ioi 0} g(u)·e^{(ρ−½)u} du` —
`PoleTerms.pole_lineIntegral_pos`'s Fubini re-run with the pole at `ρ`. -/
lemma pole_lineIntegral_at (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) (ρ : ℂ) (hρ : ρ.re < 1) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ∫ u in Set.Ioi (0:ℝ), (g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)) := by
  classical
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) :=
    mellinWindow_vert_continuous g hg σ
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  -- (D1ρ) the representation 1/(s−ρ) = ∫_{Ioi 0} e^{−(s−ρ)u} du
  have hrep : ∀ τ : ℝ, (1:ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)
      = ∫ u in Set.Ioi (0:ℝ),
          Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)) := by
    intro τ
    have hare : (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)).re < 0 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        mul_one, sub_zero, add_zero]
      linarith
    have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [h, neg_div_neg_eq]
  -- (D2ρ) the inner τ-integral, the pole factor pulled out
  have hinner : ∀ u : ℝ, (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
      * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)) := by
    intro u
    have hpt : ∀ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))
        = Complex.exp (ρ * (u:ℂ)) * (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
            * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))) := by
      intro τ
      rw [show -(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)
            = ρ * (u:ℂ) + (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)) from by ring,
        Complex.exp_add]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      RH.FieldWeilLevels.PoleTerms.inner_tau_integral x hx g hg σ u]
    rw [show Complex.exp (ρ * (u:ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ)
          * Complex.exp (-(u:ℂ) / 2))
        = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ)
          * (Complex.exp (ρ * (u:ℂ)) * Complex.exp (-(u:ℂ) / 2)) from by ring,
      ← Complex.exp_add]
    congr 2
    ring
  -- Fubini domination
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-(σ - ρ.re) * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))‖
          = Real.exp (-(σ - ρ.re) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.add_re,
          Complex.mul_im, Complex.neg_im, Complex.sub_im, Complex.add_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- assemble: rep → pull-in → swap → inner → scale
  simp_rw [show ∀ τ : ℝ, (1:ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)
      = ∫ u in Set.Ioi (0:ℝ),
          Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)) from hrep,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [hinner, mul_assoc]

/-- The per-zero integral splits into the moved-pole half-line and the `1/ρ`
moment: `perZero(ρ) = 2π·∫_{Ioi 0} A_g(u)e^{(ρ−½)u} du + (1/ρ)·lineMass`. -/
lemma perZero_eq_halfline_add_moment (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) (ρ : ℂ) (hρre : ρ.re < 1) :
    perZeroIntegral g (1+ε) ρ
      = ((2 * Real.pi : ℝ) : ℂ)
          * (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)))
        + (1/ρ) * lineMass g (1+ε) := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  have hline : Continuous (fun τ : ℝ => ((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) := by fun_prop
  have hsρne : ∀ τ : ℝ, (((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ ≠ 0 := by
    intro τ h
    have h2 : ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ).re = (1+ε) - ρ.re := by simp
    rw [h, Complex.zero_re] at h2
    linarith
  have hnormρ : ∀ τ : ℝ, (1+ε) - ρ.re ≤ ‖(((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ‖ := by
    intro τ
    have h := Complex.abs_re_le_norm ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ)
    have h2 : ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ).re = (1+ε) - ρ.re := by simp
    rwa [h2, abs_of_pos (by linarith)] at h
  have hI1 : Integrable (fun τ : ℝ => zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))) := by
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul (C * (1/((1+ε) - ρ.re))))
      ((hAcont.mul (Continuous.div continuous_const (hline.sub continuous_const)
        hsρne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb : ‖(1:ℂ) / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)‖ ≤ 1/((1+ε) - ρ.re) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnormρ τ)
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
          * ‖(1:ℂ) / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)‖
        ≤ (C / (1 + τ ^ 2)) * (1/((1+ε) - ρ.re)) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb (norm_nonneg _) (by positivity)
      _ = C * (1/((1+ε) - ρ.re)) * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  have hI2 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ)) := hAint.mul_const (1/ρ)
  have hpt : ∀ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ) + 1/ρ)
      = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ) := fun τ => by ring
  have hpole := pole_lineIntegral_at (x^2) hx2 (autocorr g) hgW (1+ε) hσ1 ρ hρre
  simp only [mellinWindow_autocorr_eq] at hpole
  have hlm : lineMass g (1+ε)
      = ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := rfl
  calc perZeroIntegral g (1+ε) ρ
      = ∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ)) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ) :=
        MeasureTheory.integral_add hI1 hI2
    _ = ((2 * Real.pi : ℝ) : ℂ)
          * (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ)
              * Complex.exp ((ρ - 1/2) * (u:ℂ)))
        + (1/ρ) * lineMass g (1+ε) := by
        rw [hpole, MeasureTheory.integral_mul_const, hlm]
        ring

/-- The two half-lines at `ρ` and `1−ρ` rebuild the full transform:
`∫_{Ioi 0} A e^{(ρ−½)u} + ∫_{Ioi 0} A e^{((1−ρ)−½)u} = zeroTransform g ρ`
(the `u ↦ −u` fold through `autocorr_neg`). -/
lemma halfline_pair (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)))
      + (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)))
      = zeroTransform g ρ := by
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hAcont : Continuous (autocorr g) := hgW.smooth.continuous
  have hAcs : HasCompactSupport (autocorr g) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log (x^2) / 2)) (Real.log (x^2) / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => (Function.mem_support.mp hw) (hgW.support w hlt))
  have hfcont : Continuous (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    (Complex.continuous_ofReal.comp hAcont).mul (Complex.continuous_exp.comp (by fun_prop))
  have hfcs : HasCompactSupport (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    ((hAcs.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero)).mul_right
  have hfint : Integrable (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    hfcont.integrable_of_hasCompactSupport hfcs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hfint.integrableOn hfint.integrableOn
  have hrefl : (∫ w in Set.Iic (0:ℝ), (autocorr g w : ℂ)
        * Complex.exp ((ρ - 1/2) * (w:ℂ)))
      = ∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ)
        * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)) := by
    have h := integral_comp_neg_Iic (0:ℝ)
      (fun u : ℝ => (autocorr g u : ℂ) * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)))
    simp only [neg_zero] at h
    rw [← h]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
    intro w _
    simp only
    rw [show autocorr g (-w) = autocorr g w from autocorr_neg g w]
    congr 2
    push_cast
    ring
  rw [← hrefl, add_comm, hsplit]
  rfl

end LegCBricks
/-- **Arch leg** — `archLine` on `Re = 1+ε` equals the critical-line arch block
`∫_{Ioi 0} ĝ(τ)² k(τ)`.  The line shift `Re = 1+ε → ½`
(`LineShift.lineShift_of_differentiable`), the fold `ℝ → Ioi 0` with the real
part, and the pointwise weld `archKernel = 2 Re logDeriv Γℝ`
(`ArchWeldForm.archIntegral_eq_normSq_logDeriv`, `cosTransform_sq_eq_normSq_mellinWindow`).
-/
lemma archLine_eq_archBlock (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    archLine g ε
      = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ : ℝ):ℂ) := by
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  have hhalf : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
  -- differentiability of the driving function on the closed strip
  have hd : ∀ z : ℂ, z.re ∈ Set.Icc (1/2:ℝ) (1+ε) →
      DifferentiableAt ℂ (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z) z := by
    intro z hz
    exact mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt x hx g hg z
      (lt_of_lt_of_le (by norm_num) (Set.mem_Icc.mp hz).1)
  -- uniform strip decay: window decay² × Γ-growth
  obtain ⟨C₀, hC₀u⟩ := mellinWindow_decay_uniform x hx g hg (1/2) (1+ε)
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide (1+ε) (by linarith)
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀u (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  have hdecF : ∀ σ' ∈ Set.Icc (1/2:ℝ) (1+ε), ∀ τ : ℝ,
      ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
          * logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ (2*C₀^2*C₁) / (1 + τ^2) := by
    intro σ' hσ' τ
    obtain ⟨hσ'l, hσ'r⟩ := Set.mem_Icc.mp hσ'
    have hmw := hC₀u σ' hσ' τ
    have hgr := hC₁ σ' τ hσ'l hσ'r
    have ht : (0:ℝ) < 1 + τ^2 := by positivity
    have habs : 1 + |τ| ≤ 2*(1+τ^2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
            * logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        = ‖mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ ^ 2
            * ‖logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (C₀/(1+τ^2))^2 * (C₁*(1+|τ|)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hmw 2) hgr (norm_nonneg _)
            (by positivity)
      _ ≤ (2*C₀^2*C₁)/(1+τ^2) := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
          have hkey : C₀^2 * (C₁*(1+|τ|)) ≤ C₀^2 * C₁ * (2*(1+τ^2)) := by
            have := mul_le_mul_of_nonneg_left habs (mul_nonneg (sq_nonneg C₀) hC₁0.le)
            nlinarith [this]
          have hkey2 := mul_le_mul_of_nonneg_right hkey ht.le
          nlinarith [hkey2]
  -- the line shift Re = 1/2 ↔ Re = 1+ε
  have hshift : (∫ τ:ℝ, (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) :=
    lineShift_of_differentiable (fun z => (mellinWindow g z)^2 * logDeriv Gammaℝ z)
      (1/2) (1+ε) (by linarith) hd ⟨2*C₀^2*C₁, hdecF⟩
  -- archLine is the right-line integral of the squared window against logDeriv Γℝ
  have harch : archLine g ε
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by
    unfold archLine
    simp only [← hcast]
    congr 1
    funext τ
    rw [zeroTransform_sq x g hg]
  rw [harch, ← hshift]
  -- fold the critical line onto the half-line through the conjugation symmetry
  set H : ℝ → ℂ := fun τ => (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
      * logDeriv Gammaℝ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) with hHdef
  have hline2 : Continuous (fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by fun_prop
  have hHcont : Continuous H := by
    rw [hHdef]
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hFat : ContinuousAt (fun z => (mellinWindow g z)^2 * logDeriv Gammaℝ z)
        ((fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) τ) := by
      refine (hd _ ?_).continuousAt
      have : ((((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = (1/2:ℝ) := by simp
      rw [this]
      exact Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩
    exact ContinuousAt.comp (f := fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      hFat hline2.continuousAt
  have hHbd : ∀ τ : ℝ, ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := by
    intro τ
    simp only [hHdef]
    exact hdecF (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) τ
  have hHint : Integrable H := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := hHbd τ
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  have hHnegcont : Continuous (fun τ : ℝ => H (-τ)) := hHcont.comp continuous_neg
  have hHnegint : Integrable (fun τ : ℝ => H (-τ)) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHnegcont.aestronglyMeasurable ?_
    filter_upwards with τ
    have h := hHbd (-τ)
    rw [show (1 + (-τ)^2 : ℝ) = 1 + τ^2 by ring] at h
    calc ‖H (-τ)‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := h
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  -- the pointwise pairing: H(−τ) + H(τ) = ĝ(τ)²·k(τ), via the conjugation symmetry
  have hHadd : ∀ τ : ℝ, H (-τ) + H τ
      = ((cosTransform g τ^2 * archKernel τ : ℝ):ℂ) := by
    intro τ
    simp only [hHdef]
    rw [hhalf]
    have hzre : (0:ℝ) < ((1/2:ℂ)+(τ:ℂ)*Complex.I).re := by
      simp
    have hzconj := logDeriv_Gammaℝ_conj (s := (1/2:ℂ)+(τ:ℂ)*Complex.I) hzre
    have hconj_pt : (starRingEnd ℂ) ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (1/2:ℂ)+((-τ:ℝ):ℂ)*Complex.I := by
      rw [map_add, map_mul, Complex.conj_I,
        show (starRingEnd ℂ) ((1/2:ℂ)) = (1/2:ℂ) from by
          rw [← hhalf, Complex.conj_ofReal],
        Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj_pt] at hzconj
    rw [mellinWindow_critical x g hg (-τ), mellinWindow_critical x g hg τ,
      cosTransform_even g τ, hzconj]
    rw [show (((cosTransform g τ:ℝ):ℂ))^2
          * (starRingEnd ℂ) (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I))
        + (((cosTransform g τ:ℝ):ℂ))^2 * logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (((cosTransform g τ:ℝ):ℂ))^2 * (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
            + (starRingEnd ℂ) (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I))) from by ring,
      Complex.add_conj, RH.FieldWeilLevels.ArchWeld.archKernel_eq_two_re_logDeriv_Gammaℝ τ]
    push_cast
    ring
  -- assemble: split at 0, reflect the left half, pair, and cast
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hHint.integrableOn hHint.integrableOn
  have hrefl : (∫ τ in Set.Iic (0:ℝ), H τ) = ∫ τ in Set.Ioi (0:ℝ), H (-τ) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y => H (-y))
    simp only [neg_neg, neg_zero] at h
    exact h
  calc (∫ τ:ℝ, H τ)
      = (∫ τ in Set.Iic (0:ℝ), H τ) + ∫ τ in Set.Ioi (0:ℝ), H τ := hsplit.symm
    _ = (∫ τ in Set.Ioi (0:ℝ), H (-τ)) + ∫ τ in Set.Ioi (0:ℝ), H τ := by rw [hrefl]
    _ = ∫ τ in Set.Ioi (0:ℝ), (H (-τ) + H τ) :=
        (MeasureTheory.integral_add hHnegint.integrableOn hHint.integrableOn).symm
    _ = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ^2 * archKernel τ : ℝ):ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hHadd τ)
    _ = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ : ℝ):ℂ) :=
        integral_ofReal

end RH.FieldWeilLevels.Assembly
