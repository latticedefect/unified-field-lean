import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaarUniqueness
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction

/-!
# Native Weyl class-function formula on `SU(2)` (`YMCentre/Toy2D/WeylClass.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B3. Proves field (W) `weyl_class` of `OpenSU2CharacterStatements`
(`CharStatements.lean:43`) natively on the pinned `StatementsV3.sunHaar 2`:
`weyl_class_native`.

Route (moments + Weierstrass; no two-dimensional change of variables):
1. `halfReTr_hopf`: `½ Re tr (hopf a η ζ) = cos a · cos η` (`hopfMat_zero_zero`).
2. `hopfIntegral_eq_prod`: Hopf integrals of product integrands `p a · q η` factor.
3. `weyl_pow`: for `x ↦ xⁿ` both sides equal `2 Kₙ / (π (n + 2))`, `Kₙ = ∫₀^π cosⁿ`, from
   `∫₀^{π/2} cosⁿ η sin 2η = 2/(n+2)` (FTC), `∫₀^{2π} cosⁿ = 2 Kₙ` and Mathlib's Wallis
   recursion `integral_cos_pow` (`∫₀^π cosⁿ sin² = Kₙ/(n+2)`), transported to `sunHaar 2` by
   `hopfIntegral_eq_integral_sunHaar` (`HopfHaarUniqueness.lean:186`).
4. `weyl_poly`: linearity over `Polynomial.eval_eq_sum_range`.
5. `weyl_class_native`: Weierstrass (`exists_polynomial_near_of_continuousOn` on `[-1, 1]`) and
   `|halfReTr| ≤ 1`; both sides lie within `ε/2` of the common polynomial value.
Scope: exact `SU(2)` Haar kinematics; no lattice or Yang–Mills content.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory Real
open YMCentre.Compactified (halfReTr hopf hopfMat hopfIntegral hopfMat_zero_zero
  hopfIntegral_eq_integral_sunHaar)

/-- `½ Re tr` in Hopf coordinates: `cos a · cos η`. -/
theorem halfReTr_hopf (a η ζ : ℝ) : halfReTr (hopf a η ζ) = Real.cos a * Real.cos η := by
  rw [halfReTr, YMIRBasin.ConcreteHaar.re_trace]
  change 2 * (hopfMat a η ζ 0 0).re / 2 = _
  rw [hopfMat_zero_zero, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

/-- Hopf integrals of product integrands factor. -/
theorem hopfIntegral_eq_prod {f : SUN 2 → ℝ} {p q : ℝ → ℝ}
    (hfpq : ∀ a η ζ : ℝ, f (hopf a η ζ) = p a * q η) :
    hopfIntegral f = (1 / (2 * π)) * (∫ a in (0 : ℝ)..(2 * π), p a) *
      ∫ η in (0 : ℝ)..(π / 2), q η * Real.sin (2 * η) := by
  have h1 : ∀ a ζ : ℝ, ∫ η in (0 : ℝ)..(π / 2), f (hopf a η ζ) * Real.sin (2 * η) =
      p a * ∫ η in (0 : ℝ)..(π / 2), q η * Real.sin (2 * η) := fun a ζ => by
    simp_rw [hfpq, mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  unfold hopfIntegral
  simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  field_simp
  ring

/-- `∫₀^{π/2} cosⁿ η · sin 2η dη = 2/(n+2)`. -/
theorem integral_cos_pow_mul_sin_two_mul (n : ℕ) :
    ∫ η in (0 : ℝ)..(π / 2), Real.cos η ^ n * Real.sin (2 * η) = 2 / ((n : ℝ) + 2) := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun η => -(2 * Real.cos η ^ (n + 2)) / ((n : ℝ) + 2))
        (Real.cos x ^ n * Real.sin (2 * x)) x := by
    intro x _
    refine ((((Real.hasDerivAt_cos x).fun_pow (n + 2)).const_mul 2).fun_neg.div_const
      ((n : ℝ) + 2)).congr_deriv ?_
    rw [show n + 2 - 1 = n + 1 by omega, Real.sin_two_mul, div_eq_iff hn]
    push_cast
    ring
  have hint : IntervalIntegrable (fun x => Real.cos x ^ n * Real.sin (2 * x)) volume 0 (π / 2) :=
    ((Real.continuous_cos.pow n).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h0 : (0 : ℝ) ^ (n + 2) = 0 := zero_pow (by omega)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.cos_pi_div_two, Real.cos_zero,
    h0, one_pow]
  ring

/-- `∫₀^{2π} cosⁿ = 2 ∫₀^π cosⁿ`. -/
theorem integral_cos_pow_two_pi (n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos x ^ n = 2 * ∫ x in (0 : ℝ)..π, Real.cos x ^ n := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun x => Real.cos x ^ n) volume a b :=
    fun a b => (Real.continuous_cos.pow n).intervalIntegrable a b
  have h2 : ∫ x in π..(2 * π), Real.cos x ^ n = ∫ x in (0 : ℝ)..π, Real.cos x ^ n := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => Real.cos x ^ n) (2 * π)
      (a := 0) (b := π)
    simp only [Real.cos_two_pi_sub, sub_zero, show 2 * π - π = π by ring] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h2, two_mul]

/-- Wallis: `∫₀^π cosⁿ θ sin² θ = (∫₀^π cosⁿ)/(n+2)`. -/
theorem integral_cos_pow_mul_sin_sq (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos θ ^ n * Real.sin θ ^ 2 =
      (∫ θ in (0 : ℝ)..π, Real.cos θ ^ n) / ((n : ℝ) + 2) := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have e : ∀ θ : ℝ, Real.cos θ ^ n * Real.sin θ ^ 2 = Real.cos θ ^ n - Real.cos θ ^ (n + 2) := by
    intro θ; rw [Real.sin_sq, pow_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((Real.continuous_cos.fun_pow n).intervalIntegrable _ _)
    ((Real.continuous_cos.fun_pow (n + 2)).intervalIntegrable _ _), integral_cos_pow,
    Real.sin_pi, Real.sin_zero]
  field_simp
  ring

/-- (W) on monomials: `∫ (½ Re tr U)ⁿ dU = (2/π) ∫₀^π cosⁿ θ sin² θ dθ`. -/
theorem weyl_pow (n : ℕ) :
    ∫ U, halfReTr U ^ n ∂(sunHaar 2) =
      (2 / π) * ∫ θ in (0 : ℝ)..π, Real.cos θ ^ n * Real.sin θ ^ 2 := by
  have h1 : hopfIntegral (fun U => halfReTr U ^ n) = (1 / (2 * π)) *
      (∫ a in (0 : ℝ)..(2 * π), Real.cos a ^ n) *
        ∫ η in (0 : ℝ)..(π / 2), Real.cos η ^ n * Real.sin (2 * η) :=
    hopfIntegral_eq_prod fun a η ζ => by simp only [halfReTr_hopf, mul_pow]
  rw [← hopfIntegral_eq_integral_sunHaar _ (continuous_halfReTr.fun_pow n), h1,
    integral_cos_pow_two_pi, integral_cos_pow_mul_sin_two_mul, integral_cos_pow_mul_sin_sq]
  ring

/-- (W) on polynomials. -/
theorem weyl_poly (p : Polynomial ℝ) :
    ∫ U, p.eval (halfReTr U) ∂(sunHaar 2) =
      (2 / π) * ∫ θ in (0 : ℝ)..π, p.eval (Real.cos θ) * Real.sin θ ^ 2 := by
  have hL : ∫ U, p.eval (halfReTr U) ∂(sunHaar 2) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ U, halfReTr U ^ i ∂(sunHaar 2) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · intro i _
      exact integrable_sunHaar (continuous_const.mul (continuous_halfReTr.pow i))
  have hR : ∫ θ in (0 : ℝ)..π, p.eval (Real.cos θ) * Real.sin θ ^ 2 =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * ∫ θ in (0 : ℝ)..π, Real.cos θ ^ i * Real.sin θ ^ 2 := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    · intro i _
      exact ((continuous_const.mul (Real.continuous_cos.pow i)).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  rw [hL, hR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [weyl_pow]; ring

/-- **Field (W) `weyl_class`, native**: for every continuous `f : ℝ → ℝ`,
`∫ f(½ Re tr U) dU = (2/π) ∫₀^π f(cos θ) sin² θ dθ` on `sunHaar 2`. -/
theorem weyl_class_native (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ U, f (halfReTr U) ∂(sunHaar 2) =
      (2 / π) * ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * Real.sin θ ^ 2 := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn (ε / 2)
    (half_pos hε)
  have hmem : ∀ x : ℝ, |x| ≤ 1 → x ∈ Set.Icc (-1 : ℝ) 1 := fun x hx =>
    Set.mem_Icc.mpr (abs_le.mp hx)
  have hfc : Continuous fun θ : ℝ => f (Real.cos θ) * Real.sin θ ^ 2 :=
    (hf.comp Real.continuous_cos).mul (Real.continuous_sin.pow 2)
  have hpc : Continuous fun θ : ℝ => p.eval (Real.cos θ) * Real.sin θ ^ 2 :=
    (p.continuous.comp Real.continuous_cos).mul (Real.continuous_sin.pow 2)
  have h1 : |∫ U, f (halfReTr U) ∂(sunHaar 2) - ∫ U, p.eval (halfReTr U) ∂(sunHaar 2)| ≤
      ε / 2 := by
    rw [← integral_sub (integrable_sunHaar (f := fun U => f (halfReTr U))
      (hf.comp continuous_halfReTr)) (integrable_sunHaar (f := fun U => p.eval (halfReTr U))
      (p.continuous.comp continuous_halfReTr)), ← Real.norm_eq_abs]
    calc ‖∫ U, (f (halfReTr U) - p.eval (halfReTr U)) ∂(sunHaar 2)‖
        ≤ ε / 2 * (sunHaar 2).real Set.univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun U => by
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (hp _ (hmem _ (abs_halfReTr_le U))).le)
      _ = ε / 2 := by rw [probReal_univ, mul_one]
  have h2 : |(2 / π) * (∫ θ in (0 : ℝ)..π, f (Real.cos θ) * Real.sin θ ^ 2) -
      (2 / π) * ∫ θ in (0 : ℝ)..π, p.eval (Real.cos θ) * Real.sin θ ^ 2| ≤ ε / 2 := by
    have hb : |∫ θ in (0 : ℝ)..π, (f (Real.cos θ) * Real.sin θ ^ 2 -
        p.eval (Real.cos θ) * Real.sin θ ^ 2)| ≤ ∫ θ in (0 : ℝ)..π, ε / 2 * Real.sin θ ^ 2 := by
      refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        ((hfc.sub hpc).abs.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _)
        fun θ _ => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ)), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hp _ (hmem _ (Real.abs_cos_le_one θ))).le (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, Real.sin_pi] at hb
    rw [← mul_sub, ← intervalIntegral.integral_sub (hfc.intervalIntegrable _ _)
      (hpc.intervalIntegrable _ _), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
    calc 2 / π * |∫ θ in (0 : ℝ)..π, (f (Real.cos θ) * Real.sin θ ^ 2 -
          p.eval (Real.cos θ) * Real.sin θ ^ 2)|
        ≤ 2 / π * (ε / 2 * ((0 * Real.cos 0 - 0 * Real.cos π + π - 0) / 2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ε / 2 := by field_simp; ring
  have h3 := weyl_poly p
  rw [Real.dist_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end YMCentre.Toy2D
