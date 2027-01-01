import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The cusp bridge, part B4 (the twist, first piece): the unitary characters of `ℝ` and of `ℝ_{>0}`

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4, the `spectral` field of OpenAI's
`Atlas.Cusp`, which twists by `‖g‖ ^ (i t)`).

What is proved here, with no hypothesis:
* `exists_eq_exp_of_continuous`: a continuous `χ : ℝ → ℂ` with `χ 0 = 1` and `χ (x + y) = χ x * χ y` is `x ↦ exp (λ x)` for
  one `λ : ℂ`. The proof is the classical one: `∫₀^δ χ ≠ 0` for a small `δ`, so `χ x = (∫ₓ^{x+δ} χ) / ∫₀^δ χ` is differentiable
  with `χ' = λ χ`, and `χ x · exp (−λ x)` has derivative `0`.
* `exists_eq_exp_I_mul`: if moreover `‖χ x‖ = 1`, then `λ = i t` for a real `t`: `χ x = exp (i t x)`.
* `exists_eq_cpow`: every continuous unitary character of `(ℝ_{>0}, ×)` is `a ↦ a ^ (i t)` for one real `t`;
  `cpow_I_mul_unique`: that `t` is unique.

Mathlib (at the repo's pin) has the characters `Real.fourierChar`, `Real.probChar`, `Circle.exp`, but not this classification.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspBridge

open Set Filter Topology intervalIntegral MeasureTheory

/-- A small interval on which the integral of a continuous function with `χ 0 = 1` does not vanish. -/
lemma exists_integral_ne_zero {χ : ℝ → ℂ} (hc : Continuous χ) (h0 : χ 0 = 1) :
    ∃ d : ℝ, 0 < d ∧ (∫ y in (0 : ℝ)..d, χ y) ≠ 0 := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hc 0 (1 / 2) (by norm_num)
  refine ⟨δ / 2, by positivity, fun hI => ?_⟩
  have hle : ‖∫ y in (0 : ℝ)..δ / 2, (χ y - 1)‖ ≤ 1 / 2 * |δ / 2 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [Set.uIoc_of_le (by positivity)] at hy
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; linarith [hy.2]
    have := hδ' y hd
    rw [dist_eq_norm, h0] at this
    exact this.le
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const, hI,
    intervalIntegral.integral_const, zero_sub, norm_neg, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < δ / 2)] at hle
  rw [Complex.real_smul, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < δ / 2)] at hle
  linarith

/-- **Continuous characters of `(ℝ, +)` into `ℂ` are exponentials.** -/
theorem exists_eq_exp_of_continuous {χ : ℝ → ℂ} (hc : Continuous χ) (h0 : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) : ∃ l : ℂ, ∀ x, χ x = Complex.exp (l * x) := by
  obtain ⟨d, hd, hI⟩ := exists_integral_ne_zero hc h0
  set c := ∫ y in (0 : ℝ)..d, χ y with hc_def
  set Gf : ℝ → ℂ := fun u => ∫ y in (0 : ℝ)..u, χ y with hG
  have hGd : ∀ u, HasDerivAt Gf (χ u) u := fun u => (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
  -- `χ x * c = G (x + d) - G x`
  have key : ∀ x, χ x = (Gf (x + d) - Gf x) * c⁻¹ := by
    intro x
    have h1 : (∫ y in (0 : ℝ)..d, χ (x + y)) = χ x * c := by
      simp_rw [hadd x]
      exact intervalIntegral.integral_const_mul _ _
    have h2 : (∫ y in (0 : ℝ)..d, χ (x + y)) = ∫ y in x..x + d, χ y := by
      rw [intervalIntegral.integral_comp_add_left (fun y => χ y) x, add_zero]
    have h3 : Gf (x + d) - Gf x = ∫ y in x..x + d, χ y := by
      simp only [hG]
      exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    rw [h3, ← h2, h1, mul_assoc, mul_inv_cancel₀ hI, mul_one]
  set l := (χ d - 1) * c⁻¹ with hl
  have hχd : ∀ x, HasDerivAt χ (χ x * l) x := by
    intro x
    have hfun : χ = fun x => (Gf (x + d) - Gf x) * c⁻¹ := funext key
    have h := (((hGd (x + d)).comp_add_const x d).sub (hGd x)).mul_const c⁻¹
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => key y)).congr_deriv ?_
    rw [hadd, hl]; ring
  -- `χ x * exp (−l x)` is constant
  set h : ℝ → ℂ := fun x => χ x * Complex.exp (-(l * x)) with hh
  have hhd : ∀ x, HasDerivAt h 0 x := by
    intro x
    have he : HasDerivAt (fun x : ℝ => Complex.exp (-(l * x))) (Complex.exp (-(l * x)) * (-(l * 1))) x := by
      have hlin : HasDerivAt (fun x : ℝ => -(l * (x : ℂ))) (-(l * 1)) x :=
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul l).neg
      exact hlin.cexp
    exact ((hχd x).mul he).congr_deriv (by ring)
  have hconst : ∀ x, h x = h 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hhd y).differentiableAt) (fun y => (hhd y).deriv) x 0
  refine ⟨l, fun x => ?_⟩
  have hx := hconst x
  simp only [hh, h0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hx
  calc χ x = χ x * Complex.exp (-(l * x)) * Complex.exp (l * x) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (l * x) := by rw [hx, one_mul]

/-- **Continuous unitary characters of `(ℝ, +)` are `x ↦ exp (i t x)`, `t` real.** -/
theorem exists_eq_exp_I_mul {χ : ℝ → ℂ} (hc : Continuous χ) (h0 : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ t : ℝ, ∀ x, χ x = Complex.exp (Complex.I * t * x) := by
  obtain ⟨l, hl⟩ := exists_eq_exp_of_continuous hc h0 hadd
  have hre : l.re = 0 := by
    have h1 := hn 1
    rw [hl, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_eq_one_iff _ |>.1 h1
  have hl' : l = Complex.I * (l.im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  exact ⟨l.im, fun x => by rw [hl, ← hl']⟩

lemma cpow_eq_exp_log {a : ℝ} (ha : 0 < a) (w : ℂ) : (a : ℂ) ^ w = Complex.exp (Real.log a * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), Complex.ofReal_log ha.le]

/-- **Continuous unitary characters of `(ℝ_{>0}, ×)` are `a ↦ a ^ (i t)`, `t` real.** -/
theorem exists_eq_cpow {χ : ℝ → ℂ} (hc : ContinuousOn χ (Ioi 0))
    (hmul : ∀ a b, 0 < a → 0 < b → χ (a * b) = χ a * χ b) (hn : ∀ a, 0 < a → ‖χ a‖ = 1) :
    ∃ t : ℝ, ∀ a, 0 < a → χ a = (a : ℂ) ^ (Complex.I * t) := by
  have h1 : χ 1 = 1 := by
    have h := hmul 1 1 one_pos one_pos
    rw [mul_one] at h
    have hne : χ 1 ≠ 0 := by
      intro h'; have := hn 1 one_pos; rw [h', norm_zero] at this; exact zero_ne_one this
    exact (mul_eq_left₀ hne).1 h.symm
  obtain ⟨t, ht⟩ := exists_eq_exp_I_mul (χ := fun x => χ (Real.exp x))
    (hc.comp_continuous Real.continuous_exp fun x => Real.exp_pos x) (by simp [h1])
    (fun x y => by rw [Real.exp_add]; exact hmul _ _ (Real.exp_pos x) (Real.exp_pos y))
    (fun x => hn _ (Real.exp_pos x))
  refine ⟨t, fun a ha => ?_⟩
  have := ht (Real.log a)
  rw [Real.exp_log ha] at this
  rw [this, cpow_eq_exp_log ha]
  ring_nf

/-- The exponent is unique. -/
theorem cpow_I_mul_unique {t t' : ℝ} (h : ∀ a : ℝ, 0 < a → (a : ℂ) ^ (Complex.I * t) = (a : ℂ) ^ (Complex.I * t')) :
    t = t' := by
  have hd := fun x : ℝ => h (Real.exp x) (Real.exp_pos x)
  simp only [cpow_eq_exp_log (Real.exp_pos _), Real.log_exp] at hd
  -- differentiate at `0`: both sides are `exp (i t x)`
  have e1 : HasDerivAt (fun x : ℝ => Complex.exp (x * (Complex.I * t))) (Complex.exp ((0 : ℝ) * (Complex.I * t)) * (1 * (Complex.I * t))) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I * t)).cexp
  have e2 : HasDerivAt (fun x : ℝ => Complex.exp (x * (Complex.I * t'))) (Complex.exp ((0 : ℝ) * (Complex.I * t')) * (1 * (Complex.I * t'))) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I * t')).cexp
  have hfun : (fun x : ℝ => Complex.exp (x * (Complex.I * t))) = fun x : ℝ => Complex.exp (x * (Complex.I * t')) :=
    funext hd
  rw [hfun] at e1
  have := e1.unique e2
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this
  have := congrArg Complex.im this
  simpa using this

end RH.CuspBridge

#print axioms RH.CuspBridge.exists_eq_exp_of_continuous
#print axioms RH.CuspBridge.exists_eq_exp_I_mul
#print axioms RH.CuspBridge.exists_eq_cpow
#print axioms RH.CuspBridge.cpow_I_mul_unique
