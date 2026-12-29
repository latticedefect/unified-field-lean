import Vendor.Whole.Dec28.TwistedTime.GravitationalEntropy
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `K(½) = Γ(¼)²/(4√π)`

Tom, 2026-12-28: "Prove the radiation's entropy".

Turok and Boyle write the constant of a flat universe with `Γ(¼)` (arXiv:2201.07279, eq. 5 and note 26). `K(½)`, the tree's `ellK`, is the conformal length `∫₀^∞ da/√(1 + a⁴)` of the flat aeon
(`J₀_eq_life`, `J₀_zero`), and with `Γ(½)/√(1 + a⁴) = ∫₀^∞ t^{−1/2} e^{−(1 + a⁴)t} dt` the two integrals exchange (`flat_length`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open Set MeasureTheory RH.TwistedTime
open RH.TwistedTime.IsAeon (life)

/-- **`∫₀^∞ da/√(1 + a⁴) = Γ(¼)²/(4√π)`.** -/
theorem flat_length : ∫ x in Ioi (0 : ℝ), 1 / √(1 + x ^ 4) = Real.Gamma (1 / 4) ^ 2 / (4 * √Real.pi) := by
  have inner : ∀ x ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + x ^ 4) * t)) = √Real.pi * (1 / √(1 + x ^ 4)) := fun x _ => by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_comm]
  have e4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ 4 := fun x => by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have outer : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun x : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + x ^ 4) * t))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + x ^ 4) * t)) = Real.Gamma (1 / 4) / 4 * (Real.exp (-t) * t ^ ((1 / 4 : ℝ) - 1)) := fun t ht => by
    have ht : 0 < t := ht
    have e : (fun x : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + x ^ 4) * t))) = fun x : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) * Real.exp (-t * x ^ (4 : ℝ)) := funext fun x => by
      rw [e4, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    have i := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 4) (s := 0) (b := t) (by norm_num) (by norm_num) ht
    simp only [Real.rpow_zero, one_mul] at i
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_neg_mul_rpow (by norm_num) ht, Real.Gamma_add_one (by norm_num)]
    have p : t ^ ((1 / 2 : ℝ) - 1) * t ^ (-1 / 4 : ℝ) = t ^ ((1 / 4 : ℝ) - 1) := by rw [← Real.rpow_add ht]; norm_num
    linear_combination Real.Gamma (1 / 4) / 4 * Real.exp (-t) * p
  have iG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 / 4 : ℝ) - 1)) (Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have m : AEStronglyMeasurable (Function.uncurry fun x t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + x ^ 4) * t))) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  have int : Integrable (Function.uncurry fun x t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + x ^ 4) * t))) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' m).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (outer t ht).1
    · refine ((iG.const_mul (Real.Gamma (1 / 4) / 4)).congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [← (outer t ht).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry]
      exact (Real.norm_of_nonneg (by positivity)).symm
  have h := integral_integral_swap int
  rw [setIntegral_congr_fun measurableSet_Ioi inner, setIntegral_congr_fun measurableSet_Ioi fun t ht => (outer t ht).2, integral_const_mul, integral_const_mul,
    ← Real.Gamma_eq_integral (by norm_num)] at h
  have hp := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  field_simp at h
  linear_combination h

/-- **`K(½) = Γ(¼)²/(4√π)`.** -/
theorem ellK_eq : ellK = Real.Gamma (1 / 4) ^ 2 / (4 * √Real.pi) := by
  rw [← J₀_zero, J₀_eq_life (by norm_num), neg_zero, life, if_pos two_pos, ← flat_length]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [RH.AeonCurve.clock]
  congr 2; ring

theorem ellK_pos : 0 < ellK := by
  rw [ellK_eq]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  have := Real.pi_pos
  positivity

end RH.RadiationEntropy
