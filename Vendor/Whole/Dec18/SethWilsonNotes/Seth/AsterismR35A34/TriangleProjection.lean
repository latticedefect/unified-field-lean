import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleKernel

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem normalized_K (β : ℝ) : (∫ z, K β z ∂H) = 1 := by
  have he (x : G) : (∫ z, D β (z⁻¹ * x) ∂H) = 1 := by
    rw [integral_inv_eq_self (fun z => D β (z * x)) H,
      integral_mul_right_eq_self (μ := H) (D β) x, normalized_D]
  unfold K
  rw [swap_H]
  · simp_rw [integral_const_mul, he, mul_one]
    exact normalized_D β
  · exact ((continuous_D β).comp continuous_snd).mul
      ((continuous_D β).comp (continuous_fst.inv.mul continuous_snd))

theorem erase_in (β : ℝ) (k : ℕ) (o : Bool) (W I O : G) :
    (∫ t, projected β k true o W t O ∂H) = projected β k false o W I O := by
  unfold projected coeff
  rw [swap_H]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [swap_H]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [integral_mul_const, integral_const_mul]
      simp only [wing, if_true, Bool.false_eq_true, if_false,
        integral_mul_right_eq_self (μ := H) (K β), normalized_K, mul_one]
    · exact continuous_sample β (continuous_phi β k) true o continuous_const continuous_snd
        continuous_const continuous_fst continuous_const
  · apply continuous_H
    exact continuous_sample β (continuous_phi β k) true o continuous_fst.snd continuous_snd
      continuous_const continuous_fst.fst continuous_const

theorem erase_out (β : ℝ) (k : ℕ) (i : Bool) (W I O : G) :
    (∫ t, projected β k i true W I t ∂H) = projected β k i false W I O := by
  unfold projected coeff
  rw [swap_H]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [swap_H]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [integral_const_mul]
      simp only [wing, if_true, Bool.false_eq_true, if_false,
        integral_mul_right_eq_self (μ := H) (K β), normalized_K, mul_one]
    · exact continuous_sample β (continuous_phi β k) i true continuous_const continuous_snd
        continuous_const continuous_const continuous_fst
  · apply continuous_H
    exact continuous_sample β (continuous_phi β k) i true continuous_fst.snd continuous_snd
      continuous_const continuous_const continuous_fst.fst

theorem projected_zero {β : ℝ} (hβ : 0 < β) (W I O : G) :
    projected β 0 false false W I O = 1 := by
  simp [projected, coeff, wing, phi, wilsonMode, cHat_zero hβ, chiK_zero,
    integral_const_mul, normalized_D]

theorem F_zero_mean {β : ℝ} (hβ : 0 < β) (W : G) :
    (∫ I, ∫ O, F β 0 W I O ∂H ∂H) = 1 := by
  unfold F
  simp_rw [fun I => erase_out β 0 true W I 1]
  rw [erase_in β 0 false W 1 1, projected_zero hβ]

end

end R35.Triangle
