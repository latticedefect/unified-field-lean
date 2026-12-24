import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.SU2QuaternionLinear
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossDirection

/-! A single reflected staple in a genuine six-factor Wilson tilt. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

namespace R35.Next

def tilt (β : ℝ) (T : Fin 6 → SUN 2) (g : SUN 2) : ℝ :=
  Real.exp (β * ∑ i, halfReTr (g * T i))

theorem continuous_tilt (β : ℝ) (T : Fin 6 → SUN 2) : Continuous (tilt β T) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_halfReTr.comp (continuous_id.mul continuous_const)))

theorem tilt_pos (β : ℝ) (T : Fin 6 → SUN 2) (g : SUN 2) : 0 < tilt β T g :=
  Real.exp_pos _

theorem tilt_loss (β c : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) :
    3 * (∫ g, tilt β T g ∂sunHaar 2) ≤ (4 + 6*|β|) * (3 + 2*(6*|β|)) *
      (∫ g, (halfReTr (g*V) - c)^2 * tilt β T g ∂sunHaar 2) := by
  obtain ⟨r, W, hr, hr6, hs⟩ := sum_sun2_eq_smul_sun2 Finset.univ T
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hr6
  have hw (g : SUN 2) : tilt β T g = plaqWeight (β*r) (g * W) := by
    have he : (∑ i, halfReTr (g * T i)) = r * halfReTr (g * W) := by
      unfold halfReTr
      simp_rw [coe_mul_SUN]
      rw [← Finset.sum_div, sum_re_trace_mul_eq Finset.univ T r W hs g,
        ← coe_mul_SUN, mul_div_assoc]
    rw [tilt, he, plaqWeight, mul_assoc]
  have hz : (∫ g, tilt β T g ∂sunHaar 2) = Zβ (β*r) := by
    simp_rw [hw]
    exact integral_mul_right_eq_self (plaqWeight (β*r)) W
  have hq : (∫ g, (halfReTr (g*V) - c)^2 * tilt β T g ∂sunHaar 2) =
      ∫ U, (halfReTr (U * (W⁻¹ * V)) - c)^2 * plaqWeight (β*r) U ∂sunHaar 2 := by
    rw [← integral_mul_right_eq_self (μ := sunHaar 2)
      (fun U => (halfReTr (U * (W⁻¹ * V)) - c)^2 * plaqWeight (β*r) U) W]
    simp only [hw, mul_assoc _ W, mul_inv_cancel_left]
  have hb : |β*r| ≤ 6*|β| := by
    rw [abs_mul, abs_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right hr6 (abs_nonneg _)
  rw [hz, hq]
  simpa only [one_mul, one_pow, mul_one] using
    (R35.Loss.direction (β*r) 1 c (6*|β|) hb (W⁻¹ * V)).1

end R35.Next
