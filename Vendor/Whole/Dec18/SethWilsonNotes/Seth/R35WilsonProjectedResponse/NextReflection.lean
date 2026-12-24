import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.SU2QuaternionLinear

/-! Haar reflection in the hyperplane perpendicular to a fixed quaternion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open StatementsV3 MeasureTheory YMIRBasin.ConcreteHaar
open YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

namespace R35.Next

def reflect (V S : SUN 2) : SUN 2 := negOne * (V * S⁻¹ * V)

private theorem central (P : SUN 2) : negOne * P = P * negOne := by
  apply Subtype.ext
  rw [coe_negOne_mul, coe_mul_SUN, coe_negOne, mul_neg_one]

private theorem trace_neg (P : SUN 2) : halfReTr (negOne * P) = -halfReTr P := by
  rw [halfReTr, halfReTr, coe_negOne_mul, Matrix.trace_neg, Complex.neg_re, neg_div]

-- The two-orientation calculation from J90's WilsonLoopFusionHeat.mandelstam.
private theorem two_traces (u g : SUN 2) :
    halfReTr (u * g) + halfReTr (u * g⁻¹) = 2 * halfReTr g * halfReTr u := by
  have m : (u * g).1 = u.1 * g.1 := rfl
  have n : (u * g⁻¹).1 = u.1 * star g.1 := rfl
  simp only [halfReTr, m, n]
  rw [coe_sun2_eq_quatMat g]
  simp [quatMat, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.add_re]
  ring

theorem reflect_involutive (V : SUN 2) : Function.Involutive (reflect V) := by
  intro S
  unfold reflect
  rw [mul_inv_rev negOne, ← mul_assoc V (V * S⁻¹ * V)⁻¹, ← mul_assoc negOne,
    ← mul_assoc negOne, central, mul_inv_cancel_right]
  rw [mul_inv_rev (V * S⁻¹) V, mul_inv_cancel_left, mul_inv_rev, inv_inv, inv_mul_cancel_right]

theorem continuous_reflect (V : SUN 2) : Continuous (reflect V) :=
  continuous_const.mul ((continuous_const.mul continuous_id.inv).mul continuous_const)

theorem integral_reflect (V : SUN 2) (f : SUN 2 → ℝ) :
    (∫ S, f (reflect V S) ∂sunHaar 2) = ∫ S, f S ∂sunHaar 2 := by
  calc
    _ = ∫ S, f (negOne * (V * S * V)) ∂sunHaar 2 :=
      integral_inv_eq_self (fun S => f (negOne * (V * S * V))) _
    _ = ∫ S, f (negOne * (S * V)) ∂sunHaar 2 :=
      integral_mul_left_eq_self (fun S => f (negOne * (S * V))) V
    _ = ∫ S, f (negOne * S) ∂sunHaar 2 :=
      integral_mul_right_eq_self (fun S => f (negOne * S)) V
    _ = _ := integral_mul_left_eq_self f negOne

theorem reflect_sign (V S : SUN 2) :
    halfReTr (reflect V S * V⁻¹) = -halfReTr (S * V⁻¹) := by
  rw [reflect, mul_assoc, mul_inv_cancel_right, trace_neg,
    ← halfReTr_inv (S * V⁻¹), mul_inv_rev, inv_inv]

theorem trace_reflect (g V S : SUN 2) :
    halfReTr (g * S) - halfReTr (g * reflect V S) =
      2 * halfReTr (S * V⁻¹) * halfReTr (g * V) := by
  have hs : halfReTr (V⁻¹ * S) = halfReTr (S * V⁻¹) := by
    rw [halfReTr, halfReTr, coe_mul_SUN, coe_mul_SUN, Matrix.trace_mul_comm]
  rw [reflect, ← mul_assoc g negOne, ← central g, mul_assoc negOne, trace_neg, sub_neg_eq_add,
    ← hs, ← two_traces (g * V) (V⁻¹ * S)]
  rw [mul_assoc g V, mul_inv_cancel_left, mul_inv_rev, inv_inv]
  simp only [mul_assoc]

end R35.Next
