import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleEnergy

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem D_comm (β : ℝ) (x y : G) : D β (x*y) = D β (y*x) := by
  unfold D
  have h := plaqWeight_conj β x (y * x)
  simp only [← mul_assoc, mul_inv_cancel_right] at h
  rw [h]

theorem integrate_wing (β : ℝ) (I y : G) :
    (∫ u, D β u * D β (u * I * y⁻¹) ∂H) = K β (I * y⁻¹) := by
  rw [← K_inv, K, inv_inv]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [mul_assoc, D_comm β u])

/-- All seven single-copy edges in tree gauge, with vertex 4 fixed and
(0,2) absent. The chord can be the entire density or an individual mode. -/
theorem rooted_coeff (β : ℝ) (f : G → ℝ) (W I O : G) :
    (∫ x, ∫ y, ∫ u, ∫ v,
      D β x * D β y * f (x * W * y⁻¹) *
        (D β u * D β (u * I * y⁻¹)) * (D β v * D β (v * O * x⁻¹)) ∂H ∂H ∂H ∂H) =
      coeff β f true true W I O := by
  unfold coeff
  simp only [integral_const_mul, integral_mul_const, integrate_wing]
  rfl

/-- The four raw readings as integrals in the original vertex coordinates
x=1, y=3, u=0, v=2. Inactive wings are constant factors one. -/
theorem rooted_graph (β : ℝ) (k : ℕ) (i o : Bool) :
    graph β k i o =
      ∫ x, ∫ y, ∫ u, ∫ v,
        K β x * K β y * J β k (x * y⁻¹) *
          (wing β i u * wing β i (u * y⁻¹)) *
          (wing β o v * wing β o (v * x⁻¹)) ∂H ∂H ∂H ∂H := by
  simp only [graph, wingFactor, integral_const_mul, integral_mul_const]

end R35.Triangle
