import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBlocks

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem D_eigen (β : ℝ) (k : ℕ) (Q : G) :
    (∫ x, D β x * chiK k (x * Q) ∂H) = cHat β k * chiK k Q := by
  simp only [D, div_mul_eq_mul_div, integral_div, step_eigen openSU2CharacterStatements,
    kappa_eq_cHat openSU2CharacterStatements]
  have hz := (Zβ_pos β).ne'
  field_simp

private theorem chi_inverse (k : ℕ) (x : G) : chiK k x⁻¹ = chiK k x := by
  unfold chiK
  rw [halfReTr_inv]

private theorem D_eigen_right (β : ℝ) (k : ℕ) (Q : G) :
    (∫ x, D β x * chiK k (Q * x⁻¹) ∂H) = cHat β k * chiK k Q := by
  have h (x : G) : chiK k (Q * x⁻¹) = chiK k (x * Q⁻¹) := by
    rw [← chi_inverse k (Q * x⁻¹), mul_inv_rev, inv_inv]
  simp_rw [h, D_eigen, chi_inverse]

def cornerMode (β : ℝ) (k : ℕ) : ℝ := wilsonMode β k * cHat β k ^ 2

/-- The two remaining edge integrations give exactly two extra Wilson factors. -/
theorem projected_corner (β : ℝ) (k : ℕ) (W I O : G) :
    projected β k false false W I O = cornerMode β k * chiK k W := by
  have h (x y : G) :
      D β x * D β y * (wilsonMode β k * chiK k (x * W * y⁻¹)) =
      (D β x * wilsonMode β k) * (D β y * chiK k (x * W * y⁻¹)) := by ring
  have g (x : G) :
      D β x * wilsonMode β k * (cHat β k * chiK k (x * W)) =
      (wilsonMode β k * cHat β k) * (D β x * chiK k (x * W)) := by ring
  simp only [projected, coeff, wing, Bool.false_eq_true, if_false, mul_one, phi, h,
    integral_const_mul, D_eigen_right, g, D_eigen]
  unfold cornerMode
  ring

theorem corner_energy (β : ℝ) (k : ℕ) :
    energy (projected β k false false) = cornerMode β k ^ 2 := by
  simp only [energy, projected_corner, integral_const, probReal_univ, one_smul, mul_pow,
    sq (chiK k _), integral_const_mul, char_orthonormal openSU2CharacterStatements,
    if_true, mul_one]

theorem corner_mass (β : ℝ) {k : ℕ} (hk : k ≠ 0) :
    (mass β k).a = cornerMode β k ^ 2 := by simp only [mass, if_neg hk, corner_energy]

end

end R35.Triangle
