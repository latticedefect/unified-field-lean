import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBessel

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem half_square (U : G) : chiK 1 U ^ 2 = 1 + chiK 2 U := by
  rw [← two_halfReTr_mul_chiK_zero, chiK_zero, chiK_two]
  ring

private theorem one_square (U : G) : chiK 2 U ^ 2 = 1 + chiK 2 U + chiK 4 U := by
  have h₄ : chiK 4 U = 2 * YMCentre.Compactified.halfReTr U * chiK 3 U - chiK 2 U :=
    eq_sub_of_add_eq (two_halfReTr_mul_chiK 2 U).symm
  have h₃ : chiK 3 U = 2 * YMCentre.Compactified.halfReTr U * chiK 2 U - chiK 1 U :=
    eq_sub_of_add_eq (two_halfReTr_mul_chiK 1 U).symm
  rw [h₄, h₃, ← two_halfReTr_mul_chiK_zero, chiK_zero, chiK_two]
  ring

theorem centered_corr_bound (k : ℕ) (hk : k = 1 ∨ k = 2) (r : G → ℝ)
    (hr : Continuous r) (hz : (∫ x, r x ∂H) = 0) :
    (∫ z, ∫ w, r z * (r w * chiK k (w⁻¹ * z)^2) ∂H ∂H) ≤ (∫ x, r x ^ 2 ∂H)/3 := by
  have hi (j : ℕ) (z : G) : Integrable (fun w => r w * chiK j (w⁻¹ * z)) H :=
    integrable_sunHaar (hr.mul ((continuous_chiK j).comp (continuous_id.inv.mul continuous_const)))
  have h2 (z : G) : (∫ w, r w * (1 + chiK 2 (w⁻¹ * z)) ∂H) = schurPart 2 r z := by
    simp only [mul_add, mul_one]
    rw [integral_add (integrable_sunHaar hr) (hi 2 z), hz, zero_add]
    rfl
  have h4 (z : G) : (∫ w, r w * (1 + chiK 2 (w⁻¹ * z) + chiK 4 (w⁻¹ * z)) ∂H) =
      schurPart 2 r z + schurPart 4 r z := by
    simp only [mul_add, mul_one]
    erw [integral_add ((integrable_sunHaar hr).add (hi 2 z)) (hi 4 z),
      integral_add (integrable_sunHaar hr) (hi 2 z), hz, zero_add]
    rfl
  simp_rw [integral_const_mul]
  rcases hk with rfl | rfl
  · simp_rw [half_square, h2]
    exact (schur_bessel hr).1
  · simp_rw [one_square, h4, mul_add]
    erw [integral_add (integrable_sunHaar (hr.mul (schurPart_cont 2 hr)))
      (integrable_sunHaar (hr.mul (schurPart_cont 4 hr)))]
    exact (schur_bessel hr).2

/-- Sharp dual square estimate from orthogonality of the two nontrivial
components of the low character squares. -/
theorem B_bound (k : ℕ) (hk : k = 1 ∨ k = 2) (r : G → ℝ)
    (hr : Continuous r) (hz : (∫ x, r x ∂H) = 0) :
    (∫ x, ∫ y, B k r x y ^ 2 ∂H ∂H) ≤ ((k : ℝ) + 1)^2 / 3 * ∫ x, r x ^ 2 ∂H := by
  rw [B_square k r hr]
  exact (mul_le_mul_of_nonneg_left (centered_corr_bound k hk r hr hz)
    (sq_nonneg ((k : ℝ) + 1))).trans (le_of_eq (by ring))

end R35.Triangle
