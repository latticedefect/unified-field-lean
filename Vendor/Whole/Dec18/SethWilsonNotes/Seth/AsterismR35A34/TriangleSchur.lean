import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCharacter

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- The off-diagonal convolution follows by conjugating the first argument
and applying the native SU(2) Schur junction. -/
private theorem orthogonal_corr (j k : ℕ) (hjk : j ≠ k) (z : G) :
    (∫ t, chiK j t * chiK k (t * z) ∂H) = 0 := by
  let f := fun g t : G => chiK j t * chiK k (g * t * g⁻¹ * z)
  have hi (g : G) : (∫ t, f g t ∂H) = ∫ t, chiK j t * chiK k (t * z) ∂H := by
    rw [← integral_conj_invariant (fun t => chiK j t * chiK k (t * z)) g]
    simp only [f, chiK_conj]
  have hc : Continuous (Function.uncurry f) :=
    ((continuous_chiK j).comp continuous_snd).mul ((continuous_chiK k).comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
  have h : (∫ t, chiK j t * chiK k (t * z) ∂H) = ∫ t, ∫ g, f g t ∂H ∂H := by
    rw [← swap_H hc]
    simp [hi]
  rw [h]
  have he (t : G) : (∫ g, f g t ∂H) =
      chiK j t * chiK k t * (chiK k z / ((k : ℝ) + 1)) := by
    unfold f
    rw [integral_const_mul, schur_junction_native]
    ring
  simp_rw [he]
  rw [integral_mul_const, char_orthonormal openSU2CharacterStatements, if_neg hjk, zero_mul]

private theorem translate_corr (j k : ℕ) (x z : G) :
    (∫ y, chiK j (x⁻¹ * y) * chiK k (z⁻¹ * y) ∂H) =
      ∫ t, chiK j t * chiK k (t * (z⁻¹ * x)) ∂H := by
  rw [← integral_mul_left_eq_self (μ := H)
    (fun y => chiK j (x⁻¹ * y) * chiK k (z⁻¹ * y)) x]
  exact integral_congr_ae (ae_of_all _ fun t => by
    dsimp only
    rw [inv_mul_cancel_left, ← mul_assoc, chi_mul_comm k])

theorem schur_diag (k : ℕ) (x z : G) :
    (∫ y, chiK k (x⁻¹ * y) * chiK k (z⁻¹ * y) ∂H) = chiK k (z⁻¹ * x) / ((k : ℝ)+1) := by
  rw [translate_corr, chi_corr]

theorem schur_off (j k : ℕ) (hjk : j ≠ k) (x z : G) :
    (∫ y, chiK j (x⁻¹ * y) * chiK k (z⁻¹ * y) ∂H) = 0 := by
  rw [translate_corr, orthogonal_corr j k hjk]

end R35.Triangle
