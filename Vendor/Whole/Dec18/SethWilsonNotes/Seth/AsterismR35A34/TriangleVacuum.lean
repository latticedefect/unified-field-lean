import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCorner
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGraph

set_option autoImplicit false
set_option maxHeartbeats 140000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem K_eigen (β : ℝ) (k : ℕ) (Q : G) :
    (∫ z, K β z * chiK k (z * Q) ∂H) = cHat β k ^ 2 * chiK k Q := by
  have h (x : G) :
      (∫ z, D β x * D β (z⁻¹ * x) * chiK k (z * Q) ∂H) =
      cHat β k * (D β x * chiK k (x * Q)) := by
    rw [← integral_mul_left_eq_self (μ := H)
      (fun z => D β x * D β (z⁻¹ * x) * chiK k (z * Q)) x]
    have he (z : G) : D β x * D β ((x * z)⁻¹ * x) * chiK k (x * z * Q) =
        D β x * (D β z * chiK k (z * (Q * x))) := by
      rw [mul_inv_rev, mul_assoc z⁻¹, inv_mul_cancel, mul_one, mul_assoc x z,
        chi_mul_comm k x, mul_assoc z Q, mul_assoc]
      simp only [D, plaqWeight_inv]
    simp only [he, integral_const_mul, D_eigen, chi_mul_comm k Q x]
    ring
  unfold K
  simp_rw [← integral_mul_const]
  rw [swap_H]
  · simp_rw [h, integral_const_mul, D_eigen]
    ring
  · exact (((continuous_D β).comp continuous_snd).mul
      ((continuous_D β).comp (continuous_fst.inv.mul continuous_snd))).mul
      ((continuous_chiK k).comp (continuous_fst.mul continuous_const))

def leg (β : ℝ) (z : G) : ℝ := ∫ x, D β x * K β (z * x⁻¹) ∂H

theorem continuous_leg (β : ℝ) : Continuous (leg β) := by
  unfold leg
  apply continuous_H
  exact ((continuous_D β).comp continuous_snd).mul
    ((continuous_K β).comp (continuous_fst.mul continuous_snd.inv))

theorem leg_character (β : ℝ) (k : ℕ) :
    (∫ z, leg β z * chiK k z ∂H) = cHat β k ^ 2 * (aW β k / Zβ β) := by
  have h (x : G) :
      (∫ z, D β x * K β (z * x⁻¹) * chiK k z ∂H) =
      cHat β k ^ 2 * (D β x * chiK k x) := by
    rw [← integral_mul_right_eq_self (μ := H)
      (fun z => D β x * K β (z * x⁻¹) * chiK k z) x]
    simp only [mul_inv_cancel_right, mul_assoc (D β x), integral_const_mul, K_eigen]
    ring
  unfold leg
  simp_rw [← integral_mul_const]
  rw [swap_H]
  · simp_rw [h, integral_const_mul]
    simp only [D, div_mul_eq_mul_div, integral_div, aW]
  · exact (((continuous_D β).comp continuous_snd).mul
      ((continuous_K β).comp (continuous_fst.mul continuous_snd.inv))).mul
      ((continuous_chiK k).comp continuous_fst)

variable {β : ℝ}

def legVariance (β : ℝ) : ℝ := ∫ z, (leg β z - 1)^2 ∂H

theorem legVariance_pos (hβ : 0 < β) : 0 < legVariance β := by
  obtain ⟨z, hz⟩ : ∃ z, leg β z ≠ 1 := by
    by_contra! he
    have hχ := char_orthonormal openSU2CharacterStatements 1 0
    norm_num [chiK_zero] at hχ
    have hi := leg_character β 1
    simp only [he, one_mul, hχ] at hi
    exact (mul_pos (sq_pos_of_pos (cHat_pos hβ 1)) (div_pos (aW_pos hβ 1) (Zβ_pos β))).ne hi
  have hc : Continuous (fun z => (leg β z - 1)^2) :=
    ((continuous_leg β).sub continuous_const).pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := H)
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := z)
    (pow_ne_zero 2 (sub_ne_zero.mpr hz))

theorem projected_vacuum (hβ : 0 < β) (i o : Bool) (W I O : G) :
    projected β 0 i o W I O = (if i then leg β I else 1) * (if o then leg β O else 1) := by
  have h (x y : G) : D β x * D β y * wing β i (I * y⁻¹) * wing β o (O * x⁻¹) =
      (D β y * wing β i (I * y⁻¹)) * (D β x * wing β o (O * x⁻¹)) := by ring
  have he (u : Bool) (Z : G) :
      (∫ x, D β x * wing β u (Z * x⁻¹) ∂H) = if u then leg β Z else 1 := by
    cases u
    · simp [wing, normalized_D]
    · rfl
  simp only [projected, coeff, phi, chiK_zero, wilsonMode, Nat.cast_zero, zero_add, cHat_zero hβ,
    mul_one, h, integral_mul_const, integral_const_mul, he]

/-- The three removed off-corner terms are the same positive variance twice and its square. -/
theorem vacuum_cells (hβ : 0 < β) :
    mass β 0 = ⟨0, legVariance β, legVariance β, legVariance β ^ 2⟩ := by
  have hb (W I O : G) : bCell β 0 W I O = leg β O - 1 := by
    simp [bCell, projected_vacuum hβ]
  have hc (W I O : G) : cCell β 0 W I O = leg β I - 1 := by
    simp [cCell, projected_vacuum hβ]
  have hd (W I O : G) : dCell β 0 W I O = (leg β I - 1) * (leg β O - 1) := by
    simp [dCell, F, hb, projected_vacuum hβ]
    ring
  simp only [mass, if_true, energy, hb, hc, hd, mul_pow, integral_const_mul, integral_mul_const,
    integral_const, probReal_univ, one_smul, legVariance]
  rw [sq (∫ z, (leg β z - 1)^2 ∂H)]

theorem zero_off_pos (hβ : 0 < β) : 0 < (mass β 0).off := by
  have h := legVariance_pos hβ
  rw [vacuum_cells hβ]
  simp only [Quad.off]
  positivity

end

end R35.Triangle
