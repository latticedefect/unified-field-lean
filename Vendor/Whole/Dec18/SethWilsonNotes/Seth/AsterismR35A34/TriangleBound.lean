import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleProjection

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def peak (β : ℝ) : ℝ := Real.exp β / Zβ β

def C (β : ℝ) : ℝ := peak β ^ 2 * (1 + peak β ^ 2) ^ 2

theorem C_nonneg (β : ℝ) : 0 ≤ C β := by unfold C; positivity

variable {β : ℝ}

theorem D_bound (hβ : 0 < β) (x : G) : |D β x| ≤ peak β := by
  unfold D peak
  rw [abs_of_pos (div_pos (plaqWeight_pos β x) (Zβ_pos β))]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hβ.le
      ((le_abs_self _).trans (abs_halfReTr_le x)))) (Zβ_pos β).le

private theorem prod_bound {a b u : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u) : |a*b| ≤ u^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem wing_bound (hβ : 0 < β) (i : Bool) (x : G) :
    |wing β i x| ≤ 1 + peak β ^ 2 := by
  cases i
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have he : ∀ y : G, ‖D β y * D β (x⁻¹ * y)‖ ≤ peak β ^ 2 := fun y =>
      prod_bound (D_bound hβ _) (D_bound hβ _)
    have h := norm_integral_le_of_norm_le_const (μ := H) (ae_of_all _ he)
    rw [probReal_univ, mul_one] at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem sample_bound (hβ : 0 < β) (k : ℕ) (i o : Bool) (W I O x y : G) :
    |D β x * D β y * phi β k (x * W * y⁻¹) *
      wing β i (I * y⁻¹) * wing β o (O * x⁻¹)| ≤
        |wilsonMode β k| * C β * |chiK k (x * W * y⁻¹)| := by
  have h := mul_le_mul (prod_bound (D_bound hβ x) (D_bound hβ y))
    (prod_bound (wing_bound hβ i (I * y⁻¹)) (wing_bound hβ o (O * x⁻¹)))
    (abs_nonneg _) (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left h (abs_nonneg (phi β k (x * W * y⁻¹)))
  simp only [phi, abs_mul] at ht
  simp only [phi, abs_mul, C]
  linarith only [ht]

private theorem chi_integral (k : ℕ) (x : G) :
    (∫ y, |chiK k (x * y⁻¹)| ∂H) ≤ 1 := by
  rw [integral_inv_eq_self (fun y => |chiK k (x * y)|) H,
    integral_mul_left_eq_self (μ := H) (fun y => |chiK k y|) x]
  have ha := integrable_sunHaar (continuous_chiK k).abs
  have hb := integrable_sunHaar ((continuous_chiK k).mul (continuous_chiK k))
  have he : ∀ y, 2 * |chiK k y| ≤ chiK k y * chiK k y + 1 := fun y => by
    nlinarith [sq_nonneg (|chiK k y| - 1), sq_abs (chiK k y)]
  have hu := integral_mono (ha.const_mul (2 : ℝ)) (hb.add (integrable_const _)) he
  erw [integral_const_mul, integral_add hb (integrable_const _),
    char_orthonormal openSU2CharacterStatements, if_pos rfl,
    integral_const, probReal_univ, one_smul] at hu
  linarith only [hu]

/-- The integrated character costs one, without an extra dimension factor. -/
theorem coeff_bound (hβ : 0 < β) (k : ℕ) (i o : Bool) (W I O : G) :
    |projected β k i o W I O| ≤ |wilsonMode β k| * C β := by
  let m := |wilsonMode β k| * C β
  have hm : 0 ≤ m := mul_nonneg (abs_nonneg _) (C_nonneg β)
  let f := fun x y => D β x * D β y * phi β k (x * W * y⁻¹) *
    wing β i (I * y⁻¹) * wing β o (O * x⁻¹)
  have hu (x : G) : ‖∫ y, f x y ∂H‖ ≤ m := by
    have hc : Continuous (fun y => m * |chiK k (x * W * y⁻¹)|) :=
      continuous_const.mul ((continuous_chiK k).comp (continuous_const.mul continuous_id.inv)).abs
    refine (norm_integral_le_of_norm_le (integrable_sunHaar hc)
      (ae_of_all _ (fun y => show ‖f x y‖ ≤ _ from sample_bound hβ k i o W I O x y))).trans ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right hm (chi_integral k _)
  have h := norm_integral_le_of_norm_le_const (μ := H) (ae_of_all _ hu)
  rw [probReal_univ, mul_one] at h
  exact h

end

end R35.Triangle
