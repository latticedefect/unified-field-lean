import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBound

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D

noncomputable section
namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem double_sum {a : ℕ → ℝ} (ha : Summable a)
    {f : ℕ → G → G → ℝ} {g : G → G → ℝ}
    (hc : ∀ k, Continuous (Function.uncurry (f k)))
    (hb : ∀ k x y, ‖f k x y‖ ≤ a k) (hs : ∀ x y, HasSum (fun k => f k x y) (g x y)) :
    HasSum (fun k => ∫ x, ∫ y, f k x y ∂H ∂H) (∫ x, ∫ y, g x y ∂H ∂H) := by
  refine hasSum_integral_of_dominated_convergence (fun k _ => a k)
    (fun k => (continuous_H (hc k)).aestronglyMeasurable) ?_
    (ae_of_all _ fun _ => ha) (integrable_const _) (ae_of_all _ fun x => ?_)
  · intro k
    apply ae_of_all
    intro x
    have hh := norm_integral_le_of_norm_le_const (μ := H) (ae_of_all _ (hb k x))
    rwa [probReal_univ, mul_one] at hh
  · exact hasSum_integral_of_dominated_convergence (fun k _ => a k)
      (fun k => ((hc k).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun k => ae_of_all _ (hb k x)) (ae_of_all _ fun _ => ha)
      (integrable_const _) (ae_of_all _ (hs x))

variable {β : ℝ}

def majorant (β : ℝ) (k : ℕ) : ℝ := |wilsonMode β k| * C β * ((k : ℝ) + 1)

theorem majorant_summable (hβ : 0 < β) : Summable (majorant β) := by
  apply (summable_nat_add_iff 3).mp
  have hm (n : ℕ) :
      majorant β (n+3) = (((n : ℝ) + 4)^2 * cHat β (n+3)) * C β := by
    rw [majorant, wilsonMode, abs_of_nonneg (mul_nonneg (by positivity) (cHat_pos hβ _).le)]
    push_cast
    ring
  simp_rw [hm]
  exact (wilson_poly_evaluation hβ).1.mul_right _

theorem projected_le_majorant (hβ : 0 < β) (k : ℕ) (i o : Bool) (W I O : G) :
    ‖projected β k i o W I O‖ ≤ majorant β k :=
  (coeff_bound hβ k i o W I O).trans
    (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (C_nonneg β))
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem coeff_hasSum (hβ : 0 < β) (i o : Bool) (W I O : G) :
    HasSum (fun k => projected β k i o W I O) (coeff β (D β) i o W I O) := by
  unfold projected coeff
  apply double_sum (majorant_summable hβ)
  · intro k
    exact continuous_sample β (continuous_phi β k) i o continuous_fst continuous_snd
      continuous_const continuous_const continuous_const
  · intro k x y
    exact (sample_bound hβ k i o W I O x y).trans
      (mul_le_mul_of_nonneg_left (abs_chiK_dimension k _)
        (mul_nonneg (abs_nonneg _) (C_nonneg β)))
  · intro x y
    exact (((wilson_normalized_hasSum hβ (x * W * y⁻¹)).mul_left (D β x * D β y)).mul_right
      (wing β i (I * y⁻¹))).mul_right (wing β o (O * x⁻¹))

/-- All modes of the original normalized density are retained. -/
theorem full_hasSum (hβ : 0 < β) (W I O : G) :
    HasSum (fun k => F β k W I O) (full β W I O) :=
  coeff_hasSum hβ true true W I O

end R35.Triangle
