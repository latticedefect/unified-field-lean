import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBlocks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.PolyGraph

set_option autoImplicit false
set_option maxHeartbeats 140000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem mean_bound {f : G → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) :
    |∫ x, f x ∂H| ≤ a := by
  have h' (x : G) : ‖f x‖ ≤ a := h x
  have he := norm_integral_le_of_norm_le_const (μ := H) (ae_of_all _ h')
  rw [probReal_univ, mul_one] at he
  exact he

variable {β : ℝ}

theorem projected_energy_bound (hβ : 0 < β) (k : ℕ) (i o : Bool) :
    energy (projected β k i o) ≤ wilsonMode β k ^ 2 * C β ^ 2 := by
  apply (le_abs_self _).trans
  apply mean_bound
  intro W
  apply mean_bound
  intro I
  apply mean_bound
  intro O
  have h := pow_le_pow_left₀ (abs_nonneg _) (coeff_bound hβ k i o W I O) 2
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_pow, sq_abs] using h

/-- Each erased coefficient has finite full polynomial energy. -/
theorem projected_summable (hβ : 0 < β) (s : ℝ) (i o : Bool) :
    Summable (fun k => polyWeight s k * energy (projected β k i o)) := by
  apply (summable_nat_add_iff 3).mp
  simp_rw [polyWeight_high]
  have hw (n : ℕ) : wilsonMode β (n+3) = ((n : ℝ) + 4) * cHat β (n+3) := by
    unfold wilsonMode
    push_cast
    ring
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (polyTailWeights.nonneg n) (energy_nn _)) ?_
    ((wilson_poly_summable hβ).mul_right (C β ^ 2))
  intro n
  rw [← hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left (projected_energy_bound hβ _ i o) (polyTailWeights.nonneg _)

end

end R35.Triangle
