import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchBound

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Cross.Patch

local notation "G" => SUN 2

theorem full_pos (β : ℝ) (z : E → G) (g : V → G) : 0 < full.product β ∅ z g := by
  rw [full_product]
  exact Finset.prod_pos fun _ _ => div_pos (plaqWeight_pos _ _) (Zβ_pos _)

theorem full_delta {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) (g : V → G) :
    |full.product β ∅ z g - 1| ≤ 6/5 := by
  have hd (e : E) (_ : e ∈ oct) : |full.edge β z g e| ≤ 3/50 + (3/50)^2 := by
    simp only [edge, full, one_mul]
    apply (density_error hβ (h.trans (by norm_num)) _).trans
    gcongr
  have he : full.product β ∅ z g = ∏ e ∈ oct, (1 + full.edge β z g e) := by
    simp [product, ordinary, full]
  rw [he]
  apply (centered_bound _ _ (by norm_num : (0:ℝ) ≤ 3/50 + (3/50)^2) hd).trans
  rw [show oct.card = 12 by decide]
  norm_num

/-- Identity for a signed source, without replacing its variable temporal
weight by a constant inside the remainder. -/
theorem anchor_eq (β : ℝ) (z : E → G) (q : (V → G) → ℝ) (hq : Continuous q) (c : ℝ) :
    (∫ g, q g * full.product β ∅ z g ∂vertexHaar) = c * (1 + full.kernel β ∅ z) +
      ∫ g, (q g - c) * full.product β ∅ z g ∂vertexHaar := by
  have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
  have hp : Continuous (full.product β ∅ z) := by
    simpa only [Function.comp_def, Function.uncurry] using (full.continuous_product β ∅).comp hc
  have hi : Integrable (fun g => q g * full.product β ∅ z g) vertexHaar :=
    (hq.mul hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (full.product β ∅ z) vertexHaar :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [kernel, if_true, sub_mul]
  rw [integral_sub hi (hj.const_mul c), integral_const_mul]
  ring

theorem anchor_le {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G)
    (q : (V → G) → ℝ) (hq : Continuous q) (c : ℝ) :
    |(∫ g, q g * full.product β ∅ z g ∂vertexHaar) - c| ≤
      |c| / 160 + ∫ g, |q g - c| * full.product β ∅ z g ∂vertexHaar := by
  rw [anchor_eq β z q hq c, add_sub_right_comm, mul_one_add, add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (full_kernel hβ h z) (abs_nonneg _)
  · apply abs_integral_le_integral_abs.trans_eq
    exact integral_congr_ae (ae_of_all _ fun g => by
      simp only [abs_mul, abs_of_pos (full_pos β z g)])

end R35.Cross.Patch
