import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCEnergy

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace R35.Block

theorem weighted_cycle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 8 ≤ n) (u : Fin n → E) (w : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i j, i ≠ j → ¬ Apart i j →
      2 * c * (w i ^ 2 + w j ^ 2 - w i * w j) ≤ w i * w j)
    (hf : ∀ i j, Apart i j → 0 ≤ ⟪u i, u j⟫)
    (hx : ∀ i j, i ≠ j → ¬ Apart i j → -c * ‖u i‖ * ‖u j‖ ≤ ⟪u i, u j⟫) :
    ‖∑ i, w i • u i‖ ^ 2 ≤ 2 * ⟪∑ i, u i, ∑ i, (w i)^2 • u i⟫ := by
  let b (i j : Fin n) := (w i ^ 2 + w j ^ 2 - w i * w j) * ⟪u i, u j⟫
  have hq (i j : Fin n) : 0 ≤ w i ^ 2 + w j ^ 2 - w i * w j := by
    linarith only [sq_nonneg (w i - w j), mul_nonneg (hw i) (hw j)]
  have hd (i : Fin n) : b i i = (w i * ‖u i‖)^2 := by
    unfold b
    rw [real_inner_self_eq_norm_sq]
    ring
  have hp (i j : Fin n) (hij : i ≠ j) (ha : ¬ Apart i j) :
      -(1 / 2 : ℝ) * ((w i * ‖u i‖)^2 + (w j * ‖u j‖)^2) ≤ 2 * b i j := by
    have h₁ := mul_le_mul_of_nonneg_left (hx i j hij ha) (hq i j)
    have h₂ := mul_le_mul (le_refl (‖u i‖ * ‖u j‖)) (hr i j hij ha)
      (mul_nonneg (mul_nonneg (by norm_num) hc) (hq i j))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    unfold b
    linarith only [h₁, h₂, sq_nonneg (w i * ‖u i‖ - w j * ‖u j‖)]
  have hb : 0 ≤ ∑ i, ∑ j, b i j := by
    have hs := cycle_lower hn (fun i => (w i * ‖u i‖)^2) b (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun _ => sq_nonneg _) hd (fun i j ha => mul_nonneg (hq i j) (hf i j ha)) hp
    norm_num at hs
    exact hs
  have he : (∑ i, ∑ j, b i j) =
      ⟪∑ i, (w i)^2 • u i, ∑ i, u i⟫ + ⟪∑ i, u i, ∑ i, (w i)^2 • u i⟫ -
      ⟪∑ i, w i • u i, ∑ i, w i • u i⟫ := by
    simp only [sum_inner]
    simp only [inner_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [b, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he, real_inner_comm (∑ i, u i) (∑ i, (w i)^2 • u i), ← two_mul,
    real_inner_self_eq_norm_sq] at hb
  exact sub_nonneg.mp hb

end R35.Block
