import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastBridge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutEstimate

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
    {F : LatticeConfig 2 L → ℝ} (hf : Continuous F)

include hf

/-- Retain the local squared contrast in the original pair law. -/
theorem patchLoss_diag :
    average β (jumpDiag β A F) / 2 ≤ patchLoss β A (diff F) := by
  rw [patchLoss_split β A hf]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (jumpCross_nonneg β A hf))
    (by norm_num)

/-- The cost depends on the crossing face count of A alone, even when
F depends on many additional links. -/
theorem jumpDiag_cap {M : ℕ} (hm : (boundary A).card ≤ M) :
    (1 - Real.tanh (2 * |β| * (M : ℝ)) ^ 2) * average β (fun p => jump A F p ^ 2) ≤
      average β (jumpDiag β A F) := by
  let c := Real.tanh (2 * |β| * (M : ℝ))
  have hc : Continuous (fun p => jump A F p ^ 2) := (jump_cont A hf).pow 2
  rw [average, average, ← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono ((average_integrable β hc).const_mul _)
    (average_integrable β (jumpDiag_cont β A hf))
  intro p
  change (1 - c ^ 2) * (Real.exp (exponent β p) * jump A F p ^ 2) ≤
    Real.exp (exponent β p) * ((1 - contrast β A p ^ 2) * jump A F p ^ 2)
  rw [mul_left_comm]
  have hi : contrast β A p ^ 2 ≤ c ^ 2 :=
    sq_le_sq.mpr ((contrast_cap β A p hm).trans (le_abs_self c))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hi 1) (sq_nonneg _)) (Real.exp_pos _).le

/-- In ordinary Wilson expectation the multiplier of the squared change
is one quarter of one minus the squared cap. Average includes a half. -/
theorem patchLoss_jump {M : ℕ} (hm : (boundary A).card ≤ M) :
    (1 - Real.tanh (2 * |β| * (M : ℝ)) ^ 2) / 2 * average β (fun p => jump A F p ^ 2) ≤
      patchLoss β A (diff F) := by
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (jumpDiag_cap β A hf hm)
    (by norm_num : (0:ℝ) ≤ 2)).trans (patchLoss_diag β A hf)

/-- If A contains the source support, both changes coincide. In this
case the diagonal by itself is the entire loss. -/
theorem patchLoss_supported (hF : Supports A F) :
    patchLoss β A (diff F) = average β (jumpDiag β A F) := by
  have hj (p) : jump A F p = diff F p := by
    have h : F (exchange A p).1 = F p.2 := hF _ _ fun _ hi => if_pos hi
    rw [jump, h, diff]
  have hc (p) : returnJump A F p = diff F p := by
    have h : F (exchange A p).2 = F p.1 := hF _ _ fun _ hi => if_pos hi
    rw [returnJump, h, diff]
  rw [patchLoss_split β A hf, ← jumpCross_symm β A hf]
  unfold jumpDiag
  simp only [hj, hc, sq]
  ring

end R35.Cut
