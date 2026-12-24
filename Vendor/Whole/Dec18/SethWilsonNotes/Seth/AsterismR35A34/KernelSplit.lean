import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelBlocks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OffBlock

set_option autoImplicit false
-- PORT: his lakefile sets this option for every module; this library does not.
set_option maxSynthPendingDepth 3

open MeasureTheory StatementsV3 WithLp

noncomputable section
namespace R35.HaarKernel

/-- Joint norm of the three genuine nonconstant kernels. -/
def offSq (k : K) : ℝ := hsSq (kb k) + hsSq (kc k) + hsSq (kd k)

theorem offSq_nonneg (k : K) : 0 ≤ offSq k :=
  add_nonneg (add_nonneg (hsSq_nonneg _) (hsSq_nonneg _)) (hsSq_nonneg _)

theorem off_le (k : K) :
    ‖B k‖ ^ 2 + ‖C k‖ ^ 2 + ‖D k‖ ^ 2 ≤ Real.sqrt (offSq k) ^ 2 := by
  have h (z : ℝ) (hz : 0 ≤ z) (j : K) (hj : z ≤ Real.sqrt (hsSq j)) :
      z ^ 2 ≤ hsSq j :=
    (pow_le_pow_left₀ hz hj 2).trans_eq (Real.sq_sqrt (hsSq_nonneg j))
  rw [Real.sq_sqrt (offSq_nonneg k)]
  exact add_le_add (add_le_add (h _ (norm_nonneg _) _ (B_le k))
    (h _ (norm_nonneg _) _ (C_le k))) (h _ (norm_nonneg _) _ (D_le k))

theorem action_one (f : L) : action 1 f = lift (mean f) := by
  change embed (image 1 f) = mean f • embed 1
  rw [← map_smul]
  apply congrArg embed
  ext I
  rw [image_eq, mean_eq]
  simp

private theorem B_sub (k j : K) (z : Z) :
    B (k - 1) z = B j z + B (k - j) z := by
  simp only [B, ContinuousLinearMap.comp_apply, action_sub, action_one, mean_inc, map_zero,
    sub_zero, map_sub, add_sub_cancel]

private theorem C_sub (k j : K) (r : ℝ) :
    C (k - 1) r = C j r + C (k - j) r := by
  simp only [C, ContinuousLinearMap.comp_apply, action_sub, action_one, map_sub, center_lift,
    sub_zero, add_sub_cancel]

private theorem D_sub (k j : K) (z : Z) :
    D (k - 1) z = D j z + D (k - j) z := by
  simp only [D, ContinuousLinearMap.comp_apply, action_sub, action_one, map_sub, center_lift,
    sub_zero, add_sub_cancel]

/-- Subtract the vacuum once. Keep the full first corner, take the other
three blocks from j and refill their differences with the kernel k - j. -/
theorem operator_split (k j : K) :
    OperatorSplit (transfer (k - 1)) |∫ I, ∫ O, (k (I,O) - 1) ∂H ∂H|
      (Real.sqrt (hsSq (kb j))) (Real.sqrt (hsSq (kc j))) (Real.sqrt (hsSq (kd j)))
      (Real.sqrt (offSq (k - j))) := by
  refine ⟨A (k - 1), B j, C j, D j, B (k - j), C (k - j), D (k - j), ?_,
    B_le _, C_le _, D_le _, off_le _, ?_⟩
  · simpa only [hsSq_ka, Real.sqrt_sq_eq_abs, ContinuousMap.sub_apply, ContinuousMap.one_apply]
      using A_le (k - 1)
  intro z
  rw [transfer_eq, B_sub k j, C_sub k j, D_sub k j]
  apply WithLp.ofLp_injective 2
  exact Prod.ext (add_assoc (A (k - 1) z.fst) (B j z.snd) (B (k - j) z.snd)).symm
    (add_add_add_comm (C j z.fst) (C (k - j) z.fst) (D j z.snd) (D (k - j) z.snd))

end R35.HaarKernel
