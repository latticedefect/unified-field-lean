import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterRows

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) (s t : ZMod L)

/-- Signed maximal correlation at the two actual times. Both norms use
the original partition function at the same coupling and volume. -/
def RowBound (c : ℝ) : Prop :=
  ∀ F : C(Slice d s, ℝ), ∀ J : C(Slice d t, ℝ), rowMean β F = 0 → rowMean β J = 0 →
    |wilsonExpectation 2 L β (fun U => probe F U * probe J U)| ≤ c *
      Real.sqrt (wilsonExpectation 2 L β (fun U => probe F U ^ 2)) *
      Real.sqrt (wilsonExpectation 2 L β (fun U => probe J U ^ 2))

theorem row_criterion {c : ℝ} (hc : 0 ≤ c) :
    ‖rowTransfer d β s t‖ ≤ c ↔ RowBound d β s t c := by
  rw [row_norm]
  constructor
  · intro h F J hF hJ
    have he := centered_entry d β F J
    rw [hF, zero_mul, sub_zero] at he
    rw [← he, ← vector_norm, ← vector_norm]
    apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    rw [mul_comm c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((centeredTransfer d β s t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
  · intro h
    refine norm_on_dense _ _ _ (vector_dense d β t) (vector_dense d β s) c hc ?_
    intro J F
    rw [centered_pair]
    have hu := h (subtractMean β F) (subtractMean β J) (subtract_zero β F) (subtract_zero β J)
    rw [← vector_norm, ← vector_norm] at hu
    exact hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left (subtract_le β F) hc)
      (subtract_le β J) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))

theorem row_le_one : ‖rowTransfer d β s t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖transfer d β s t u.val‖ ≤ _
  exact ((transfer d β s t).le_opNorm u.val).trans_eq
    (congrArg (fun c => c * ‖u.val‖) (transfer_norm d β s t))

end R35.Spokes
