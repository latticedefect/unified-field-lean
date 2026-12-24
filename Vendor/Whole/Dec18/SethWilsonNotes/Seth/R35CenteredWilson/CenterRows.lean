import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterVacuum

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) (s t : ZMod L)

theorem transfer_pair (v : boundary d β s) (u : boundary d β t) :
    ⟪v, transfer d β s t u⟫ = ⟪(v : Space L), (u : Space L)⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (u : Space L)

theorem transfer_unit : transfer d β s t (unitRow d β t) = unitRow d β s := by
  change (boundary d β s).orthogonalProjectionOnto (unitRow d β s : Space L) = _
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

theorem transfer_mean (u : boundary d β t) :
    ⟪unitRow d β s, transfer d β s t u⟫ = ⟪unitRow d β t, u⟫ :=
  transfer_pair d β s t (unitRow d β s) u

theorem centered_apply (u : boundary d β t) :
    centeredTransfer d β s t u = transfer d β s t u - ⟪unitRow d β t, u⟫ • unitRow d β s := rfl

theorem centered_unit : centeredTransfer d β s t (unitRow d β t) = 0 := by
  rw [centered_apply, transfer_unit, real_inner_self_eq_norm_sq, unitRow_norm, one_pow,
    one_smul, sub_self]

theorem centered_mean (u : boundary d β t) :
    ⟪unitRow d β s, centeredTransfer d β s t u⟫ = 0 := by
  rw [centered_apply, inner_sub_right, transfer_mean, real_inner_smul_right,
    real_inner_self_eq_norm_sq, unitRow_norm, one_pow, mul_one, sub_self]

def meanZero : Submodule ℝ (boundary d β t) := (innerSL ℝ (unitRow d β t)).ker

instance meanZero_complete : CompleteSpace (meanZero d β t) :=
  IsClosed.completeSpace_coe (hs := (innerSL ℝ (unitRow d β t)).isClosed_ker)

/-- Restrict the original physical operator to the kernel of the mean.
The incoming and outgoing spaces have different time labels. -/
def rowTransfer : meanZero d β t →L[ℝ] meanZero d β s :=
  ((transfer d β s t).comp (meanZero d β t).subtypeL).codRestrict (meanZero d β s)
    fun u => (transfer_mean d β s t u.val).trans u.property

theorem row_apply (u : meanZero d β t) :
    (rowTransfer d β s t u).val = centeredTransfer d β s t u.val := by
  have hu : ⟪unitRow d β t, u.val⟫ = 0 := u.property
  rw [centered_apply, hu, zero_smul, sub_zero]
  rfl

def removeConstant (u : boundary d β t) : meanZero d β t :=
  ⟨u - ⟪unitRow d β t, u⟫ • unitRow d β t, by
    change ⟪unitRow d β t, u - ⟪unitRow d β t, u⟫ • unitRow d β t⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, unitRow_norm,
      one_pow, mul_one, sub_self]⟩

theorem remove_le (u : boundary d β t) : ‖removeConstant d β t u‖ ≤ ‖u‖ := by
  change ‖u - ⟪unitRow d β t, u⟫ • unitRow d β t‖ ≤ ‖u‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u, norm_smul, unitRow_norm,
    mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [sq_nonneg ⟪unitRow d β t, u⟫]

theorem row_norm : ‖rowTransfer d β s t‖ = ‖centeredTransfer d β s t‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖(rowTransfer d β s t u).val‖ ≤ _
    rw [row_apply]
    exact (centeredTransfer d β s t).le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have h := (rowTransfer d β s t).le_opNorm (removeConstant d β t u)
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (remove_le d β t u) (norm_nonneg _)))
    change _ ≤ ‖(rowTransfer d β s t (removeConstant d β t u)).val‖
    rw [row_apply]
    simp only [removeConstant, map_sub, map_smul, centered_unit, smul_zero, sub_zero, le_refl]

theorem centered_pair (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, centeredTransfer d β s t (vector β J)⟫ =
      wilsonExpectation 2 L β (fun U => probe (subtractMean β F) U * probe (subtractMean β J) U) := by
  have h := centered_entry d β (subtractMean β F) (subtractMean β J)
  rw [subtract_zero, zero_mul, sub_zero, vector_subtract, vector_subtract, map_sub,
    map_smul, centered_unit, smul_zero, sub_zero, inner_sub_left, real_inner_smul_left,
    centered_mean, mul_zero, sub_zero] at h
  exact h

end R35.Spokes
