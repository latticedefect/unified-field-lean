import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeEndpoint
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterDense

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 200000

open StatementsV3 R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]

def rowMap (d : Fin 4) (β : ℝ) (t : ZMod L) : C(Slice d t, ℝ) →ₗ[ℝ] Space L where
  toFun F := physical d β (probe F)
  map_add' F J := by
    unfold physical state
    rw [← map_add]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, probe, mul_add]
  map_smul' c F := by
    change physical d β (probe (c • F)) = c • physical d β (probe F)
    unfold physical state
    rw [← map_smul]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, probe, mul_left_comm]

theorem vector_dense (d : Fin 4) (β : ℝ) (t : ZMod L) :
    DenseRange (vector β : C(Slice d t, ℝ) → boundary d β t) := by
  intro u
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    Set.mem_preimage, ← Set.range_comp]
  have he : boundary d β t = (LinearMap.range (rowMap d β t)).topologicalClosure := by
    change (Submodule.span ℝ (LinearMap.range (rowMap d β t) : Set (Space L))).topologicalClosure = _
    rw [Submodule.span_eq]
  exact (le_of_eq he) u.property

def unitRow (d : Fin 4) (β : ℝ) (t : ZMod L) : boundary d β t :=
  vector β (1 : C(Slice d t, ℝ))

theorem unitRow_norm (d : Fin 4) (β : ℝ) (t : ZMod L) : ‖unitRow d β t‖ = 1 := by
  rw [unitRow, vector_norm]
  simp [probe, wilsonExpectation_const]

theorem unitRow_same (d : Fin 4) (β : ℝ) (s t : ZMod L) :
    (unitRow d β s : Space L) = (unitRow d β t : Space L) := rfl

def rowMean (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) :=
  wilsonExpectation 2 L β (probe F)

theorem mean_inner (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) :
    ⟪unitRow d β t, vector β F⟫ = rowMean β F := by
  change ⟪physical d β (probe (1 : C(Slice d t, ℝ))), physical d β (probe F)⟫ = _
  rw [physical_entry]
  simp only [rowMean, probe, ContinuousMap.coe_mk, ContinuousMap.one_apply, one_mul]

def subtractMean (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) : C(Slice d t, ℝ) :=
  F - rowMean β F • 1

theorem vector_subtract (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) :
    vector β (subtractMean β F) = vector β F - rowMean β F • unitRow d β t := by
  apply Subtype.ext
  change rowMap d β t (F - rowMean β F • 1) = rowMap d β t F - rowMean β F • rowMap d β t 1
  rw [map_sub, map_smul]

theorem subtract_zero (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) :
    rowMean β (subtractMean β F) = 0 := by
  rw [← mean_inner, vector_subtract, inner_sub_right, real_inner_smul_right, mean_inner,
    real_inner_self_eq_norm_sq, unitRow_norm, one_pow, mul_one, sub_self]

theorem subtract_le (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) :
    ‖vector β (subtractMean β F)‖ ≤ ‖vector β F‖ := by
  rw [vector_subtract]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, mean_inner, norm_smul, unitRow_norm,
    mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [sq_nonneg (rowMean β F)]

/-- The rank-one constant part, between the actual two row spaces. -/
def constantPart (d : Fin 4) (β : ℝ) (s t : ZMod L) :
    boundary d β t →L[ℝ] boundary d β s :=
  (innerSL ℝ (unitRow d β t)).smulRight (unitRow d β s)

def centeredTransfer (d : Fin 4) (β : ℝ) (s t : ZMod L) :
    boundary d β t →L[ℝ] boundary d β s :=
  transfer d β s t - constantPart d β s t

theorem centered_entry (d : Fin 4) (β : ℝ) {s t : ZMod L}
    (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, centeredTransfer d β s t (vector β J)⟫ =
      wilsonExpectation 2 L β (fun U => probe F U * probe J U) - rowMean β F * rowMean β J := by
  rw [centeredTransfer, sub_apply, inner_sub_right, transfer_entry]
  change _ - ⟪vector β F, ⟪unitRow d β t, vector β J⟫ • unitRow d β s⟫ = _
  rw [mean_inner, real_inner_smul_right, real_inner_comm, mean_inner, mul_comm]

end R35.Spokes
