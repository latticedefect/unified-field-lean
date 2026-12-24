import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSlice

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 YMCentre.Twist.ElectricRP
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]

/-- The closed span of the physical vectors from a single time slice. -/
def boundary (d : Fin 4) (β : ℝ) (t : ZMod L) : Submodule ℝ (Space L) :=
  (Submodule.span ℝ (Set.range (fun F : C(Slice d t, ℝ) =>
    physical d β (probe F)))).topologicalClosure

instance boundary_complete (d : Fin 4) (β : ℝ) (t : ZMod L) :
    CompleteSpace (boundary d β t) :=
  IsClosed.completeSpace_coe (hs := Submodule.isClosed_topologicalClosure _)

def vector (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) : boundary d β t :=
  ⟨physical d β (probe F),
    (Submodule.le_topologicalClosure _) (Submodule.subset_span (Set.mem_range_self F))⟩

theorem vector_norm (β : ℝ) {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) :
    ‖vector β F‖ = Real.sqrt (wilsonExpectation 2 L β (fun U => probe F U ^ 2)) :=
  physical_norm d β _

/-- Compress an ambient operator from the input time t to the output time s. -/
def compress (d : Fin 4) (β : ℝ) (s t : ZMod L) :
    (Space L →L[ℝ] Space L) →+ (boundary d β t →L[ℝ] boundary d β s) where
  toFun T := (boundary d β s).orthogonalProjectionOnto.comp (T.comp (boundary d β t).subtypeL)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_zero (boundary d β s).orthogonalProjectionOnto
  map_add' T R := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (boundary d β s).orthogonalProjectionOnto (T v.val) (R v.val)

theorem compress_le (d : Fin 4) (β : ℝ) (s t : ZMod L) (T : Space L →L[ℝ] Space L) :
    ‖compress d β s t T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact ((boundary d β s).norm_orthogonalProjectionOnto_apply_le (T v.val)).trans
    (T.le_opNorm v.val)

theorem compress_entry (d : Fin 4) (β : ℝ) {s t : ZMod L} (T : Space L →L[ℝ] Space L)
    (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, compress d β s t T (vector β J)⟫ =
      ⟪physical d β (probe F), T (physical d β (probe J))⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (vector β F) (T (physical d β (probe J)))

/-- The full finite-volume two-slice Wilson form as an operator. -/
def transfer (d : Fin 4) (β : ℝ) (s t : ZMod L) :
    boundary d β t →L[ℝ] boundary d β s :=
  compress d β s t (ContinuousLinearMap.id ℝ (Space L))

theorem transfer_entry (d : Fin 4) (β : ℝ) {s t : ZMod L}
    (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, transfer d β s t (vector β J)⟫ =
      wilsonExpectation 2 L β (fun U => probe F U * probe J U) := by
  rw [transfer, compress_entry]
  exact physical_entry d β (probe F) (probe J)

variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
  (d : Fin 4) (x : LatticeSite L) (s t : ZMod L)

/-- The comparison operator on the same Hilbert spaces. Its matrix elements
for s and t away from x d are computed in comparison_entry. -/
def comparison : boundary d β t →L[ℝ] boundary d β s :=
  compress d β s t (ContinuousLinearMap.id ℝ (Space L) -
    siteOp hL hβ h (axisSite (swapTime d) x))

include hL hβ h

theorem transfer_difference :
    transfer d β s t - comparison hL hβ h d x s t =
      compress d β s t (siteOp hL hβ h (axisSite (swapTime d) x)) := by
  rw [transfer, comparison, map_sub, sub_sub_cancel]

theorem comparison_entry (hs : s ≠ x d) (ht : t ≠ x d)
    (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, comparison hL hβ h d x s t (vector β J)⟫ =
      referenceAt d β x (fun U => probe F U * probe J U) := by
  rw [comparison, map_sub, sub_apply, inner_sub_right, compress_entry,
    compress_entry, slice_entry hL hβ h d x hs ht F J, ContinuousLinearMap.id_apply,
    physical_entry, sub_sub_cancel]

theorem difference_le :
    ‖transfer d β s t - comparison hL hβ h d x s t‖ ≤ 1/39 := by
  rw [transfer_difference]
  exact (compress_le _ _ _ _ _).trans (siteOp_norm hL hβ h _)

end R35.Spokes
