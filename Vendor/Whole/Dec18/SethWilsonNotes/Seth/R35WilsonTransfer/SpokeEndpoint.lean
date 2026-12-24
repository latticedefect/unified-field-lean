import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeBoundary
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSharp

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 YMCentre.Twist.ElectricRP R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]

private theorem unit_norm (d : Fin 4) (β : ℝ) (t : ZMod L) :
    ‖vector β (1 : C(Slice d t, ℝ))‖ = 1 := by
  rw [vector_norm]
  simp [probe, wilsonExpectation_const]

/-- The vacuum saturates the bound for the full two-slice operator. -/
theorem transfer_norm (d : Fin 4) (β : ℝ) (s t : ZMod L) : ‖transfer d β s t‖ = 1 := by
  apply le_antisymm
  · exact (compress_le d β s t _).trans (ContinuousLinearMap.norm_id_le)
  let F := (1 : C(Slice d s, ℝ))
  let J := (1 : C(Slice d t, ℝ))
  have hu : ⟪vector β F, transfer d β s t (vector β J)⟫ = 1 := by
    rw [transfer_entry]
    simp [F, J, probe, wilsonExpectation_const]
  have he := (norm_inner_le_norm (𝕜 := ℝ) (vector β F)
    (transfer d β s t (vector β J))).trans (mul_le_mul_of_nonneg_left
      ((transfer d β s t).le_opNorm (vector β J)) (norm_nonneg _))
  rw [hu, norm_one, unit_norm, unit_norm, one_mul, mul_one] at he
  exact he

variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (d : Fin 4) (x : LatticeSite L) (s t : ZMod L)

def boundaryMask (P : Patch) (S : Finset E) : boundary d β t →L[ℝ] boundary d β s :=
  compress d β s t (maskOp hL hβ h (axisSite (swapTime d) x) P S)

include hL hβ h

theorem boundary_sum :
    transfer d β s t - comparison hL hβ h d x s t =
      ∑ S ∈ Patch.every.masks, boundaryMask hL hβ h d x s t Patch.every S := by
  rw [transfer_difference, site_sum, map_sum]
  rfl

theorem boundary_total {n : ℕ} (hn : 6 ≤ n) :
    (∑ S ∈ Patch.every.masks, ‖boundaryMask hL hβ h d x s t Patch.every S‖) ≤ 2/5 * dst n :=
  (Finset.sum_le_sum (fun _ _ => compress_le _ _ _ _ _)).trans
    (all_supports hL hβ h _ hn)

theorem boundary_placement (R : Placement) (τ : Placement.Times) (ω : Draw) :
    (∑ S ∈ (R.patch τ ω).masks, ‖boundaryMask hL hβ h d x s t (R.patch τ ω) S‖) ≤
      2/5 * dst R.d :=
  (Finset.sum_le_sum (fun _ _ => compress_le _ _ _ _ _)).trans
    (placement_sharp hL hβ h _ R τ ω)

theorem boundary_signed (R : Placement) (τ : Placement.Times) (ω : Draw)
    (w : Finset E → C(LatticeConfig 2 L, ℝ))
    (hw : ∀ S ∈ (R.patch τ ω).masks, ∀ U, |w S U| ≤ 1) :
    ‖compress d β s t (signedOp hL hβ h (axisSite (swapTime d) x) (R.patch τ ω) w)‖ ≤
      2/5 * dst R.d :=
  (compress_le _ _ _ _ _).trans (placement_signed hL hβ h _ R τ ω w hw)

-- PORT: the source is built with `maxSynthPendingDepth = 3` (its lakefile); the instance search here needs it.
set_option maxSynthPendingDepth 3 in
theorem difference_ratio {n : ℕ} (hn : 6 ≤ n) :
    ‖transfer d β s t - comparison hL hβ h d x s t‖ / dst n ≤ 2/5 := by
  rw [div_le_iff₀ (dst_pos hn), boundary_sum]
  exact (norm_sum_le _ _).trans (boundary_total hL hβ h d x s t hn)

/-- Physical axis zero, the slice immediately before and the slice immediately
after x, with the actual Wilson matrix element and original partition function. -/
theorem past_future (F : C(Slice 0 (x 0 - 1), ℝ)) (J : C(Slice 0 (x 0 + 1), ℝ))
    {n : ℕ} (hn : 6 ≤ n) :
    let T := transfer 0 β (x 0 - 1) (x 0 + 1)
    let B := comparison hL hβ h 0 x (x 0 - 1) (x 0 + 1)
    ⟪vector β F, T (vector β J)⟫ = wilsonExpectation 2 L β (fun U => probe F U * probe J U) ∧
    ⟪vector β F, B (vector β J)⟫ = referenceAt 0 β x (fun U => probe F U * probe J U) ∧
    T - B = ∑ S ∈ Patch.every.masks,
      boundaryMask hL hβ h 0 x (x 0 - 1) (x 0 + 1) Patch.every S ∧
    ‖T - B‖ / dst n ≤ 2/5 := by
  have hs := back_coord_ne hL x 0
  have ht : x 0 + 1 ≠ x 0 := by
    intro he
    apply hs
    calc
      _ = x 0 + 1 - 1 := congrArg (· - 1) he.symm
      _ = _ := add_sub_cancel_right _ _
  exact ⟨transfer_entry _ _ F J, comparison_entry hL hβ h _ x _ _ hs ht F J,
    boundary_sum hL hβ h _ x _ _, difference_ratio hL hβ h _ x _ _ hn⟩

end R35.Spokes
