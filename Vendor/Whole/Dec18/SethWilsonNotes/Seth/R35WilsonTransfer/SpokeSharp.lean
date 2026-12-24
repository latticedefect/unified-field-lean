import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeMasks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMargin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchPlacement

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 R35.Cross

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (x : LatticeSite L)

include hL hβ h

/-- The 39/100 estimate before normalization pays exactly for the
40/39 change to the physical law. -/
theorem mask_sharp (P : Patch) {A : Finset V} {d : ℕ}
    (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d) :
    (∑ S ∈ P.masks, ‖maskOp hL hβ h x P S‖) ≤ 2/5 * dst d :=
  (norm_total hL hβ h x P).trans (by linarith only [P.mixed_margin hA ha hd])

/-- The weights can also vary continuously with the exterior configuration. -/
theorem signed_sharp (P : Patch) {A : Finset V} {d : ℕ}
    (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d)
    (w : Finset E → C(Ω, ℝ)) (hw : ∀ S ∈ P.masks, ∀ U, |w S U| ≤ 1) :
    ‖signedOp hL hβ h x P w‖ ≤ 2/5 * dst d := by
  have hc (U : Ω) : |P.signed β x w U| ≤ ∑ S ∈ P.masks, P.mixedCost S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun S hS => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw S hS U)).trans
      (P.correction_le hL hβ h x U hS (z U x))
  exact (adjusted_le hL hβ h x (P.signed β x w) ((abs_nonneg _).trans (hc 1)) hc).trans
    (by linarith only [P.mixed_margin hA ha hd])

theorem placement_sharp (R : Placement) (τ : Placement.Times) (ω : Draw) :
    (∑ S ∈ (R.patch τ ω).masks, ‖maskOp hL hβ h x (R.patch τ ω) S‖) ≤ 2/5 * dst R.d :=
  mask_sharp hL hβ h x _ (R.supported τ ω) R.counts.2.2.2.1 R.counts.2.2.2.2

theorem placement_signed (R : Placement) (τ : Placement.Times) (ω : Draw)
    (w : Finset E → C(Ω, ℝ)) (hw : ∀ S ∈ (R.patch τ ω).masks, ∀ U, |w S U| ≤ 1) :
    ‖signedOp hL hβ h x (R.patch τ ω) w‖ ≤ 2/5 * dst R.d :=
  signed_sharp hL hβ h x _ (R.supported τ ω) R.counts.2.2.2.1 R.counts.2.2.2.2 w hw

theorem all_supports {d : ℕ} (hd : 6 ≤ d) :
    (∑ S ∈ Patch.every.masks, ‖maskOp hL hβ h x Patch.every S‖) ≤ 2/5 * dst d := by
  apply mask_sharp hL hβ h x _ (A := Finset.univ)
  · exact fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · exact le_trans (by decide : (Finset.univ : Finset V).card ≤ 6) hd
  · omega

theorem site_sharp {d : ℕ} (hd : 6 ≤ d) : ‖siteOp hL hβ h x‖ ≤ 2/5 * dst d := by
  rw [site_sum]
  exact (norm_sum_le _ _).trans (all_supports hL hβ h x hd)

end R35.Spokes
