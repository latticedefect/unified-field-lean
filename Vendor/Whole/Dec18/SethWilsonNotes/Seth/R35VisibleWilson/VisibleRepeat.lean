import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleCut

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))

theorem visible_repeat (X : Pair L → ℝ) :
    visible β A (visible β A X) = visible β A X := by
  funext p
  rw [visible, visible_invariant]
  ring

/-- An exchange that is repeated immediately cannot remove more variance. -/
theorem patchLoss_repeat (X : Pair L → ℝ) :
    patchLoss β A (visible β A X) = 0 := by
  simp [patchLoss, visible_invariant, average]

/-- Exchanging the complete source support recovers the signed contrast. -/
theorem visible_diff {F : LatticeConfig 2 L → ℝ} (hF : Supports A F) (p : Pair L) :
    visible β A (diff F) p = contrast β A p * diff F p := by
  rw [visible, diff_odd hF]
  ring

theorem patchLoss_diff {F : LatticeConfig 2 L → ℝ} (hf : Continuous F)
    (hF : Supports A F) (hz : wilsonExpectation 2 L β F = 0) :
    retained β (fun _ : Fin 1 => A) F + patchLoss β A (diff F) =
      wilsonExpectation 2 L β (fun U => F U ^ 2) := by
  have h := visible_square β A (diff_cont hf)
  rw [diff_square β hf hz] at h
  simpa [retained, product, visible_diff β A hF] using h

end R35.Cut
