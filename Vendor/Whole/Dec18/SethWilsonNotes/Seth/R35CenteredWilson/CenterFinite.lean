import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCriterion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCap
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutEstimate
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSlab

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 200000

open StatementsV3 R35.Cut

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L] (β : ℝ) (s t : ZMod L)

/-- One condition on the source marks only. The target marks are arbitrary. -/
theorem retained_test {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      retained β (slab s t) (probe F) ≤
        c ^ 2 * wilsonExpectation 2 L β (fun U => probe F U ^ 2)) :
    ‖rowTransfer 0 β s t‖ ≤ c := by
  apply (row_criterion _ _ _ _ hc).mpr
  intro F J hF hJ
  have hb := Real.sqrt_le_sqrt (hr F hF)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at hb
  exact (weighted_centered β (slab s t) (slab_disjoint s t) (probe F).continuous
    (probe J).continuous (fun i => slab_source s t i F) (fun i => slab_target s t i J)
    hF hJ).trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

/-- Nested exchanges act on the original two replicas. Every cut has one
face layer in each arc. The exponent counts disjoint cuts, not time powers. -/
theorem row_finite : ‖rowTransfer 0 β s t‖ ≤ arcCap β s t := by
  apply retained_test _ _ _ (arcCap_nonneg _ _ _)
  intro F hF
  exact retained_cap β _ (slab_card s t) (probe F).continuous hF

theorem row_strict (hne : s ≠ t) : ‖rowTransfer 0 β s t‖ < 1 :=
  (row_finite β s t).trans_lt (arcCap_lt β hne)

theorem row_zero (hne : s ≠ t) : rowTransfer 0 0 s t = 0 := by
  have hb := row_finite 0 s t
  rw [arcCap_zero hne] at hb
  exact norm_le_zero_iff.mp hb

end R35.Spokes
