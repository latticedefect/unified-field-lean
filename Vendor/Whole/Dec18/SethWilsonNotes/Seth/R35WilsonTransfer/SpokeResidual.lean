import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeRatio

set_option autoImplicit false

open MeasureTheory StatementsV3 R35.Cross

noncomputable section
namespace R35.Spokes

variable {L : ℕ}

def residual (β : ℝ) (x : LatticeSite L) (F : LatticeConfig 2 L → ℝ)
    (U : LatticeConfig 2 L) (c : ℝ) : ℝ :=
  ∫ g, (source β x F U g - c) * Patch.full.product β ∅ (z U x) g ∂vertexHaar

def anchored (β : ℝ) (x : LatticeSite L) (F : LatticeConfig 2 L → ℝ)
    (U : LatticeConfig 2 L) (c : ℝ) : ℝ :=
  c * (1 + Patch.full.kernel β ∅ (z U x)) + residual β x F U c

variable {F : LatticeConfig 2 L → ℝ}

theorem anchor (β : ℝ) (x : LatticeSite L) (hF : Continuous F)
    (U : LatticeConfig 2 L) (c : ℝ) : inner β x F U = anchored β x F U c :=
  Patch.anchor_eq β (z U x) (source β x F U) (source_continuous β x hF U) c

theorem anchor_bound {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (x : LatticeSite L)
    (hF : Continuous F) (U : LatticeConfig 2 L) (c : ℝ) :
    |inner β x F U - c| ≤
      |c| / 160 + ∫ g, |source β x F U g - c| * Patch.full.product β ∅ (z U x) g ∂vertexHaar :=
  Patch.anchor_le hβ h (z U x) (source β x F U) (source_continuous β x hF U) c

variable [NeZero L]

/-- Anchors may depend on the outer configuration. The complete corrected
integral equals the continuous original integrand for each choice. -/
theorem anchored_integral (β : ℝ) (x : LatticeSite L) (hF : Continuous F)
    (c : LatticeConfig 2 L → ℝ) :
    (∫ U, weight β (outside x) U * anchored β x F U (c U) ∂(latticeHaar 2 L)) =
      reduced β x F :=
  integral_congr_ae (ae_of_all _ fun U => congrArg (weight β (outside x) U * ·)
    (anchor β x hF U (c U)).symm)

/-- Signed observables on all links, with both temporal source remainders
retained. In particular no invariance of F under refill is assumed. -/
theorem expectation_anchor (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hF : Continuous F)
    (c d : LatticeConfig 2 L → ℝ) :
    wilsonExpectation 2 L β F =
      (∫ U, weight β (outside x) U * anchored β x F U (c U) ∂(latticeHaar 2 L)) /
      (∫ U, weight β (outside x) U * anchored β x (fun _ => 1) U (d U) ∂(latticeHaar 2 L)) := by
  rw [expectation hL β x hF, anchored_integral β x hF c,
    anchored_integral β x (F := fun _ => 1) continuous_const d]

end R35.Spokes
