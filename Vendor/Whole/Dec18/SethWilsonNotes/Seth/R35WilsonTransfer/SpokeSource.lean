import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeShell
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeHaar

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 R35.Cross

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2

variable {L : ℕ}

/-- Keep the observable on the refilled configuration and the complete
temporal part of the conditional density in the same integral. -/
def source (β : ℝ) (x : LatticeSite L) (F : LatticeConfig 2 L → ℝ)
    (U : LatticeConfig 2 L) (g : V → G) : ℝ :=
  F (refill U x g) * weight β (mixed x) (refill U x g)

theorem continuous_source (β : ℝ) (x : LatticeSite L) {F : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) : Continuous (Function.uncurry (source β x F)) :=
  (hF.mul (continuous_weight β (mixed x))).comp (continuous_refill x)

theorem source_continuous (β : ℝ) (x : LatticeSite L) {F : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) (U : LatticeConfig 2 L) : Continuous (source β x F U) :=
  (continuous_source β x hF).comp (continuous_const.prodMk continuous_id)

theorem source_one_bounds (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (x : LatticeSite L)
    (U : LatticeConfig 2 L) (g : V → G) :
    Real.exp (-(24 * β)) ≤ source β x (fun _ => 1) U g ∧
      source β x (fun _ => 1) U g ≤ 1 := by
  simpa only [source, one_mul] using mixed_bounds hL hβ x (refill U x g)

variable [NeZero L]

theorem three_weights (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) (g : V → G) :
    Real.exp (-wilsonAction 2 L β (refill U x g)) =
      weight β (outside x) U * weight β (mixed x) (refill U x g) *
      weight β (oct.image (incident x)) (refill U x g) := by
  rw [boltzmann_faces, split_weight β _ (spatial_subset x)]
  change weight β (bulk x) _ * _ = _
  rw [split_weight β _ (mixed_subset x)]
  change weight β (outside x) _ * _ * _ = _
  rw [outside_weight]

theorem continuous_average (x : LatticeSite L) {F : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) :
    Continuous (fun U => ∫ g, F (refill U x g) ∂vertexHaar) := by
  have h : Continuous (Function.uncurry (fun (U : LatticeConfig 2 L) (g : V → G) =>
      F (refill U x g))) := hF.comp (continuous_refill x)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := vertexHaar) h isCompact_univ)

end R35.Spokes
