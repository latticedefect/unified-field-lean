import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes
open scoped RealInnerProductSpace

namespace R35.Block

/-- Centering is continuous on the full boundary space. Its values on
continuous probes suffice to control every completed mean-zero row. -/
theorem vacuum_of_continuous {n h : ℕ} [NeZero (n * h)] (d : Fin 4) (β : ℝ)
    (K : Fin n → Submodule ℝ (Space (n * h)))
    (hzero : ∀ F : C(LatticeConfig 2 (n * h), ℝ), wilsonExpectation 2 (n * h) β F = 0 →
      physical d β F ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (t : ZMod (n * h)) : VacuumOn d β K t := by
  intro x
  let N := LinearMap.ker (generator K).toLinearMap
  have hi : Continuous (fun u : boundary d β t => ⟪unitRow d β t, u⟫) :=
    continuous_const.inner continuous_id
  have hr : Continuous (fun u : boundary d β t =>
      u - ⟪unitRow d β t, u⟫ • unitRow d β t) :=
    by
      have hj : Continuous (fun u : boundary d β t => ⟪unitRow d β t, u⟫ • unitRow d β t) :=
        hi.smul (continuous_const (y := unitRow d β t))
      exact continuous_id.sub hj
  have hc : Continuous (fun u : boundary d β t =>
      (u - ⟪unitRow d β t, u⟫ • unitRow d β t).val) :=
    continuous_subtype_val.comp hr
  have hm : (x.val - ⟪unitRow d β t, x.val⟫ • unitRow d β t).val ∈ Nᗮ := by
    apply (vector_dense d β t).induction_on
      (p := fun u => (u - ⟪unitRow d β t, u⟫ • unitRow d β t).val ∈ Nᗮ) x.val
    · exact N.isClosed_orthogonal.preimage hc
    · intro F
      rw [mean_inner, ← vector_subtract]
      exact hzero (probe (subtractMean β F)) (subtract_zero β F)
  have hx : ⟪unitRow d β t, x.val⟫ = 0 := x.property
  rw [hx, zero_smul, sub_zero] at hm
  exact hm

end R35.Block
