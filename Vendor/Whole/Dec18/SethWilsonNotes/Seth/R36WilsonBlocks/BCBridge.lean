import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWeighted

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- Conditional averaging preserves the pairing with any exterior observable. -/
theorem mean_pair (d : Fin 4) (β : ℝ) (A : Finset (Link L)) (J F : C(Ω, ℝ))
    (hj : Supports Aᶜ J) :
    ⟪physical d β J, physical d β F⟫ =
      ⟪physical d β J, physical d β (conditionalMean β A F)⟫ := by
  rw [pairing d β A J F hj, pairing d β A J (conditionalMean β A F) hj, mean_fiber β A F]

/-- A correlation estimate on the two successive averages controls the
first average relative to the original vector. -/
theorem bridge_corr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (f u v : E)
    (hu : ⟪f, u⟫ = ‖u‖ ^ 2) (hv : ⟪u, v⟫ = ‖v‖ ^ 2)
    (hf : ⟪f, u⟫ = ⟪f, v⟫) (hb : ⟪u, v⟫ ≤ c * ‖u‖ * ‖v‖) :
    ‖u‖ ≤ c * ‖f‖ := by
  have hv' : ‖v‖ ≤ c * ‖u‖ := by
    rcases (norm_nonneg v).eq_or_lt with hz | hp
    · rw [← hz]
      exact mul_nonneg hc (norm_nonneg _)
    refine le_of_mul_le_mul_right ?_ hp
    rw [← sq, ← hv]
    exact hb
  rcases (norm_nonneg u).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hc (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ hp
  calc
    ‖u‖ * ‖u‖ = ⟪f, v⟫ := by rw [← sq, ← hu, hf]
    _ ≤ ‖f‖ * ‖v‖ := real_inner_le_norm f v
    _ ≤ ‖f‖ * (c * ‖u‖) := mul_le_mul_of_nonneg_left hv' (norm_nonneg f)
    _ = c * ‖f‖ * ‖u‖ := by ring

end R35.Block
