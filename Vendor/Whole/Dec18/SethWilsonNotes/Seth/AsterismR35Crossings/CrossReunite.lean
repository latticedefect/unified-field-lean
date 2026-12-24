import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJointTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossRecombine

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {Ω : Type} [TopologicalSpace Ω] (P : Pattern) (Z : C(Ω × X × Y, E → G))

/-- With unit coefficients, summing over all crossing choices gives the
original tilted graph on every edge, with the vacuum subtracted once. -/
theorem combine_full (β α : ℝ) (U : Ω) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, combine μ ν P Z β α (fun _ => 1) U f x =
      ∫ y, ((∫ g, ∏ e ∈ P.edges, (1 + edge β α P (Z (U,x,y)) g e) ∂vertexHaar) - 1) * f y ∂ν := by
  have h := combine_ae μ ν P Z β α (fun _ => 1) U f
  simp only [one_mul, recombine] at h
  exact h

end R35.Cross
