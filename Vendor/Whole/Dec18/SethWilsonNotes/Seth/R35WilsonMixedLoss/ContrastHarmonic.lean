import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastKernel

set_option autoImplicit false

open MeasureTheory

noncomputable section
namespace R35.Cut

def harmonic (a b u v : ℝ) : ℝ := 2 * a * u / (a / b + u / v)

/-- The exterior configurations are integrated independently.
The signed mixed term is nonnegative even if d changes sign. -/
theorem harmonic_cross {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (a b d : X → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) :
    0 ≤ ∫ x, ∫ y, harmonic (a x) (b x) (a y) (b y) * (d x * d y) ∂μ ∂μ :=
  (sq_nonneg _).trans (harmonic_floor μ a b d ha hb hd pa pb)

end R35.Cut
