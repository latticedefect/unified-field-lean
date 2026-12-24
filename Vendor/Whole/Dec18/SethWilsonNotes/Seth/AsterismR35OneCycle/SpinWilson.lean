import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinSupplier
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedWilson

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.ProjectedSpectrum

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {K J : Submodule 𝕜 H} [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
  {N L : ℕ} [NeZero L] {p β : ℝ}
  {A R : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {E F U V : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
  {T : LatticeConfig N L → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}

/-- Finite Wilson moment controlled by the original graph formula at p = 3 or 4.
One measurable matrix family serves the two coefficient arrays. All three
moment estimates in each part follow from the product and mass identities. -/
theorem wilson_spin_le (x : ProjectedSpectrum K J (sGross p))
    (hN : 0 < N) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (D : SpinFamily (latticeHaar N L))
    (a : SpinCoefficients A (fun k => (x.mass k).a))
    (r : SpinCoefficients R (fun k => (x.mass k).off))
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar N L))
    (h : ∀ᵐ z ∂latticeHaar N L, OperatorSplit (T z) (a.magnitude D z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d)
      (r.magnitude D z)) :
    Integrable (fun z => ‖T z‖ ^ p * Real.exp (-wilsonAction N L β z)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun z => ‖T z‖ ^ p) ≤
        (x.readings.mainLp p + x.readings.remOff p) ^ p / wilsonPartitionFunction N L β := by
  have hp3 : 3 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  exact x.wilson_le hN hβ hp
    (a.positiveModes D hp3 (fun k => (x.spectrum.nonneg k).1) x.spectrum.corner_series.summable)
    (r.positiveModes D hp3 (fun k => (x.spectrum.nonneg k).off) x.spectrum.off_series.summable)
    hm h

end R35.ProjectedSpectrum
