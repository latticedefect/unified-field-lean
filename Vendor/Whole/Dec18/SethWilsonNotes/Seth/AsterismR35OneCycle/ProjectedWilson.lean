import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpectrumInput
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonMainOff

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.ProjectedSpectrum

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {K J : Submodule 𝕜 H} [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
  {N L : ℕ} [NeZero L] {p β : ℝ} {a r : LatticeConfig N L → ℝ}
  {E F U V : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
  {T : LatticeConfig N L → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}

/-- Wilson estimate for a Haar decomposition at the same p. The graph
entries are computed from projections of x, with all spin masses. -/
theorem wilson_le (x : ProjectedSpectrum K J (sGross p))
    (hN : 0 < N) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (ha : PositiveModes (latticeHaar N L) p (sGross p) (fun k => (x.mass k).a) a)
    (hr : PositiveModes (latticeHaar N L) p (sGross p) (fun k => (x.mass k).off) r)
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar N L))
    (h : ∀ᵐ z ∂latticeHaar N L, OperatorSplit (T z) (a z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d) (r z)) :
    Integrable (fun z => ‖T z‖ ^ p * Real.exp (-wilsonAction N L β z)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun z => ‖T z‖ ^ p) ≤
        (x.readings.mainLp p + x.readings.remOff p) ^ p / wilsonPartitionFunction N L β := by
  apply wilson_mainOff_le hN hβ hp (x.spectrum.cornerInput ha) (x.spectrum.offInput hr) hm
  rw [x.spectrum.q0_eq]
  exact h

/-- At every β, retain the partition-function factor from Hölder by
using the same decomposition at fourth order. -/
theorem wilson_cubic_le (x : ProjectedSpectrum K J (sGross 4)) (β : ℝ)
    (ha : PositiveModes (latticeHaar N L) 4 (sGross 4) (fun k => (x.mass k).a) a)
    (hr : PositiveModes (latticeHaar N L) 4 (sGross 4) (fun k => (x.mass k).off) r)
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar N L))
    (h : ∀ᵐ z ∂latticeHaar N L, OperatorSplit (T z) (a z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d) (r z)) :
    Integrable (fun z => ‖T z‖ ^ 3 * Real.exp (-wilsonAction N L β z)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun z => ‖T z‖ ^ 3) ≤
        (x.readings.mainLp 4 + x.readings.remOff 4) ^ 3 *
          wilsonPartitionFunction N L (4 * β) ^ (1 / (4 : ℝ)) / wilsonPartitionFunction N L β := by
  apply wilson_cubic_mainOff_le β (x.spectrum.cornerInput ha) (x.spectrum.offInput hr) hm
  rw [x.spectrum.q0_eq]
  exact h

/-- At arbitrary β and either p, a decomposition of the tilted operator
instead gives the direct bound with the full Wilson weight. -/
theorem wilson_weighted_le (x : ProjectedSpectrum K J (sGross p)) (hp : p = 3 ∨ p = 4)
    (ha : PositiveModes (latticeHaar N L) p (sGross p) (fun k => (x.mass k).a) a)
    (hr : PositiveModes (latticeHaar N L) p (sGross p) (fun k => (x.mass k).off) r)
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar N L))
    (h : ∀ᵐ z ∂latticeHaar N L, OperatorSplit
      ((↑(Real.exp (-wilsonAction N L β z / p)) : 𝕜) • T z) (a z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d) (r z)) :
    Integrable (fun z => ‖T z‖ ^ p * Real.exp (-wilsonAction N L β z)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun z => ‖T z‖ ^ p) ≤
        (x.readings.mainLp p + x.readings.remOff p) ^ p / wilsonPartitionFunction N L β := by
  apply wilson_weighted_mainOff_le hp (x.spectrum.cornerInput ha) (x.spectrum.offInput hr) hm
  rw [x.spectrum.q0_eq]
  exact h

end R35.ProjectedSpectrum
