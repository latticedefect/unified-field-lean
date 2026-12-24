import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Moment
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LowBand
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinExpansion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinMatrix
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphReadings
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OffBlock
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpectrumInput
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Gibbs
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonMainOff
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinWeights
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WeightedTail
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinTail
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.UnitaryTail
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinSupplier
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyProjected
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCoefficient
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCharacters
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonPlaquette
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonFace

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D R35
open YMCentre.Compactified (halfReTr)

-- 46B lines 1137–1145 on the precise probability space and the two allowed exponents.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p v0 v12 v2 vg : ℝ} {a : Ω → ℝ}
    (h : OneCycleInput μ p (2 / 3 * Real.log (p - 1)) v0 v12 v2 vg a)
    (hp : p = 3 ∨ p = 4) :
    let s := 2 / 3 * Real.log (p - 1)
    let l4 := (v0 ^ 2 + 6 * v0 * v12 + 2 * v12 ^ 2) ^ ((1 : ℝ) / 4)
    let low := if p = 4 then l4 else
      Real.sqrt (v0 + v12) ^ ((1 : ℝ) / 3) * l4 ^ ((2 : ℝ) / 3)
    let c := (11 / 3 : ℝ) ^ (if p = 4 then (1 : ℝ) / 4 else 1 / 6)
    Integrable (fun ω => a ω ^ p) μ ∧
      (∫ ω, a ω ^ p ∂μ) ^ (1 / p) ≤ low + c * Real.sqrt v2 +
        Real.sqrt (max 0 (vg - v0 - Real.exp (3 / 2 * s) * v12 - Real.exp (4 * s) * v2)) :=
  oneCycle_le h hp

-- 46B lines 1179–1182, empty cross-edge selection with two nonempty sides.
example (g : GraphReadings) (p : ℝ) :
    let s := sGross p
    let a := lp1c p s 0 g.q12.a g.q2.a g.qg.a
    let b := Real.sqrt (max 0 (g.j0.eOut - 1))
    let c := Real.sqrt (max 0 (g.j0.eIn - 1))
    let d := Real.sqrt (max 0 (g.j0.eTot - g.j0.eIn - g.j0.eOut + 1))
    let t := a ^ 2
    g.mainLp p + g.remOff p =
      Real.sqrt (block 0 b c d ^ 2 +
        (t / 2 + Real.sqrt (t ^ 2 / 4 + min b c ^ 2 * t))) +
      lp1c p s 0 (g.q12.b + g.q12.c + g.q12.d) (g.q2.b + g.q2.c + g.q2.d)
        (g.qg.b + g.qg.c + g.qg.d - (g.q0.b + g.q0.c + g.q0.d)) := rfl

example {g : GraphReadings} {s : ℝ} (x : GraphSpectrum g s) :
    HasSum (fun n : ℕ => grossWeight s (n + 3) * (x.mass (n + 3)).off)
      (g.qg.off - g.q0.off - Real.exp (3 / 2 * s) * g.q12.off -
        Real.exp (4 * s) * g.q2.off) :=
  x.off_series

-- The graph applications require an actual block split and the two matching arrays.
section
variable {L : ℕ} [NeZero L] {β p : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K J : Submodule ℂ H} [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
  {T : LatticeConfig 2 L → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)}

example (x : ProjectedSpectrum K J (sGross p)) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (D : SpinFamily (latticeHaar 2 L))
    (a : SpinCoefficients ℂ (fun k => (x.mass k).a))
    (r : SpinCoefficients ℂ (fun k => (x.mass k).off))
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar 2 L))
    (h : ∀ᵐ z ∂latticeHaar 2 L, OperatorSplit (T z) (a.magnitude D z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d)
      (r.magnitude D z)) :
    Integrable (fun z => ‖T z‖ ^ p * Real.exp (-wilsonAction 2 L β z)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun z => ‖T z‖ ^ p) ≤
        (x.readings.mainLp p + x.readings.remOff p) ^ p / wilsonPartitionFunction 2 L β :=
  x.wilson_spin_le (by decide) hβ hp D a r hm h

example (x : PolyProjected K J) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (D : SpinFamily (latticeHaar 2 L))
    (a : SpinCoefficients ℂ (fun k => (x.mass k).a))
    (r : SpinCoefficients ℂ (fun k => (x.mass k).off))
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar 2 L))
    (h : ∀ᵐ z ∂latticeHaar 2 L, OperatorSplit (T z) (a.magnitude D z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d)
      (r.magnitude D z)) :
    Integrable (fun z => ‖T z‖ ^ p * Real.exp (-wilsonAction 2 L β z)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun z => ‖T z‖ ^ p) ≤
        ((x.readings (sGross p)).mainLp p + (x.readings (sGross p)).remOff p) ^ p /
          wilsonPartitionFunction 2 L β :=
  x.wilson_spin_le (by decide) hβ hp D a r hm h

example (β : ℝ) (hp : 0 < p) {f : LatticeConfig 2 L → ℝ}
    (hn : ∀ᵐ U ∂latticeHaar 2 L, 0 ≤ f U)
    (hi : Integrable (fun U => (f U * Real.exp (-wilsonAction 2 L β U / p)) ^ p)
        (latticeHaar 2 L)) :
    Integrable (fun U => f U ^ p * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun U => f U ^ p) =
        (∫ U, (f U * Real.exp (-wilsonAction 2 L β U / p)) ^ p ∂latticeHaar 2 L) /
          wilsonPartitionFunction 2 L β :=
  wilson_moment_eq_weighted β hp hn hi

-- The same uncapped bare face coefficients appear in both series tests.
example (hβ : 0 < β) {s : ℝ} (hs : 0 < s) :
    ¬ Summable (fun n : ℕ => grossWeight s (n + 3) * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) :=
  wilson_gross_mass_diverges hβ hs

example (hβ : 0 < β) :
    Summable (fun n : ℕ => ((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) :=
  wilson_poly_summable hβ

-- Unconditional face comparison with both normalizations visible.
example (hβ : 0 < β) (hp : p = 3 ∨ p = 4) :
    let f := fun U : SUN 2 => |Real.exp (β * halfReTr U) / Zβ β - 1|
    Integrable (fun U => f U ^ p) (sunHaar 2) ∧
      (∫ U, f U ^ p ∂sunHaar 2) ^ (1 / p) ≤
        lp1c p (sGross p) 0 (wilsonMode β 1 ^ 2) (wilsonMode β 2 ^ 2)
          (Real.exp (3 / 2 * sGross p) * wilsonMode β 1 ^ 2 +
           Real.exp (4 * sGross p) * wilsonMode β 2 ^ 2 +
           ∑' n : ℕ, polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) :=
  wilson_plaquette_lp1c hβ hp

example (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    let f := fun U : LatticeConfig 2 L =>
      |Real.exp (β * halfReTr (plaquetteHolonomy U x μ ν)) /
       (∫ V, Real.exp (β * halfReTr V) ∂sunHaar 2) - 1|
    Integrable (fun U => f U ^ 3 * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun U => f U ^ 3) ≤
        wilsonLp1c β 4 ^ 3 * wilsonPartitionFunction 2 L (4 * β) ^ (1 / (4 : ℝ)) /
          wilsonPartitionFunction 2 L β :=
  wilson_face_cubic hL hβ x hμν

end

-- Named source declarations
#print axioms R35.moment
#print axioms R35.moment_mono
#print axioms R35.moment_add_le
#print axioms R35.EvenMoments
#print axioms R35.EvenMoments.cubic
#print axioms R35.EvenMoments.bound
#print axioms R35.sGross
#print axioms R35.grossWeight
#print axioms R35.grossWeight_one
#print axioms R35.grossWeight_two
#print axioms R35.GrossTail
#print axioms R35.OneCycleInput
#print axioms R35.lp1c
#print axioms R35.GrossTail.bound
#print axioms R35.oneCycle_le
#print axioms R35.paired_fourth_le
#print axioms R35.EvenMoments.lowBand
#print axioms R35.OrthogonalModes
#print axioms R35.OrthogonalModes.evenMoments
#print axioms R35.SpinProducts
#print axioms R35.SpinProducts.evenMoments
#print axioms R35.SpinProducts.half
#print axioms R35.SpinProducts.one
#print axioms R35.GraphSlice
#print axioms R35.GraphReadings
#print axioms R35.Quad
#print axioms R35.Quad.off
#print axioms R35.Quad.Nonneg
#print axioms R35.Quad.Nonneg.off
#print axioms R35.GraphReadings.q0
#print axioms R35.GraphSlice.cells
#print axioms R35.GraphReadings.q12
#print axioms R35.GraphReadings.q2
#print axioms R35.GraphReadings.qg
#print axioms R35.Quad.readings
#print axioms R35.Quad.cells_readings
#print axioms R35.GraphReadings.q0_of_readings
#print axioms R35.independent_upper_bounds_fail
#print axioms R35.off_action_le
#print axioms R35.OperatorSplit
#print axioms R35.OperatorSplit.opNorm_le
#print axioms R35.GraphSpectrum
#print axioms R35.GraphSpectrum.q0_eq
#print axioms R35.GraphSpectrum.q12_eq
#print axioms R35.GraphSpectrum.q2_eq
#print axioms R35.GraphSpectrum.qg_eq
#print axioms R35.GraphSpectrum.corner_series
#print axioms R35.GraphSpectrum.off_series
#print axioms R35.GraphSpectrum.off_clamp_eq
#print axioms R35.GraphReadings.aLp
#print axioms R35.GraphReadings.mainLp
#print axioms R35.GraphReadings.remOff
#print axioms R35.mainOff_le
#print axioms R35.operator_mainOff_le
#print axioms R35.PositiveModes
#print axioms R35.GraphSpectrum.cornerInput
#print axioms R35.GraphSpectrum.offInput
#print axioms R35.GraphSpectrum.operator_le
#print axioms R35.projectionMass
#print axioms R35.projectionMass_nonneg
#print axioms R35.projectionMass_total
#print axioms R35.projectionReadings
#print axioms R35.projectionReadings_eq
#print axioms R35.ProjectedSpectrum
#print axioms R35.ProjectedSpectrum.mass
#print axioms R35.ProjectedSpectrum.summable
#print axioms R35.ProjectedSpectrum.weighted
#print axioms R35.ProjectedSpectrum.readings
#print axioms R35.ProjectedSpectrum.spectrum
#print axioms R35.ProjectedSpectrum.gross_readings
#print axioms R35.wilsonWeighted
#print axioms R35.wilson_moment_eq_weighted
#print axioms R35.wilson_of_weighted_moment
#print axioms R35.wilson_of_haar_moment
#print axioms R35.wilson_cubic_of_haar_fourth
#print axioms R35.wilson_mainOff_le
#print axioms R35.wilson_cubic_mainOff_le
#print axioms R35.wilson_weighted_mainOff_le
#print axioms R35.ProjectedSpectrum.wilson_le
#print axioms R35.ProjectedSpectrum.wilson_cubic_le
#print axioms R35.ProjectedSpectrum.wilson_weighted_le
#print axioms R35.SpinWeights
#print axioms R35.polyTailWeight
#print axioms R35.polyTailWeights
#print axioms R35.SpinWeights.evaluation
#print axioms R35.SpinWeights.bound
#print axioms R35.SpinWeights.modes
#print axioms R35.SpinWeights.of_modes
#print axioms R35.grossWeight_tail_lower
#print axioms R35.grossTailWeights
#print axioms R35.spinTail_bound
#print axioms R35.spinTail_of_modes
#print axioms R35.normalizedEntry_square
#print axioms R35.unitaryMode
#print axioms R35.unitaryMode_bound
#print axioms R35.unitaryMode_tail
#print axioms R35.SpinFamily
#print axioms R35.SpinCoefficients
#print axioms R35.SpinCoefficients.halfValue
#print axioms R35.SpinCoefficients.oneValue
#print axioms R35.SpinCoefficients.highValue
#print axioms R35.SpinCoefficients.tail
#print axioms R35.SpinCoefficients.magnitude
#print axioms R35.SpinCoefficients.high_summable
#print axioms R35.SpinCoefficients.measurable
#print axioms R35.SpinCoefficients.supply
#print axioms R35.SpinCoefficients.positiveModes
#print axioms R35.ProjectedSpectrum.wilson_spin_le
#print axioms R35.polyWeight
#print axioms R35.polyWeight_high
#print axioms R35.PolyProjected
#print axioms R35.PolyProjected.mass
#print axioms R35.PolyProjected.readings
#print axioms R35.PolyProjected.budget
#print axioms R35.PolyProjected.budget_low
#print axioms R35.PolyProjected.budget_readings
#print axioms R35.PolyProjected.corner_energy
#print axioms R35.PolyProjected.off_energy
#print axioms R35.PolyProjected.corner_series
#print axioms R35.PolyProjected.off_series
#print axioms R35.PolyProjected.wilson_spin_le
#print axioms R35.wilson_ratio_bounds
#print axioms R35.wilson_gross_diverges
#print axioms R35.wilson_gross_mass_diverges
#print axioms R35.wilson_poly_summable
#print axioms R35.wilson_poly_evaluation
#print axioms R35.abs_chiK_dimension
#print axioms R35.chiK_fourth_low
#print axioms R35.chiK_even_moments
#print axioms R35.wilsonMode
#print axioms R35.wilsonPolyEnergy
#print axioms R35.lowEnergy
#print axioms R35.wilsonLp1c
#print axioms R35.wilson_normalized_hasSum
#print axioms R35.wilson_residual_bound
#print axioms R35.wilson_plaquette_lp1c
#print axioms R35.wilsonFaceMagnitude
#print axioms R35.continuous_wilsonFaceMagnitude
#print axioms R35.wilson_face_haar_lp1c
#print axioms R35.wilson_face_cubic

-- Structure constructors and projections
#print axioms R35.EvenMoments.mk
#print axioms R35.EvenMoments.nonneg
#print axioms R35.EvenMoments.inFour
#print axioms R35.EvenMoments.second
#print axioms R35.EvenMoments.fourth
#print axioms R35.GrossTail.mk
#print axioms R35.GrossTail.mass
#print axioms R35.GrossTail.mass_nonneg
#print axioms R35.GrossTail.energy
#print axioms R35.GrossTail.series
#print axioms R35.GrossTail.gross
#print axioms R35.GrossTail.budget
#print axioms R35.GrossTail.nonneg
#print axioms R35.GrossTail.integrable
#print axioms R35.OneCycleInput.mk
#print axioms R35.OneCycleInput.v0_nonneg
#print axioms R35.OneCycleInput.v12_nonneg
#print axioms R35.OneCycleInput.v2_nonneg
#print axioms R35.OneCycleInput.low
#print axioms R35.OneCycleInput.spin
#print axioms R35.OneCycleInput.tail
#print axioms R35.OneCycleInput.low_moments
#print axioms R35.OneCycleInput.spin_moments
#print axioms R35.OneCycleInput.tail_data
#print axioms R35.OneCycleInput.nonneg
#print axioms R35.OneCycleInput.meas
#print axioms R35.OneCycleInput.dom
#print axioms R35.OrthogonalModes.mk
#print axioms R35.OrthogonalModes.inTwo
#print axioms R35.OrthogonalModes.mean
#print axioms R35.OrthogonalModes.cross
#print axioms R35.OrthogonalModes.size
#print axioms R35.SpinProducts.mk
#print axioms R35.SpinProducts.basis
#print axioms R35.SpinProducts.orthonormal
#print axioms R35.SpinProducts.diag
#print axioms R35.SpinProducts.off
#print axioms R35.SpinProducts.products
#print axioms R35.SpinProducts.modes
#print axioms R35.GraphSlice.mk
#print axioms R35.GraphSlice.eTot
#print axioms R35.GraphSlice.e34
#print axioms R35.GraphSlice.eIn
#print axioms R35.GraphSlice.eOut
#print axioms R35.GraphReadings.mk
#print axioms R35.GraphReadings.j0
#print axioms R35.GraphReadings.j12
#print axioms R35.GraphReadings.j1
#print axioms R35.GraphReadings.gross
#print axioms R35.Quad.mk
#print axioms R35.Quad.a
#print axioms R35.Quad.b
#print axioms R35.Quad.c
#print axioms R35.Quad.d
#print axioms R35.GraphSpectrum.mk
#print axioms R35.GraphSpectrum.mass
#print axioms R35.GraphSpectrum.nonneg
#print axioms R35.GraphSpectrum.zero_corner
#print axioms R35.GraphSpectrum.zero_eq
#print axioms R35.GraphSpectrum.half_eq
#print axioms R35.GraphSpectrum.one_eq
#print axioms R35.GraphSpectrum.weighted
#print axioms R35.GraphSpectrum.gross_eq
#print axioms R35.GraphSpectrum.sumA
#print axioms R35.GraphSpectrum.sumB
#print axioms R35.GraphSpectrum.sumC
#print axioms R35.GraphSpectrum.sumD
#print axioms R35.PositiveModes.mk
#print axioms R35.PositiveModes.half
#print axioms R35.PositiveModes.one
#print axioms R35.PositiveModes.tail
#print axioms R35.PositiveModes.half_moments
#print axioms R35.PositiveModes.one_moments
#print axioms R35.PositiveModes.tail_nonneg
#print axioms R35.PositiveModes.tail_integrable
#print axioms R35.PositiveModes.hypercontractive
#print axioms R35.PositiveModes.nonneg
#print axioms R35.PositiveModes.meas
#print axioms R35.PositiveModes.dom
#print axioms R35.ProjectedSpectrum.mk
#print axioms R35.ProjectedSpectrum.coeff
#print axioms R35.ProjectedSpectrum.commute
#print axioms R35.ProjectedSpectrum.centered
#print axioms R35.ProjectedSpectrum.finite
#print axioms R35.SpinWeights.mk
#print axioms R35.SpinWeights.nonneg
#print axioms R35.SpinWeights.b
#print axioms R35.SpinWeights.b_nonneg
#print axioms R35.SpinWeights.cost
#print axioms R35.SpinWeights.total
#print axioms R35.SpinFamily.mk
#print axioms R35.SpinFamily.U
#print axioms R35.SpinFamily.meas
#print axioms R35.SpinFamily.n12
#print axioms R35.SpinFamily.n1
#print axioms R35.SpinFamily.φ12
#print axioms R35.SpinFamily.φ1
#print axioms R35.SpinFamily.half
#print axioms R35.SpinFamily.one
#print axioms R35.SpinCoefficients.mk
#print axioms R35.SpinCoefficients.half
#print axioms R35.SpinCoefficients.one
#print axioms R35.SpinCoefficients.high
#print axioms R35.SpinCoefficients.half_mass
#print axioms R35.SpinCoefficients.one_mass
#print axioms R35.SpinCoefficients.high_mass
#print axioms R35.PolyProjected.mk
#print axioms R35.PolyProjected.coeff
#print axioms R35.PolyProjected.commute
#print axioms R35.PolyProjected.centered
#print axioms R35.PolyProjected.finite
