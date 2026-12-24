import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Bases
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Hadamard's factorisation for an entire function of the shape of `ξ`

`ZeroData Ξ`: `Ξ` entire, `Ξ(0) = ½`, `Ξ(1 − s) = Ξ(s)`, zeros in `0 < Re s < 1`, order-one growth. Under it, the thesis's
Hadamard layer for `ξ` (`Vendor/Whole/Nov05/EFBridge.lean`), with `ξ` replaced by `Ξ`: the zero count `O(R log R)` from
Jensen, `Σ_ρ m_ρ/‖ρ‖² < ∞`, the genus-one product, `Ξ = e^{A+Bs} Π_ρ E₁(s/ρ)^{m_ρ}` and
`Ξ′/Ξ(s) = B + Σ_ρ m_ρ (1/(s − ρ) + 1/ρ)`. On the proof path it is the zero side of the explicit formula on windows of
`L(s, χ₋₄)`, `L(s, χ₋₃)`, `L(s, χ₅)`.
-/

set_option autoImplicit false

section

namespace RH.FieldWeilLevels.Xi

/-- An entire function of order one with the shape of `ξ`: `Ξ(0) = ½`, `Ξ(1 − s) = Ξ(s)`, every zero in the open strip
`0 < Re s < 1`, and `‖Ξ(s)‖ ≤ exp(C‖s‖ log ‖s‖)` for `‖s‖ ≥ 2`. On the proof path it is what the Hadamard factorisation
and the zero side of the explicit formula on windows read of `ξ`; the completed Dirichlet `L`-functions of `χ₋₄`, `χ₋₃`,
`χ₅` (normalised) are instances. -/
class ZeroData (Ξ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ Ξ
  zero_eq : Ξ 0 = 1 / 2
  one_sub : ∀ s : ℂ, Ξ (1 - s) = Ξ s
  strip : ∀ s : ℂ, Ξ s = 0 → 0 < s.re ∧ s.re < 1
  growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖Ξ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)

variable (Ξ : ℂ → ℂ) [ZeroData Ξ]

/-- `Ξ` is entire. -/
theorem xi_differentiable : Differentiable ℂ Ξ := ZeroData.differentiable

/-- `Ξ(0) = ½`. -/
theorem xi_zero : Ξ 0 = 1 / 2 := ZeroData.zero_eq

/-- The functional equation `Ξ(1 − s) = Ξ(s)`. -/
theorem xi_one_sub (s : ℂ) : Ξ (1 - s) = Ξ s := ZeroData.one_sub s

/-- `Ξ(1) = ½`. -/
theorem xi_one : Ξ 1 = 1 / 2 := by
  have h := xi_one_sub Ξ 0
  rw [sub_zero] at h
  rw [h, xi_zero Ξ]

/-- Every zero of `Ξ` lies in the open strip `0 < Re s < 1`. -/
theorem xi_strip (ρ : ℂ) (h : Ξ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := ZeroData.strip ρ h

/-- Order-one growth of `Ξ`. -/
theorem xi_growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖Ξ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) :=
  ZeroData.growth

end RH.FieldWeilLevels.Xi

end

section
namespace RH.FieldWeilLevels.Xi
open RH.Thesis

variable (Ξ : ℂ → ℂ) [RH.FieldWeilLevels.Xi.ZeroData Ξ]

open Complex
/-- **Step 2 — the zero count from Jensen**: given the growth bound,
the divisor of ξ on the ball of radius R sums to `O(R log R)`.
Stated hypothesis-form so it composes with `(xi_growth Ξ)` and is provable
now from `MeromorphicOn.circleAverage_log_norm` alone: Jensen turns the
circle average of `log ‖ξ‖` (≤ C·2R·log(2R) by growth at radius 2R)
against `ξ(0) = ½` into the divisor sum weighted by `log(2R/‖u‖) ≥ log 2`
on `‖u‖ ≤ R`. -/
theorem xi_zeroCount_of_growth
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖Ξ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hgrowth
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 * C₀ + 1/2) / Real.log 2, div_pos (by linarith) hlog2, fun R hR => ?_⟩
  have hRpos : (0:ℝ) < R := by linarith
  have hR2pos : (0:ℝ) < 2 * R := by linarith
  have hR2ne : (2 * R : ℝ) ≠ 0 := ne_of_gt hR2pos
  have habs2R : |(2 * R : ℝ)| = 2 * R := abs_of_pos hR2pos
  -- `Ξ` is entire, hence analytic (and meromorphic) on every set whatsoever.
  have hxiAnalyticAll : ∀ s : Set ℂ, AnalyticOnNhd ℂ Ξ s :=
    fun s z _ => (xi_differentiable Ξ).analyticAt z
  -- Jensen's formula at center `0`, radius `2R`.
  have hJensen := MeromorphicOn.circleAverage_log_norm hR2ne
    (hxiAnalyticAll (Metric.closedBall (0:ℂ) |2 * R|)).meromorphicOn
  rw [habs2R] at hJensen
  -- The trailing coefficient of `Ξ` at `0` is `Ξ 0 = 1/2`.
  have hxi0ne : Ξ 0 ≠ 0 := by rw [(xi_zero Ξ)]; norm_num
  have htrailing : meromorphicTrailingCoeffAt Ξ 0 = Ξ 0 :=
    ((xi_differentiable Ξ).analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hxi0ne
  rw [htrailing, (xi_zero Ξ)] at hJensen
  have hlog_half : Real.log ‖(1/2 : ℂ)‖ = -Real.log 2 := by
    have hxi0norm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
    rw [hxi0norm, one_div, Real.log_inv]
  rw [hlog_half] at hJensen
  -- Fold the two "removed point" terms of Jensen's formula into one finsum, matching
  -- `countingFunction_finsum_eq_finsum_add` run backwards.
  set D : ℂ → ℤ := ⇑(MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) (2 * R))) with hDdef
  have hDfin : (Function.support D).Finite :=
    (MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) (2 * R))).finiteSupport
      (isCompact_closedBall 0 (2 * R))
  have hCount := countingFunction_finsum_eq_finsum_add (c := (0:ℂ)) (R := 2 * R) (D := D)
    hR2ne hDfin
  simp only [zero_sub, norm_neg] at hJensen hCount
  rw [← hCount] at hJensen
  -- hJensen : Real.circleAverage (fun x => Real.log ‖Ξ x‖) 0 (2 * R)
  --   = (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖)) + (-Real.log 2)
  -- The growth bound, transported to the circle of radius `2R`.
  have hgrowthCircle : Real.circleAverage (fun x => Real.log ‖Ξ x‖) 0 (2 * R)
      ≤ C₀ * (2 * R) * Real.log (2 * R) := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact circleIntegrable_log_norm_meromorphicOn
        (hxiAnalyticAll (Metric.sphere (0:ℂ) |2 * R|)).meromorphicOn
    · intro x hx
      simp only [Metric.mem_sphere, Complex.dist_eq, sub_zero, habs2R] at hx
      have hxnorm : (2:ℝ) ≤ ‖x‖ := by rw [hx]; linarith
      have hbound := hC₀ x hxnorm
      rw [hx] at hbound
      rcases eq_or_lt_of_le (norm_nonneg (Ξ x)) with heq | hpos
      · rw [← heq, Real.log_zero]
        have hlog2Rnn : (0:ℝ) ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
        exact mul_nonneg (mul_nonneg hC₀pos.le hR2pos.le) hlog2Rnn
      · calc Real.log ‖Ξ x‖
            ≤ Real.log (Real.exp (C₀ * (2 * R) * Real.log (2 * R))) :=
              Real.log_le_log hpos hbound
          _ = C₀ * (2 * R) * Real.log (2 * R) := Real.log_exp _
  have hSumBound : (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := by
    linarith [hJensen, hgrowthCircle]
  -- `D` is nonnegative: `Ξ` is entire, so its divisor never dips negative.
  have hDnonneg : ∀ u : ℂ, (0:ℤ) ≤ D u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))) u
  -- The divisor on the small ball is the restriction of the divisor on the big ball.
  have hrestrict : (MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) (2 * R))).restrict
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
        = MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R) :=
    MeromorphicOn.divisor_restrict (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))).meromorphicOn
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
  -- Pointwise domination: each zero at `‖u‖ ≤ R` contributes at least `log 2` per unit of
  -- multiplicity to the Jensen sum on the `2R`-ball; zeros further out contribute `≥ 0`.
  have hpointwise : ∀ u : ℂ,
      Real.log 2 * ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ)
        ≤ (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := by
    intro u
    have hDu_nonneg : (0:ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDnonneg u
    by_cases hu : ‖u‖ ≤ R
    · have huR : u ∈ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heqD : ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ) = (D u : ℝ) := by
        rw [← hrestrict, Function.locallyFinsuppWithin.restrict_apply]
        simp [huR, hDdef]
      rw [heqD]
      have hloguleR : Real.log ‖u‖ ≤ Real.log R := by
        rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
        · rw [← h0, Real.log_zero]
          linarith [Real.log_nonneg (show (1:ℝ) ≤ R by linarith)]
        · exact Real.log_le_log h0 hu
      have hsplit : Real.log (2 * R) = Real.log 2 + Real.log R :=
        Real.log_mul (by norm_num) (by linarith)
      have hge : Real.log 2 ≤ Real.log (2 * R) - Real.log ‖u‖ := by
        rw [hsplit]; linarith [hloguleR]
      calc Real.log 2 * (D u : ℝ)
          ≤ (Real.log (2 * R) - Real.log ‖u‖) * (D u : ℝ) :=
            mul_le_mul_of_nonneg_right hge hDu_nonneg
        _ = (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := mul_comm _ _
    · push_neg at hu
      have huR : u ∉ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heq0 : ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ) = 0 := by
        rw [(MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)).apply_eq_zero_of_notMem huR]
        norm_num
      rw [heq0, mul_zero]
      by_cases hu2 : u ∈ Metric.closedBall (0:ℂ) (2 * R)
      · have hnorm2R : ‖u‖ ≤ 2 * R := by simpa using hu2
        have hloguleR2 : Real.log ‖u‖ ≤ Real.log (2 * R) := by
          rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
          · rw [← h0, Real.log_zero]
            linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 * R by linarith)]
          · exact Real.log_le_log h0 hnorm2R
        exact mul_nonneg hDu_nonneg (by linarith)
      · have hD0 : D u = 0 :=
          (MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) (2 * R))).apply_eq_zero_of_notMem hu2
        have hD0' : (D u : ℝ) = 0 := by exact_mod_cast hD0
        simp [hD0']
  -- Finiteness of the relevant supports, for `finsum_le_finsum'`.
  have hsupp2 : (Function.support
      (fun u => (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))).Finite := by
    apply hDfin.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    rw [hcon]
    simp
  have hsupp1 : (Function.support (fun u => Real.log 2 *
      ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ))).Finite := by
    apply hsupp2.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    have hfnonneg : (0:ℝ) ≤ Real.log 2 *
        ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
      mul_nonneg hlog2.le (by exact_mod_cast
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hxiAnalyticAll _) u))
    have hle := hpointwise u
    rw [hcon] at hle
    exact le_antisymm hle hfnonneg
  -- Assemble: `log 2 * T ≤ ∑ᶠ (Jensen terms) ≤ growth bound`.
  have hlog2T_le0 : Real.log 2 *
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := by
    calc Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ))
        = ∑ᶠ u, Real.log 2 * ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
          mul_finsum _ _
      _ ≤ ∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) :=
          finsum_le_finsum' hsupp1 hsupp2 hpointwise
      _ ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := hSumBound
  have hab : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hstep1 : 2 * C₀ * R * Real.log 2 ≤ 2 * C₀ * R * Real.log R :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have hRlogRge : 2 * Real.log 2 ≤ R * Real.log R :=
    mul_le_mul hR hab hlog2.le hRpos.le
  have hsplit2R : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) (by linarith)
  rw [hsplit2R] at hlog2T_le0
  have hfin : Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ (4 * C₀ + 1/2) * (R * Real.log R) := by
    nlinarith [hlog2T_le0, hstep1, hRlogRge]
  have hringeq : (4 * C₀ + 1/2) / Real.log 2 * R * Real.log R
      = (4 * C₀ + 1/2) * (R * Real.log R) / Real.log 2 := by ring
  rw [hringeq]
  exact (le_div_iff₀ hlog2).mpr (by nlinarith [hfin])

/-- Step 2, closed form (fires once `(xi_growth Ξ)` lands). -/
theorem xi_zeroCount :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R :=
  (xi_zeroCount_of_growth Ξ) (xi_growth Ξ)

end RH.FieldWeilLevels.Xi
end
section
namespace RH.FieldWeilLevels.Xi
open RH.Thesis

variable (Ξ : ℂ → ℂ) [RH.FieldWeilLevels.Xi.ZeroData Ξ]

open Complex
/-- The divisor of ξ on all of ℂ: `(xiDivisor Ξ) u` is the multiplicity of `u`
as a zero of ξ (and `0` off the zero set). ξ is entire, so this is
`MeromorphicOn.divisor` on `Set.univ`. -/
noncomputable def xiDivisor : ℂ → ℤ :=
  ⇑(MeromorphicOn.divisor Ξ Set.univ)

/-- The zero set of ξ as a type — by `xi_zero_iff` these are exactly the
nontrivial zeros of ζ. Multiplicity is carried by `(xiDivisor Ξ)`, never
assumed `1`. -/
def XiZeros : Type := {u : ℂ // Ξ u = 0}

/-- The genus-1 elementary factor `E₁(s/u) = (1 − s/u)·e^{s/u}`, raised to
the zero's multiplicity. -/
noncomputable def xiFactor (u : (XiZeros Ξ)) (s : ℂ) : ℂ :=
  ((1 - s / (u.val : ℂ)) * cexp (s / (u.val : ℂ))) ^ ((xiDivisor Ξ) u.val).toNat

/-- ξ is nonvanishing on some ball at the origin (`ξ(0) = ½` and continuity);
hence every zero has norm `≥ r₀ > 0`. -/
lemma exists_xi_zeroFree_ball : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℂ, ‖z‖ < r₀ → Ξ z ≠ 0 := by
  have h : ∀ᶠ z in nhds (0 : ℂ), Ξ z ≠ 0 :=
    ((xi_differentiable Ξ).continuous.continuousAt).eventually_ne (by rw [(xi_zero Ξ)]; norm_num)
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hb⟩ := h
  exact ⟨ε, hε, fun z hz => hb (by simpa [dist_zero_right] using hz)⟩

/-- **The count bridge**: any finite set of zeros of ξ inside the closed ball of
radius `R ≥ 2` has cardinality at most the divisor sum over that ball — each
genuine zero contributes order `≥ 1` to the divisor (`ξ` is analytic, not
identically zero since `ξ(0) = ½`), and the divisor of an analytic function is
nonnegative. Combined with the `(xi_zeroCount Ξ)` bound, the count is `≤ C·R·log R`. -/
lemma card_le_of_zeros_in_ball {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (G : Finset ℂ)
    (hGz : ∀ z ∈ G, Ξ z = 0) (hGR : ∀ z ∈ G, ‖z‖ ≤ R) :
    (G.card : ℝ) ≤ C * R * Real.log R := by
  have hmero : MeromorphicOn Ξ (Metric.closedBall (0 : ℂ) R) :=
    fun z _ => ((xi_differentiable Ξ).analyticAt z).meromorphicAt
  set D := MeromorphicOn.divisor Ξ (Metric.closedBall (0 : ℂ) R) with hD
  have hDfin : (Function.support ⇑D).Finite :=
    D.finiteSupport (isCompact_closedBall 0 R)
  -- each zero in the ball has divisor value ≥ 1
  have hone : ∀ z ∈ G, 1 ≤ D z := by
    intro z hz
    have hzball : z ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (hGR z hz)
    have hA : AnalyticAt ℂ Ξ z := (xi_differentiable Ξ).analyticAt z
    -- the analytic order at z is not ⊤ (else ξ ≡ 0 near z, hence everywhere by the
    -- identity theorem, contradicting ξ(0) = ½)
    have hne_top : analyticOrderAt Ξ z ≠ ⊤ := by
      intro htop
      have hev : Ξ =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
      have hall : Set.EqOn Ξ 0 Set.univ :=
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun w _ => (xi_differentiable Ξ).analyticAt w) isPreconnected_univ
          (Set.mem_univ z) hev
      have h0 := hall (Set.mem_univ (0 : ℂ))
      rw [(xi_zero Ξ)] at h0
      norm_num at h0
    -- and not 0 (z IS a zero)
    have hne_zero : analyticOrderAt Ξ z ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨hA, hGz z hz⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h1
      · exact absurd (by rw [← hn, h0]; rfl) hne_zero
      · exact h1
    have hDz : D z = (n : ℤ) := by
      rw [hD, MeromorphicOn.divisor_apply hmero hzball, hA.meromorphicOrderAt_eq, ← hn]
      rfl
    rw [hDz]
    exact_mod_cast hn1
  -- divisor values are nonnegative everywhere (ξ analytic)
  have hnonneg : ∀ z : ℂ, 0 ≤ (D z : ℝ) := by
    intro z
    by_cases hzball : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hD, MeromorphicOn.divisor_apply hmero hzball]
      have := ((xi_differentiable Ξ).analyticAt z).meromorphicOrderAt_nonneg
      exact_mod_cast WithTop.untop₀_nonneg.mpr this
    · simp [hD, MeromorphicOn.divisor_def, hzball]
  -- G sits inside the divisor's support
  have hsub : G ⊆ hDfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have := hone z hz
    omega
  -- assemble: card ≤ Σ_G D ≤ Σ_support D = finsum ≤ C·R·log R
  have hfs : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) := by
    have hsupp : (Function.support fun u => ((D u : ℤ) : ℝ)) = Function.support ⇑D := by
      ext u; simp
    exact finsum_eq_sum_of_support_subset _
      (by rw [hsupp, Set.Finite.coe_toFinset])
  calc (G.card : ℝ) = ∑ _z ∈ G, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ G, ((D z : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact_mod_cast hone z hz
    _ ≤ ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
    _ = ∑ᶠ u, ((D u : ℤ) : ℝ) := hfs.symm
    _ ≤ C * R * Real.log R := hCount R hR

/-- Every genuine zero of ξ inside the closed ball of radius `R` carries ball-divisor
value `≥ 1` (analytic order neither `0` nor `⊤`, the latter by the identity theorem
against `ξ(0) = ½`). -/
lemma one_le_ball_divisor {R : ℝ} {z : ℂ} (hz : Ξ z = 0) (hzR : ‖z‖ ≤ R) :
    1 ≤ MeromorphicOn.divisor Ξ (Metric.closedBall 0 R) z := by
  have hmero : MeromorphicOn Ξ (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  have hzball : z ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hzR
  have hA : AnalyticAt ℂ Ξ z := (xi_differentiable Ξ).analyticAt z
  have hne_top : analyticOrderAt Ξ z ≠ ⊤ := by
    intro htop
    have hev : Ξ =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn Ξ 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ => (xi_differentiable Ξ).analyticAt w) isPreconnected_univ
        (Set.mem_univ z) hev
    have h0 := hall (Set.mem_univ (0 : ℂ))
    rw [(xi_zero Ξ)] at h0
    norm_num at h0
  have hne_zero : analyticOrderAt Ξ z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hA, hz⟩
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · exact absurd (by rw [← hn, h0]; rfl) hne_zero
    · exact h1
  have hDz : MeromorphicOn.divisor Ξ (Metric.closedBall 0 R) z = (n : ℤ) := by
    rw [MeromorphicOn.divisor_apply hmero hzball, hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hDz]
  exact_mod_cast hn1

/-- `(xiDivisor Ξ)` agrees with the ball divisor at points of the ball (both are the
meromorphic order). -/
lemma xiDivisor_eq_ball_divisor {R : ℝ} {z : ℂ} (hzR : ‖z‖ ≤ R) :
    (xiDivisor Ξ) z = MeromorphicOn.divisor Ξ (Metric.closedBall 0 R) z := by
  have hmero : MeromorphicOn Ξ (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  have hmeroU : MeromorphicOn Ξ (Set.univ : Set ℂ) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ z),
    MeromorphicOn.divisor_apply hmero (mem_closedBall_zero_iff.mpr hzR)]

/-- **The mass bridge** (the multiplicity-weighted count): the divisor mass of any
finite set of zeros of ξ in the ball of radius `R ≥ 2` is `≤ C·R·log R`. -/
lemma divisorSum_le_of_zeros_in_ball {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (G : Finset ℂ)
    (hGz : ∀ z ∈ G, Ξ z = 0) (hGR : ∀ z ∈ G, ‖z‖ ≤ R) :
    (∑ z ∈ G, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) z : ℝ))
      ≤ C * R * Real.log R := by
  have hmero : MeromorphicOn Ξ (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  set D := MeromorphicOn.divisor Ξ (Metric.closedBall (0 : ℂ) R) with hD
  have hDfin : (Function.support ⇑D).Finite :=
    D.finiteSupport (isCompact_closedBall 0 R)
  have hnonneg : ∀ z : ℂ, 0 ≤ (D z : ℝ) := by
    intro z
    by_cases hzball : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hD, MeromorphicOn.divisor_apply hmero hzball]
      have := ((xi_differentiable Ξ).analyticAt z).meromorphicOrderAt_nonneg
      exact_mod_cast WithTop.untop₀_nonneg.mpr this
    · simp [hD, MeromorphicOn.divisor_def, hzball]
  have hsub : G ⊆ hDfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have := (one_le_ball_divisor Ξ) (hGz z hz) (hGR z hz)
    rw [← hD] at this
    omega
  have hfs : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) := by
    have hsupp : (Function.support fun u => ((D u : ℤ) : ℝ)) = Function.support ⇑D := by
      ext u; simp
    exact finsum_eq_sum_of_support_subset _
      (by rw [hsupp, Set.Finite.coe_toFinset])
  calc (∑ z ∈ G, ((D z : ℤ) : ℝ))
      ≤ ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
    _ = ∑ᶠ u, ((D u : ℤ) : ℝ) := hfs.symm
    _ ≤ C * R * Real.log R := hCount R hR

/-- Zeros of ξ in any ball form a finite set (they inject into the ball divisor's
finite support). -/
lemma xiZeros_finite_norm_le (R : ℝ) : {u : (XiZeros Ξ) | ‖u.val‖ ≤ R}.Finite := by
  set R' : ℝ := max R 0 with hR'def
  have hDfin :=
    (MeromorphicOn.divisor Ξ (Metric.closedBall (0 : ℂ) R')).finiteSupport
      (isCompact_closedBall 0 R')
  have himg : Subtype.val '' {u : (XiZeros Ξ) | ‖u.val‖ ≤ R}
      ⊆ Function.support ⇑(MeromorphicOn.divisor Ξ (Metric.closedBall (0 : ℂ) R')) := by
    rintro z ⟨u, hu, rfl⟩
    rw [Function.mem_support]
    intro h0
    have h1 := (one_le_ball_divisor Ξ) u.property
      (le_trans hu (le_max_left R 0) : ‖u.val‖ ≤ R')
    omega
  exact Set.Finite.of_finite_image (hDfin.subset himg) Subtype.val_injective.injOn

/-- The divisor is nonnegative at every point (ξ is analytic). -/
lemma xiDivisor_nonneg (z : ℂ) : (0 : ℝ) ≤ ((xiDivisor Ξ) z : ℝ) := by
  have hmero : MeromorphicOn Ξ (Set.univ : Set ℂ) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmero (Set.mem_univ z)]
  have := ((xi_differentiable Ξ).analyticAt z).meromorphicOrderAt_nonneg
  exact_mod_cast WithTop.untop₀_nonneg.mpr this

/-- **The single-zero multiplicity bound**: `m_ρ ≤ C·(‖ρ‖+2)·log(‖ρ‖+2)` —
the mass bridge applied to the singleton. -/
lemma xiDivisor_le_of_count {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    (u : (XiZeros Ξ)) :
    ((xiDivisor Ξ) u.val : ℝ) ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := by
  have hn0 : (0 : ℝ) ≤ ‖u.val‖ := norm_nonneg _
  have hR : (2 : ℝ) ≤ ‖u.val‖ + 2 := by linarith
  have hb := (divisorSum_le_of_zeros_in_ball Ξ) hCount hR {u.val}
    (by intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]; exact u.property)
    (by intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]; linarith)
  rw [Finset.sum_singleton] at hb
  rwa [(xiDivisor_eq_ball_divisor Ξ) (by linarith : ‖u.val‖ ≤ ‖u.val‖ + 2)]

/-- **The weighted square-summability** — multiplicities included:
`Σ_ρ m_ρ/‖ρ‖² < ∞`. Same bucket comparison as `xiZeros_summable_inv_sq`, with
each bucket's divisor MASS (not cardinality) bounded by the mass bridge — this
is what the M-test for the exponentiated factors actually consumes. -/
theorem xiZeros_summable_divisor_inv_sq :
    Summable (fun u : (XiZeros Ξ) => ((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball Ξ)
  have hnorm_ge : ∀ u : (XiZeros Ξ), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : (XiZeros Ξ) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : (XiZeros Ξ), 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros Ξ), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have h2 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h3 := h1.add h2
    simpa [add_mul, pow_one] using h3
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  apply summable_of_sum_le (c := B * (2 * C * Real.log 2 * T))
    (by intro u; have := (xiDivisor_nonneg Ξ) u.val; positivity)
  intro F
  -- the bucket MASS bound at R = 2^(n+1)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor Ξ) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball Ξ) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  calc ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) ((xiDivisor_nonneg Ξ) u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor Ξ) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (B * (2 * C * Real.log 2)) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (B * (1/4 : ℝ) ^ n) * (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2)
            = B * C * Real.log 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by
              ring
          _ = B * C * Real.log 2 * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by rw [h24]
          _ = (B * (2 * C * Real.log 2)) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = (B * (2 * C * Real.log 2)) * ∑ n ∈ F.image σf, (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ (B * (2 * C * Real.log 2)) * T := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * Real.log 2 * T) := by ring

/-- The genus-1 factor is quadratically close to `1`: `‖(1−z)e^z − 1‖ ≤ 3‖z‖²`
for `‖z‖ ≤ 1` — the keystone's Taylor estimate transposed
(`(1−z)e^z = (1+u)e^{−u}` at `u = −z`; same two Mathlib bounds). -/
lemma norm_E1_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hfac : (1 - z) * Complex.exp z - 1
      = (Complex.exp z - 1 - z) - z * (Complex.exp z - 1) := by ring
  have h1 : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hz
  have h2 : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
  calc ‖(1 - z) * Complex.exp z - 1‖
      = ‖(Complex.exp z - 1 - z) - z * (Complex.exp z - 1)‖ := by rw [hfac]
    _ ≤ ‖Complex.exp z - 1 - z‖ + ‖z * (Complex.exp z - 1)‖ := norm_sub_le _ _
    _ = ‖Complex.exp z - 1 - z‖ + ‖z‖ * ‖Complex.exp z - 1‖ := by rw [norm_mul]
    _ ≤ ‖z‖ ^ 2 + ‖z‖ * (2 * ‖z‖) := by gcongr
    _ = 3 * ‖z‖ ^ 2 := by ring

/-- Powers stay quadratically close to `1`: if `‖a − 1‖ ≤ δ` then
`‖a^m − 1‖ ≤ m·δ·(1+δ)^m` (geometric-sum identity + termwise bounds). -/
lemma norm_pow_sub_one_le' {a : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (ha : ‖a - 1‖ ≤ δ) (m : ℕ) :
    ‖a ^ m - 1‖ ≤ m * δ * (1 + δ) ^ m := by
  have hnorm_a : ‖a‖ ≤ 1 + δ := by
    calc ‖a‖ = ‖(a - 1) + 1‖ := by ring_nf
      _ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ δ + 1 := by rw [norm_one]; linarith
      _ = 1 + δ := by ring
  have hgeom : a ^ m - 1 = (a - 1) * ∑ k ∈ Finset.range m, a ^ k := by
    rw [← geom_sum_mul, mul_comm]
  rw [hgeom, norm_mul]
  have hsum : ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ m * (1 + δ) ^ m := by
    calc ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ ∑ k ∈ Finset.range m, ‖a ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range m, (1 + δ) ^ m := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_pow]
          calc ‖a‖ ^ k ≤ (1 + δ) ^ k := pow_le_pow_left₀ (norm_nonneg a) hnorm_a k
            _ ≤ (1 + δ) ^ m := pow_le_pow_right₀ (by linarith)
                (Finset.mem_range.mp hk).le
      _ = m * (1 + δ) ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖a - 1‖ * ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ δ * (m * (1 + δ) ^ m) :=
        mul_le_mul ha hsum (norm_nonneg _) hδ0
    _ = m * δ * (1 + δ) ^ m := by ring

/-- **Step 3b — the product over ξ's zeros converges locally uniformly on
ℂ.** Fill route: `‖E₁(z) − 1‖ ≤ C‖z‖²` on compacts + S3a via the M-test;
the worked patterns are the keystone's `multipliable_weierstrass` and the
corpus's `multipliableLocallyUniformlyOn_eta`. -/
theorem xiFactor_multipliableLocallyUniformlyOn :
    MultipliableLocallyUniformlyOn (fun u : (XiZeros Ξ) => (xiFactor Ξ) u) Set.univ := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  have hfun : (fun u : (XiZeros Ξ) => (xiFactor Ξ) u)
      = fun u : (XiZeros Ξ) => fun s => 1 + ((xiFactor Ξ) u s - 1) := by
    funext u s; ring
  rw [hfun]
  refine ⟨fun s => ∏' u : (XiZeros Ξ), (1 + ((xiFactor Ξ) u s - 1)), ?_⟩
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _hKsub hcK
  -- a norm radius for the compact
  obtain ⟨r, hr⟩ := hcK.isBounded.subset_closedBall 0
  set R : ℝ := max r 1 with hRdef
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := by
    intro x hx
    have := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left r 1)
  -- the weight and its summability
  set W : ℝ := 3 * R ^ 2 * Real.exp (12 * C * R ^ 2) with hWdef
  have hWpos : 0 < W := by rw [hWdef]; positivity
  have hsum : Summable (fun u : (XiZeros Ξ) => W * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2)) :=
    (xiZeros_summable_divisor_inv_sq Ξ).mul_left W
  set N : ℝ := max (2 * R) 2 with hNdef
  refine Summable.hasProdUniformlyOn_one_add hcK hsum ?_ ?_
  · -- the cofinite M-test bound: fails only on the finitely many zeros with ‖u‖ ≤ N
    rw [Filter.eventually_cofinite]
    apply Set.Finite.subset ((xiZeros_finite_norm_le Ξ) N)
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    by_contra hN
    push_neg at hN
    apply hu
    intro x hx
    have hNu : N ≤ ‖u.val‖ := hN.le
    have hu2 : (2 : ℝ) ≤ ‖u.val‖ := le_trans (le_max_right (2 * R) 2) hNu
    have huR : 2 * R ≤ ‖u.val‖ := le_trans (le_max_left (2 * R) 2) hNu
    have hu0 : (0 : ℝ) < ‖u.val‖ := lt_of_lt_of_le two_pos hu2
    -- ‖x/u‖ ≤ 1/2 ≤ 1 and the E₁ estimate
    have hxu : ‖x / u.val‖ ≤ 1 := by
      rw [norm_div, div_le_one hu0]
      calc ‖x‖ ≤ R := hKR x hx
        _ ≤ 2 * R := by linarith
        _ ≤ ‖u.val‖ := huR
    set δ : ℝ := 3 * R ^ 2 / ‖u.val‖ ^ 2 with hδdef
    have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
    have hδb : ‖(1 - x / u.val) * Complex.exp (x / u.val) - 1‖ ≤ δ := by
      calc ‖(1 - x / u.val) * Complex.exp (x / u.val) - 1‖
          ≤ 3 * ‖x / u.val‖ ^ 2 := norm_E1_sub_one_le hxu
        _ ≤ δ := by
            rw [hδdef, norm_div, div_pow]
            have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hKR x hx) 2
            rw [mul_div_assoc]
            gcongr
    set m : ℕ := ((xiDivisor Ξ) u.val).toNat with hmdef
    have hZnn : (0 : ℤ) ≤ (xiDivisor Ξ) u.val := by exact_mod_cast (xiDivisor_nonneg Ξ) u.val
    have hmcast : ((m : ℤ) : ℝ) = ((xiDivisor Ξ) u.val : ℝ) := by
      rw [hmdef, Int.toNat_of_nonneg hZnn]
    -- multiplicity ratio bound: m/‖u‖² ≤ 4C
    have hmb : (m : ℝ) ≤ 4 * C * ‖u.val‖ ^ 2 := by
      have hlog : Real.log (‖u.val‖ + 2) ≤ 2 * ‖u.val‖ := by
        calc Real.log (‖u.val‖ + 2) ≤ (‖u.val‖ + 2) - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
          _ ≤ 2 * ‖u.val‖ := by linarith
      have hlognn : 0 ≤ Real.log (‖u.val‖ + 2) := Real.log_nonneg (by linarith)
      have hple : ‖u.val‖ + 2 ≤ 2 * ‖u.val‖ := by linarith
      calc (m : ℝ) = ((xiDivisor Ξ) u.val : ℝ) := by exact_mod_cast hmcast
        _ ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := (xiDivisor_le_of_count Ξ) hCount u
        _ = C * ((‖u.val‖ + 2) * Real.log (‖u.val‖ + 2)) := by ring
        _ ≤ C * ((2 * ‖u.val‖) * (2 * ‖u.val‖)) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul hple hlog hlognn (by linarith)
        _ = 4 * C * ‖u.val‖ ^ 2 := by ring
    -- exponent control: (1+δ)^m ≤ exp(12CR²)
    have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
      calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
        _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
        _ ≤ Real.exp (12 * C * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) := by
              rw [hδdef]; field_simp
            rw [hmd]
            calc 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  linarith [hmb]
              _ = 12 * C * R ^ 2 := by ring
    -- assemble the factor bound
    have hfactor : (xiFactor Ξ) u x
        = ((1 - x / u.val) * Complex.exp (x / u.val)) ^ m := rfl
    calc ‖(xiFactor Ξ) u x - 1‖
        = ‖((1 - x / u.val) * Complex.exp (x / u.val)) ^ m - 1‖ := by rw [hfactor]
      _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
      _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
          rw [hδdef]; field_simp
      _ = W * ((m : ℝ) / ‖u.val‖ ^ 2) := by rw [hWdef]; ring
      _ = W * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2) := by
          congr 1
          rw [show ((m : ℝ)) = ((xiDivisor Ξ) u.val : ℝ) by exact_mod_cast hmcast]
  · -- continuity of each factor on K
    intro u
    apply Continuous.continuousOn
    unfold xiFactor
    fun_prop

/-- The Hadamard product over ξ's zeros. -/
noncomputable def xiProduct (s : ℂ) : ℂ :=
  ∏' u : (XiZeros Ξ), (xiFactor Ξ) u s

/-- Zeros of ξ are nonzero (ξ(0) = ½). -/
lemma xiZero_ne_zero (u : (XiZeros Ξ)) : u.val ≠ 0 := by
  intro h
  have := u.property
  rw [h, (xi_zero Ξ)] at this
  norm_num at this

/-- The linear factor is nonzero off the zero: `s ≠ u ⟹ 1 − s/u ≠ 0`. -/
lemma one_sub_div_ne_zero (u : (XiZeros Ξ)) {s : ℂ} (hsu : s ≠ u.val) :
    (1 : ℂ) - s / u.val ≠ 0 := by
  intro h
  apply hsu
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq ((xiZero_ne_zero Ξ) u)] at h
  exact h

/-- Each factor is entire. -/
lemma xiFactor_differentiable (u : (XiZeros Ξ)) : Differentiable ℂ ((xiFactor Ξ) u) := by
  unfold xiFactor
  fun_prop

/-- The factor vanishes only at its own zero: for `s ≠ u`, `(xiFactor Ξ) u s ≠ 0`. -/
lemma xiFactor_ne_zero (u : (XiZeros Ξ)) {s : ℂ} (hsu : s ≠ u.val) : (xiFactor Ξ) u s ≠ 0 := by
  unfold xiFactor
  apply pow_ne_zero
  exact mul_ne_zero ((one_sub_div_ne_zero Ξ) u hsu) (Complex.exp_ne_zero _)

/-- The pointwise tail bound (the S3b estimate at a single point): beyond the
threshold `max (2(‖s‖+1)) 2`, `‖(xiFactor Ξ) u s − 1‖ ≤ W·m_u/‖u‖²`. -/
lemma xiFactor_sub_one_bound (s : ℂ) :
    ∃ W : ℝ, 0 < W ∧ ∀ u : (XiZeros Ξ), max (2 * (‖s‖ + 1)) 2 ≤ ‖u.val‖ →
      ‖(xiFactor Ξ) u s - 1‖ ≤ W * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  set R : ℝ := ‖s‖ + 1 with hRdef
  have hRpos : (0 : ℝ) < R := by positivity
  refine ⟨3 * R ^ 2 * Real.exp (12 * C * R ^ 2), by positivity, fun u hNu => ?_⟩
  have hu2 : (2 : ℝ) ≤ ‖u.val‖ := le_trans (le_max_right (2 * R) 2) hNu
  have huR : 2 * R ≤ ‖u.val‖ := le_trans (le_max_left (2 * R) 2) hNu
  have hu0 : (0 : ℝ) < ‖u.val‖ := lt_of_lt_of_le two_pos hu2
  have hxu : ‖s / u.val‖ ≤ 1 := by
    rw [norm_div, div_le_one hu0]
    calc ‖s‖ ≤ R := by rw [hRdef]; linarith
      _ ≤ 2 * R := by linarith
      _ ≤ ‖u.val‖ := huR
  set δ : ℝ := 3 * R ^ 2 / ‖u.val‖ ^ 2 with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδb : ‖(1 - s / u.val) * Complex.exp (s / u.val) - 1‖ ≤ δ := by
    calc ‖(1 - s / u.val) * Complex.exp (s / u.val) - 1‖
        ≤ 3 * ‖s / u.val‖ ^ 2 := norm_E1_sub_one_le hxu
      _ ≤ δ := by
          rw [hδdef, norm_div, div_pow, mul_div_assoc]
          gcongr
          rw [hRdef]
          linarith [norm_nonneg s]
  set m : ℕ := ((xiDivisor Ξ) u.val).toNat with hmdef
  have hZnn : (0 : ℤ) ≤ (xiDivisor Ξ) u.val := by exact_mod_cast (xiDivisor_nonneg Ξ) u.val
  have hmcast : ((m : ℤ) : ℝ) = ((xiDivisor Ξ) u.val : ℝ) := by
    rw [hmdef, Int.toNat_of_nonneg hZnn]
  have hmb : (m : ℝ) ≤ 4 * C * ‖u.val‖ ^ 2 := by
    have hlog : Real.log (‖u.val‖ + 2) ≤ 2 * ‖u.val‖ := by
      calc Real.log (‖u.val‖ + 2) ≤ (‖u.val‖ + 2) - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
        _ ≤ 2 * ‖u.val‖ := by linarith
    have hlognn : 0 ≤ Real.log (‖u.val‖ + 2) := Real.log_nonneg (by linarith)
    have hple : ‖u.val‖ + 2 ≤ 2 * ‖u.val‖ := by linarith
    calc (m : ℝ) = ((xiDivisor Ξ) u.val : ℝ) := by exact_mod_cast hmcast
      _ ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := (xiDivisor_le_of_count Ξ) hCount u
      _ = C * ((‖u.val‖ + 2) * Real.log (‖u.val‖ + 2)) := by ring
      _ ≤ C * ((2 * ‖u.val‖) * (2 * ‖u.val‖)) := by
          apply mul_le_mul_of_nonneg_left _ hCpos.le
          exact mul_le_mul hple hlog hlognn (by linarith)
      _ = 4 * C * ‖u.val‖ ^ 2 := by ring
  have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
    calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
      _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
      _ ≤ Real.exp (12 * C * R ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) := by
            rw [hδdef]; field_simp
          rw [hmd]
          calc 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [div_le_iff₀ (by positivity)]
                linarith [hmb]
            _ = 12 * C * R ^ 2 := by ring
  have hfactor : (xiFactor Ξ) u s
      = ((1 - s / u.val) * Complex.exp (s / u.val)) ^ m := rfl
  calc ‖(xiFactor Ξ) u s - 1‖
      = ‖((1 - s / u.val) * Complex.exp (s / u.val)) ^ m - 1‖ := by rw [hfactor]
    _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
    _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
        apply mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
        rw [hδdef]; field_simp
    _ = (3 * R ^ 2 * Real.exp (12 * C * R ^ 2)) * ((m : ℝ) / ‖u.val‖ ^ 2) := by ring
    _ = (3 * R ^ 2 * Real.exp (12 * C * R ^ 2)) * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2) := by
        rw [show ((m : ℝ)) = (((xiDivisor Ξ) u.val : ℤ) : ℝ) from by exact_mod_cast hmcast]

/-- The pointwise summability of the factor deviations. -/
lemma xiFactor_sub_one_summable (s : ℂ) :
    Summable (fun u : (XiZeros Ξ) => ‖(xiFactor Ξ) u s - 1‖) := by
  obtain ⟨W, hWpos, hbound⟩ := (xiFactor_sub_one_bound Ξ) s
  apply Summable.of_norm_bounded_eventually
    (g := fun u : (XiZeros Ξ) => W * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2))
    ((xiZeros_summable_divisor_inv_sq Ξ).mul_left W)
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset ((xiZeros_finite_norm_le Ξ) (max (2 * (‖s‖ + 1)) 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hbound u hN.le

/-- The product is entire (locally uniform limit of finite products; the η pattern). -/
lemma xiProduct_differentiable : Differentiable ℂ (xiProduct Ξ) := by
  intro z
  refine (((xiFactor_multipliableLocallyUniformlyOn Ξ).hasProdLocallyUniformlyOn.differentiableOn
    ?_ isOpen_univ z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z)))
  filter_upwards with F
  simpa [Finset.prod_fn] using
    DifferentiableOn.finset_prod (fun u _ => ((xiFactor_differentiable Ξ) u).differentiableOn)

/-- Off the zero set the product does not vanish. -/
lemma xiProduct_ne_zero {s : ℂ} (hs : Ξ s ≠ 0) : (xiProduct Ξ) s ≠ 0 := by
  have hne : ∀ u : (XiZeros Ξ), s ≠ u.val := fun u h => hs (h ▸ u.property)
  have hrw : (xiProduct Ξ) s = ∏' u : (XiZeros Ξ), (1 + ((xiFactor Ξ) u s - 1)) := by
    unfold xiProduct
    congr 1
    funext u
    ring
  rw [hrw]
  apply tprod_one_add_ne_zero_of_summable
  · intro u
    have h1 : (1 : ℂ) + ((xiFactor Ξ) u s - 1) = (xiFactor Ξ) u s := by ring
    rw [h1]
    exact (xiFactor_ne_zero Ξ) u (hne u)
  · exact (xiFactor_sub_one_summable Ξ) s

/-- The per-factor log-derivative: `logDeriv (E₁(·/u)^m) s = m·(1/(s−u) + 1/u)`. -/
lemma logDeriv_xiFactor (u : (XiZeros Ξ)) {s : ℂ} (hsu : s ≠ u.val) :
    logDeriv ((xiFactor Ξ) u) s = ((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) := by
  have hu0 : (u.val : ℂ) ≠ 0 := (xiZero_ne_zero Ξ) u
  have hZnn : (0 : ℤ) ≤ (xiDivisor Ξ) u.val := by exact_mod_cast (xiDivisor_nonneg Ξ) u.val
  set m : ℕ := ((xiDivisor Ξ) u.val).toNat with hmdef
  have hmcast : ((m : ℤ) : ℂ) = ((xiDivisor Ξ) u.val : ℂ) := by
    rw [hmdef, Int.toNat_of_nonneg hZnn]
  -- the base factor and its derivative
  set g : ℂ → ℂ := fun z => (1 - z / u.val) * Complex.exp (z / u.val) with hgdef
  have hgs : g s ≠ 0 :=
    mul_ne_zero ((one_sub_div_ne_zero Ξ) u hsu) (Complex.exp_ne_zero _)
  have hg' : HasDerivAt g (-(s / u.val ^ 2) * Complex.exp (s / u.val)) s := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - z / u.val) (-(1 / u.val)) s := by
      simpa using ((hasDerivAt_id s).div_const (u.val : ℂ)).const_sub 1
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z / u.val))
        (Complex.exp (s / u.val) * (1 / u.val)) s := by
      exact ((Complex.hasDerivAt_exp (s / u.val)).comp s
        ((hasDerivAt_id s).div_const (u.val : ℂ))).congr_deriv (by simp)
    have := h1.mul h2
    refine this.congr_deriv ?_
    field_simp
    ring
  -- logDeriv of the m-th power
  have hpow : HasDerivAt (fun z => g z ^ m) (m * g s ^ (m - 1) * (-(s / u.val ^ 2)
      * Complex.exp (s / u.val))) s := hg'.pow m
  have hxifac : (xiFactor Ξ) u = fun z => g z ^ m := rfl
  rw [hxifac, logDeriv, Pi.div_apply, hpow.deriv]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- m = 0: both sides vanish
    have hd0 : (((xiDivisor Ξ) u.val : ℤ) : ℂ) = 0 := by rw [← hmcast, hm0]; norm_num
    rw [hm0, hd0]
    simp
  · -- m ≥ 1: cancel g^{m−1}, then close the field algebra
    have hexp_ne : Complex.exp (s / u.val) ≠ 0 := Complex.exp_ne_zero _
    have hsub : (1 : ℂ) - s / u.val ≠ 0 := (one_sub_div_ne_zero Ξ) u hsu
    have hms : g s ^ m = g s ^ (m - 1) * g s := by
      rw [← pow_succ, Nat.sub_add_cancel hmpos]
    have hnum : (m : ℂ) * g s ^ (m - 1) * (-(s / u.val ^ 2) * Complex.exp (s / u.val))
        = g s ^ (m - 1) * ((m : ℂ) * (-(s / u.val ^ 2) * Complex.exp (s / u.val))) := by
      ring
    rw [hnum, hms, mul_div_mul_left _ _ (pow_ne_zero _ hgs), ← hmcast]
    have hgexp : g s = (1 - s / u.val) * Complex.exp (s / u.val) := rfl
    rw [hgexp]
    have hsu' : s - u.val ≠ 0 := sub_ne_zero.mpr hsu
    have hx : -s + (u.val : ℂ) ≠ 0 := by
      intro h
      exact hsu' (by linear_combination -h)
    push_cast
    field_simp
    ring

/-- **The engine half of S4′** — the log-derivative of the Hadamard product is the
zero sum, at every point off the zero set (`logDeriv_tprod_eq_tsum`'s fourth fire;
the summability rides `Σ m_ρ/‖ρ‖²` since `1/(s−ρ) + 1/ρ = s/(ρ(s−ρ))`). -/
lemma logDeriv_xiProduct {s : ℂ} (hs : Ξ s ≠ 0) :
    logDeriv (xiProduct Ξ) s
      = ∑' u : (XiZeros Ξ), (((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  classical
  have hne : ∀ u : (XiZeros Ξ), s ≠ u.val := fun u h => hs (h ▸ u.property)
  -- summability of the log-derivative terms
  have hm : Summable (fun u : (XiZeros Ξ) => logDeriv ((xiFactor Ξ) u) s) := by
    apply Summable.congr _ (fun u => ((logDeriv_xiFactor Ξ) u (hne u)).symm)
    -- Summable m·(1/(s−u)+1/u), bounded eventually by 2‖s‖·m/‖u‖²
    apply Summable.of_norm_bounded_eventually
      (g := fun u : (XiZeros Ξ) => (2 * ‖s‖) * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2))
      ((xiZeros_summable_divisor_inv_sq Ξ).mul_left (2 * ‖s‖))
    rw [Filter.eventually_cofinite]
    apply Set.Finite.subset ((xiZeros_finite_norm_le Ξ) (2 * ‖s‖ + 2))
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    by_contra hN
    push_neg at hN
    apply hu
    have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
    have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
    have hu0' : (u.val : ℂ) ≠ 0 := (xiZero_ne_zero Ξ) u
    -- collapse the two fractions and bound
    have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
      field_simp
      ring
    have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
      have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
        calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
          _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
      linarith [hN.le]
    have hZnn : (0 : ℝ) ≤ ((xiDivisor Ξ) u.val : ℝ) := (xiDivisor_nonneg Ξ) u.val
    calc ‖((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
        = ((xiDivisor Ξ) u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
          rw [norm_mul]
          congr 1
          rw [show (((xiDivisor Ξ) u.val : ℤ) : ℂ) = ((((xiDivisor Ξ) u.val : ℤ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hZnn]
      _ = ((xiDivisor Ξ) u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
          rw [hcollapse, norm_div, norm_mul]
      _ ≤ ((xiDivisor Ξ) u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
          apply mul_le_mul_of_nonneg_left _ hZnn
          apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
          exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
      _ = (2 * ‖s‖) * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2) := by
          field_simp
  -- fire the engine
  have h := logDeriv_tprod_eq_tsum (s := Set.univ) isOpen_univ (Set.mem_univ s)
    (f := fun u : (XiZeros Ξ) => (xiFactor Ξ) u)
    (fun u => (xiFactor_ne_zero Ξ) u (hne u))
    (fun u => ((xiFactor_differentiable Ξ) u).differentiableOn)
    hm
    (xiFactor_multipliableLocallyUniformlyOn Ξ)
    ((xiProduct_ne_zero Ξ) hs)
  have h2 : logDeriv (xiProduct Ξ) s = ∑' u : (XiZeros Ξ), logDeriv ((xiFactor Ξ) u) s := h
  rw [h2]
  exact tsum_congr fun u => (logDeriv_xiFactor Ξ) u (hne u)

-- ── Stage 2 bricks: the product's local structure at each zero ──

/-- The product splits off any single factor. -/
lemma xiProduct_split (u₀ : (XiZeros Ξ)) (s : ℂ) :
    (xiProduct Ξ) s = (xiFactor Ξ) u₀ s
      * ∏' u : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s := by
  have hms : Multipliable ((fun u : (XiZeros Ξ) => (xiFactor Ξ) u s) ∘ (↑) :
      ({u₀} : Set (XiZeros Ξ)) → ℂ) := by
    haveI : Finite ({u₀} : Set (XiZeros Ξ)) := (Set.finite_singleton u₀).to_subtype
    exact Multipliable.of_finite
  have hmc : Multipliable ((fun u : (XiZeros Ξ) => (xiFactor Ξ) u s) ∘ (↑) :
      ({u₀}ᶜ : Set (XiZeros Ξ)) → ℂ) := by
    have hnorm := ((xiFactor_sub_one_summable Ξ) s).subtype (({u₀}ᶜ : Set (XiZeros Ξ)))
    have h2 : Summable (fun v : ({u₀}ᶜ : Set (XiZeros Ξ)) => (xiFactor Ξ) v.val s - 1) :=
      hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by simp only [Function.comp_apply]; ring
  have h := Multipliable.tprod_mul_tprod_compl (f := fun u : (XiZeros Ξ) => (xiFactor Ξ) u s) hms hmc
  calc (xiProduct Ξ) s = ∏' u : (XiZeros Ξ), (xiFactor Ξ) u s := rfl
    _ = (∏' u : ({u₀} : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s)
        * ∏' u : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s := h.symm
    _ = (xiFactor Ξ) u₀ s * ∏' u : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s := by
        rw [show (∏' u : ({u₀} : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s) = (xiFactor Ξ) u₀ s from
          tprod_singleton u₀ (fun u : (XiZeros Ξ) => (xiFactor Ξ) u s)]

/-- The complementary product does not vanish at the omitted zero. -/
lemma xiProduct_rest_ne_zero (u₀ : (XiZeros Ξ)) :
    (∏' u : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val u₀.val) ≠ 0 := by
  have hrw : (∏' u : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val u₀.val)
      = ∏' u : ({u₀}ᶜ : Set (XiZeros Ξ)), (1 + ((xiFactor Ξ) u.val u₀.val - 1)) := by
    exact tprod_congr fun u => by ring
  rw [hrw]
  apply tprod_one_add_ne_zero_of_summable
  · intro u
    have hvne : u.val ≠ u₀ := fun h => u.property (Set.mem_singleton_iff.mpr h)
    have hne : u₀.val ≠ u.val.val := (Subtype.val_injective.ne hvne).symm
    have h1 : (1 : ℂ) + ((xiFactor Ξ) u.val u₀.val - 1) = (xiFactor Ξ) u.val u₀.val := by ring
    rw [h1]
    exact (xiFactor_ne_zero Ξ) u.val hne
  · have hs := ((xiFactor_sub_one_summable Ξ) u₀.val).subtype ({u₀}ᶜ : Set (XiZeros Ξ))
    exact hs.congr fun u => rfl

/-- The omitted factor in explicit unit form: `(xiFactor Ξ) u₀ s = (s−u₀)^m · unit(s)^m`. -/
lemma xiFactor_eq_pow_mul_unit (u₀ : (XiZeros Ξ)) (s : ℂ) :
    (xiFactor Ξ) u₀ s = (s - u₀.val) ^ ((xiDivisor Ξ) u₀.val).toNat
      * ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ ((xiDivisor Ξ) u₀.val).toNat := by
  unfold xiFactor
  rw [← mul_pow]
  congr 1
  have hu := (xiZero_ne_zero Ξ) u₀
  field_simp
  ring

/-- The S3b M-test, generalized to an arbitrary subfamily of zeros: the product over
any `S : Set (XiZeros Ξ)` converges locally uniformly on ℂ. -/
theorem xiFactor_multipliableLocallyUniformlyOn_subtype (S : Set (XiZeros Ξ)) :
    MultipliableLocallyUniformlyOn (fun v : S => (xiFactor Ξ) v.val) Set.univ := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  have hfun : (fun v : S => (xiFactor Ξ) v.val)
      = fun v : S => fun s => 1 + ((xiFactor Ξ) v.val s - 1) := by
    funext v s; ring
  rw [hfun]
  refine ⟨fun s => ∏' v : S, (1 + ((xiFactor Ξ) v.val s - 1)), ?_⟩
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _hKsub hcK
  obtain ⟨r, hr⟩ := hcK.isBounded.subset_closedBall 0
  set R : ℝ := max r 1 with hRdef
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := by
    intro x hx
    have := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left r 1)
  set W : ℝ := 3 * R ^ 2 * Real.exp (12 * C * R ^ 2) with hWdef
  have hsum : Summable (fun v : S => W * (((xiDivisor Ξ) v.val.val : ℝ) / ‖v.val.val‖ ^ 2)) := by
    have h0 := ((xiZeros_summable_divisor_inv_sq Ξ).mul_left W).subtype S
    exact h0.congr fun v => rfl
  set N : ℝ := max (2 * R) 2 with hNdef
  refine Summable.hasProdUniformlyOn_one_add hcK hsum ?_ ?_
  · -- cofinite M-test bound on the subfamily
    rw [Filter.eventually_cofinite]
    have hfin : {v : S | ‖v.val.val‖ ≤ N}.Finite := by
      have h1 : {v : S | ‖v.val.val‖ ≤ N}
          = Subtype.val ⁻¹' {u : (XiZeros Ξ) | ‖u.val‖ ≤ N} := rfl
      rw [h1]
      exact ((xiZeros_finite_norm_le Ξ) N).preimage Subtype.val_injective.injOn
    apply Set.Finite.subset hfin
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    by_contra hN
    push_neg at hN
    apply hv
    intro x hx
    have hNu : N ≤ ‖v.val.val‖ := hN.le
    have hu2 : (2 : ℝ) ≤ ‖v.val.val‖ := le_trans (le_max_right (2 * R) 2) hNu
    have huR : 2 * R ≤ ‖v.val.val‖ := le_trans (le_max_left (2 * R) 2) hNu
    have hu0 : (0 : ℝ) < ‖v.val.val‖ := lt_of_lt_of_le two_pos hu2
    have hxu : ‖x / v.val.val‖ ≤ 1 := by
      rw [norm_div, div_le_one hu0]
      calc ‖x‖ ≤ R := hKR x hx
        _ ≤ 2 * R := by linarith
        _ ≤ ‖v.val.val‖ := huR
    set δ : ℝ := 3 * R ^ 2 / ‖v.val.val‖ ^ 2 with hδdef
    have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
    have hδb : ‖(1 - x / v.val.val) * Complex.exp (x / v.val.val) - 1‖ ≤ δ := by
      calc ‖(1 - x / v.val.val) * Complex.exp (x / v.val.val) - 1‖
          ≤ 3 * ‖x / v.val.val‖ ^ 2 := norm_E1_sub_one_le hxu
        _ ≤ δ := by
            rw [hδdef, norm_div, div_pow, mul_div_assoc]
            gcongr
            exact hKR x hx
    set m : ℕ := ((xiDivisor Ξ) v.val.val).toNat with hmdef
    have hZnn : (0 : ℤ) ≤ (xiDivisor Ξ) v.val.val := by exact_mod_cast (xiDivisor_nonneg Ξ) v.val.val
    have hmcast : ((m : ℤ) : ℝ) = ((xiDivisor Ξ) v.val.val : ℝ) := by
      rw [hmdef, Int.toNat_of_nonneg hZnn]
    have hmb : (m : ℝ) ≤ 4 * C * ‖v.val.val‖ ^ 2 := by
      have hlog : Real.log (‖v.val.val‖ + 2) ≤ 2 * ‖v.val.val‖ := by
        calc Real.log (‖v.val.val‖ + 2) ≤ (‖v.val.val‖ + 2) - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
          _ ≤ 2 * ‖v.val.val‖ := by linarith
      have hlognn : 0 ≤ Real.log (‖v.val.val‖ + 2) := Real.log_nonneg (by linarith)
      have hple : ‖v.val.val‖ + 2 ≤ 2 * ‖v.val.val‖ := by linarith
      calc (m : ℝ) = ((xiDivisor Ξ) v.val.val : ℝ) := by exact_mod_cast hmcast
        _ ≤ C * (‖v.val.val‖ + 2) * Real.log (‖v.val.val‖ + 2) :=
            (xiDivisor_le_of_count Ξ) hCount v.val
        _ = C * ((‖v.val.val‖ + 2) * Real.log (‖v.val.val‖ + 2)) := by ring
        _ ≤ C * ((2 * ‖v.val.val‖) * (2 * ‖v.val.val‖)) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul hple hlog hlognn (by linarith)
        _ = 4 * C * ‖v.val.val‖ ^ 2 := by ring
    have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
      calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
        _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
        _ ≤ Real.exp (12 * C * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2) := by
              rw [hδdef]; field_simp
            rw [hmd]
            calc 3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  linarith [hmb]
              _ = 12 * C * R ^ 2 := by ring
    have hfactor : (xiFactor Ξ) v.val x
        = ((1 - x / v.val.val) * Complex.exp (x / v.val.val)) ^ m := rfl
    calc ‖(xiFactor Ξ) v.val x - 1‖
        = ‖((1 - x / v.val.val) * Complex.exp (x / v.val.val)) ^ m - 1‖ := by rw [hfactor]
      _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
      _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
          rw [hδdef]; field_simp
      _ = W * ((m : ℝ) / ‖v.val.val‖ ^ 2) := by rw [hWdef]; ring
      _ = W * (((xiDivisor Ξ) v.val.val : ℝ) / ‖v.val.val‖ ^ 2) := by
          rw [show ((m : ℝ)) = (((xiDivisor Ξ) v.val.val : ℤ) : ℝ) from by exact_mod_cast hmcast]
  · intro v
    apply Continuous.continuousOn
    unfold xiFactor
    fun_prop

/-- The complementary product is entire. -/
lemma xiProduct_rest_differentiable (u₀ : (XiZeros Ξ)) :
    Differentiable ℂ (fun s => ∏' v : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s) := by
  intro z
  have hM := (xiFactor_multipliableLocallyUniformlyOn_subtype Ξ) ({u₀}ᶜ : Set (XiZeros Ξ))
  refine ((hM.hasProdLocallyUniformlyOn.differentiableOn
    ?_ isOpen_univ z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z)))
  filter_upwards with F
  simpa [Finset.prod_fn] using
    DifferentiableOn.finset_prod
      (fun v _ => ((xiFactor_differentiable Ξ) v.val).differentiableOn)

/-- ξ is not locally identically zero anywhere (identity theorem against ξ(0) = ½). -/
lemma xi_analyticOrderAt_ne_top (z : ℂ) : analyticOrderAt Ξ z ≠ ⊤ := by
  intro htop
  have hev : Ξ =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
  have hall : Set.EqOn Ξ 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w _ => (xi_differentiable Ξ).analyticAt w) isPreconnected_univ
      (Set.mem_univ z) hev
  have h0 := hall (Set.mem_univ (0 : ℂ))
  rw [(xi_zero Ξ)] at h0
  norm_num at h0

/-- **ξ's local factorization at each zero**: `ξ =ᶠ (s−u₀)^m • A` with `A` analytic
and nonvanishing at `u₀`, where `m = (xiDivisor Ξ) u₀` — the divisor IS the local order. -/
lemma xi_locally_eq_pow_smul (u₀ : (XiZeros Ξ)) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A u₀.val ∧ A u₀.val ≠ 0 ∧
      ∀ᶠ s in nhds u₀.val, Ξ s = (s - u₀.val) ^ ((xiDivisor Ξ) u₀.val).toNat • A s := by
  have hA : AnalyticAt ℂ Ξ u₀.val := (xi_differentiable Ξ).analyticAt u₀.val
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((xi_analyticOrderAt_ne_top Ξ) u₀.val)
  have hmeroU : MeromorphicOn Ξ (Set.univ : Set ℂ) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  have hdiv : (xiDivisor Ξ) u₀.val = (n : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      hA.meromorphicOrderAt_eq, ← hn]
    rfl
  have htn : ((xiDivisor Ξ) u₀.val).toNat = n := by rw [hdiv]; exact Int.toNat_natCast n
  obtain ⟨g, hg, hg0, hev⟩ := (hA.analyticOrderAt_eq_natCast).mp hn.symm
  exact ⟨g, hg, hg0, by rw [htn]; exact hev⟩

/-- **The product's global factorization at each zero, unit exhibited**:
`P(s) = (s−u₀)^m · [unit(s)^m · rest(s)]` for every `s`. -/
lemma xiProduct_eq_pow_mul (u₀ : (XiZeros Ξ)) (s : ℂ) :
    (xiProduct Ξ) s = (s - u₀.val) ^ ((xiDivisor Ξ) u₀.val).toNat
      * (((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ ((xiDivisor Ξ) u₀.val).toNat
        * ∏' v : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s) := by
  rw [(xiProduct_split Ξ) u₀ s, (xiFactor_eq_pow_mul_unit Ξ) u₀ s]
  ring

/-- The product's unit bracket is analytic at the zero. -/
lemma xiProduct_unit_analyticAt (u₀ : (XiZeros Ξ)) :
    AnalyticAt ℂ (fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val))
        ^ ((xiDivisor Ξ) u₀.val).toNat
      * ∏' v : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s) u₀.val := by
  apply AnalyticAt.mul
  · apply Differentiable.analyticAt
    fun_prop
  · exact ((xiProduct_rest_differentiable Ξ) u₀).analyticAt u₀.val

/-- The product's unit bracket does not vanish at the zero. -/
lemma xiProduct_unit_ne_zero (u₀ : (XiZeros Ξ)) :
    ((-1 / u₀.val) * Complex.exp (u₀.val / u₀.val)) ^ ((xiDivisor Ξ) u₀.val).toNat
      * (∏' v : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val u₀.val) ≠ 0 := by
  apply mul_ne_zero
  · apply pow_ne_zero
    apply mul_ne_zero
    · have := (xiZero_ne_zero Ξ) u₀
      simp [this]
    · exact Complex.exp_ne_zero _
  · exact (xiProduct_rest_ne_zero Ξ) u₀

/-- The zero set of ξ is countable (a countable union of the finite ball slices). -/
lemma xiZeroSet_countable : {z : ℂ | Ξ z = 0}.Countable := by
  have h : {z : ℂ | Ξ z = 0} = ⋃ n : ℕ, Subtype.val '' {u : (XiZeros Ξ) | ‖u.val‖ ≤ n} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, ⟨z, hz⟩, hn, rfl⟩
    · rintro ⟨n, u, _, rfl⟩
      exact u.property
  rw [h]
  exact Set.countable_iUnion fun n => (((xiZeros_finite_norm_le Ξ) n).image _).countable

/-- `h = logDeriv ξ − logDeriv P` is born meromorphic. -/
lemma logDeriv_sub_meromorphicOn :
    MeromorphicOn (logDeriv Ξ - logDeriv (xiProduct Ξ)) Set.univ := by
  have h1 : MeromorphicOn Ξ Set.univ :=
    fun z _ => ((xi_differentiable Ξ).analyticAt z).meromorphicAt
  have h2 : MeromorphicOn (xiProduct Ξ) Set.univ :=
    fun z _ => ((xiProduct_differentiable Ξ).analyticAt z).meromorphicAt
  exact h1.logDeriv.sub h2.logDeriv

/-- Off the zero set, `h` is analytic. -/
lemma logDeriv_sub_analyticAt {s : ℂ} (hs : Ξ s ≠ 0) :
    AnalyticAt ℂ (logDeriv Ξ - logDeriv (xiProduct Ξ)) s := by
  have hP := (xiProduct_ne_zero Ξ) hs
  have h1 : AnalyticAt ℂ (logDeriv Ξ) s :=
    (((xi_differentiable Ξ).analyticAt s).deriv).div ((xi_differentiable Ξ).analyticAt s) hs
  have h2 : AnalyticAt ℂ (logDeriv (xiProduct Ξ)) s :=
    (((xiProduct_differentiable Ξ).analyticAt s).deriv).div
      ((xiProduct_differentiable Ξ).analyticAt s) hP
  exact h1.sub h2

/-- The shifted-power log-derivative: `logDeriv ((·−a)^m) s = m/(s−a)` for `s ≠ a`. -/
lemma logDeriv_pow_sub {a s : ℂ} (m : ℕ) (hs : s ≠ a) :
    logDeriv (fun z => (z - a) ^ m) s = m / (s - a) := by
  have hcomp : (fun z : ℂ => (z - a) ^ m) = (· ^ m) ∘ (· - a) := rfl
  rw [hcomp, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
  have hd : deriv (· - a) s = 1 := by
    simpa using deriv_sub_const (f := fun z : ℂ => z) (c := a)
  rw [hd, mul_one]

/-- **The pole cancellation**: at every zero, `h` has nonnegative order — the
`m/(s−u₀)` poles of the two log-derivatives cancel through the matching
factorizations. -/
lemma logDeriv_sub_orderAt_nonneg (u₀ : (XiZeros Ξ)) :
    0 ≤ meromorphicOrderAt (logDeriv Ξ - logDeriv (xiProduct Ξ)) u₀.val := by
  classical
  obtain ⟨A, hA, hA0, hAev⟩ := (xi_locally_eq_pow_smul Ξ) u₀
  set m : ℕ := ((xiDivisor Ξ) u₀.val).toNat with hm
  set G : ℂ → ℂ := fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ m
      * ∏' v : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s with hGdef
  have hGan : AnalyticAt ℂ G u₀.val := (xiProduct_unit_analyticAt Ξ) u₀
  have hG0 : G u₀.val ≠ 0 := (xiProduct_unit_ne_zero Ξ) u₀
  have hPfun : (xiProduct Ξ) = fun s => (s - u₀.val) ^ m * G s :=
    funext fun s => (xiProduct_eq_pow_mul Ξ) u₀ s
  have hGdiff : Differentiable ℂ G := by
    rw [hGdef]
    exact (Differentiable.pow (by fun_prop) m).mul ((xiProduct_rest_differentiable Ξ) u₀)
  have hAev0 : ∀ᶠ s in nhds u₀.val, A s ≠ 0 := hA.continuousAt.eventually_ne hA0
  have hGev0 : ∀ᶠ s in nhds u₀.val, G s ≠ 0 := hGan.continuousAt.eventually_ne hG0
  -- the identity h = logDeriv A − logDeriv G on a punctured neighborhood
  have hkey : (logDeriv Ξ - logDeriv (xiProduct Ξ))
      =ᶠ[nhdsWithin u₀.val {u₀.val}ᶜ] (logDeriv A - logDeriv G) := by
    have hAloc : ∀ᶠ s in nhds u₀.val,
        Ξ =ᶠ[nhds s] fun z => (z - u₀.val) ^ m • A z := hAev.eventually_nhds
    filter_upwards [nhdsWithin_le_nhds hAloc, nhdsWithin_le_nhds hAev0,
      nhdsWithin_le_nhds hGev0, nhdsWithin_le_nhds hA.eventually_analyticAt,
      self_mem_nhdsWithin] with s hxi hAs hGs hAan hne
    have hsne : s ≠ u₀.val := hne
    have hpow_ne : (s - u₀.val) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hsne)
    -- ξ side
    have hld_xi : logDeriv Ξ s = m / (s - u₀.val) + logDeriv A s := by
      have h1 : logDeriv Ξ s = logDeriv (fun z => (z - u₀.val) ^ m • A z) s := by
        unfold logDeriv
        rw [Pi.div_apply, Pi.div_apply, hxi.deriv_eq, hxi.self_of_nhds]
      rw [h1]
      have hsmul : (fun z => (z - u₀.val) ^ m • A z)
          = fun z => (z - u₀.val) ^ m * A z := by
        funext z; rw [smul_eq_mul]
      rw [hsmul, logDeriv_mul s hpow_ne hAs (by fun_prop) hAan.differentiableAt,
        logDeriv_pow_sub m hsne]
    -- P side
    have hld_P : logDeriv (xiProduct Ξ) s = m / (s - u₀.val) + logDeriv G s := by
      rw [hPfun, logDeriv_mul (f := fun z => (z - u₀.val) ^ m) (g := G) s hpow_ne hGs
        (by fun_prop) (hGdiff s), logDeriv_pow_sub m hsne]
    simp only [Pi.sub_apply]
    rw [hld_xi, hld_P]
    ring
  rw [meromorphicOrderAt_congr hkey]
  have han : AnalyticAt ℂ (logDeriv A - logDeriv G) u₀.val := by
    have h1 : AnalyticAt ℂ (logDeriv A) u₀.val := (hA.deriv).div hA hA0
    have h2 : AnalyticAt ℂ (logDeriv G) u₀.val := (hGan.deriv).div hGan hG0
    exact h1.sub h2
  exact han.meromorphicOrderAt_nonneg

/-- `h` has nonnegative order at every point of ℂ. -/
lemma logDeriv_sub_orderAt_nonneg_all (z : ℂ) :
    0 ≤ meromorphicOrderAt (logDeriv Ξ - logDeriv (xiProduct Ξ)) z := by
  by_cases hz : Ξ z = 0
  · exact (logDeriv_sub_orderAt_nonneg Ξ) ⟨z, hz⟩
  · exact ((logDeriv_sub_analyticAt Ξ) hz).meromorphicOrderAt_nonneg

/-- **The entire extension of `logDeriv ξ − logDeriv P`** — the normal-form
representative of the born-meromorphic difference. -/
noncomputable def logDerivDiff : ℂ → ℂ :=
  toMeromorphicNFOn (logDeriv Ξ - logDeriv (xiProduct Ξ)) Set.univ

/-- The extension is entire (nonnegative divisor ⟺ analytic, on the NF representative). -/
lemma logDerivDiff_analyticOnNhd : AnalyticOnNhd ℂ (logDerivDiff Ξ) Set.univ := by
  unfold logDerivDiff
  have hNF : MeromorphicNFOn
      (toMeromorphicNFOn (logDeriv Ξ - logDeriv (xiProduct Ξ)) Set.univ) Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn _ _
  rw [← hNF.divisor_nonneg_iff_analyticOnNhd,
    MeromorphicOn.divisor_of_toMeromorphicNFOn (logDeriv_sub_meromorphicOn Ξ)]
  intro z
  simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    MeromorphicOn.divisor_apply (logDeriv_sub_meromorphicOn Ξ) (Set.mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr ((logDeriv_sub_orderAt_nonneg_all Ξ) z)

/-- Off the zero set, the extension IS the difference of the log-derivatives. -/
lemma logDerivDiff_eq_off_zeros {s : ℂ} (hs : Ξ s ≠ 0) :
    (logDerivDiff Ξ) s = logDeriv Ξ s - logDeriv (xiProduct Ξ) s := by
  have han := (logDeriv_sub_analyticAt Ξ) hs
  have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    (logDeriv_sub_meromorphicOn Ξ) (Set.mem_univ s)
  have h2 : toMeromorphicNFAt (logDeriv Ξ - logDeriv (xiProduct Ξ)) s
      = (logDeriv Ξ - logDeriv (xiProduct Ξ)) :=
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt
  have h3 : (logDerivDiff Ξ) s = toMeromorphicNFAt (logDeriv Ξ - logDeriv (xiProduct Ξ)) s s := by
    have := h1.self_of_nhds
    exact this
  rw [h3, h2]
  rfl

/-- The log-derivative of `e^{Bz}` is `B`. -/
lemma logDeriv_exp_mul (B s : ℂ) : logDeriv (fun z => Complex.exp (B * z)) s = B := by
  have h : (fun z : ℂ => Complex.exp (B * z)) = Complex.exp ∘ (fun z => B * z) := rfl
  rw [h, logDeriv_comp (by fun_prop) (by fun_prop)]
  have h1 : logDeriv Complex.exp (B * s) = 1 := by
    rw [logDeriv_apply, Complex.deriv_exp, div_self (Complex.exp_ne_zero _)]
  have h2 : deriv (fun z : ℂ => B * z) s = B := by
    simpa using ((hasDerivAt_id s).const_mul B).deriv
  rw [h1, h2, one_mul]

/-- **S4 given constancy — the assembly.** If the entire extension of
`logDeriv ξ − logDeriv P` is constant, the Hadamard factorization follows:
`logDeriv_eqOn_iff` on the zero-free set hands proportionality, and the identity
theorem extends it to all of ℂ. -/
lemma xi_eq_exp_mul_xiProduct_of_const
    (hconst : ∃ B : ℂ, ∀ s : ℂ, (logDerivDiff Ξ) s = B) :
    ∃ A B : ℂ, ∀ s : ℂ, Ξ s = Complex.exp (A + B * s) * (xiProduct Ξ) s := by
  classical
  obtain ⟨B, hB⟩ := hconst
  set U : Set ℂ := {s : ℂ | Ξ s ≠ 0} with hUdef
  have hUopen : IsOpen U := by
    rw [hUdef]
    exact (xi_differentiable Ξ).continuous.isOpen_preimage _ isOpen_ne
  have hUconn : IsPreconnected U := by
    have h1 : U = {z : ℂ | Ξ z = 0}ᶜ := by
      rw [hUdef]; ext z; simp
    rw [h1]
    have hpath := (xiZeroSet_countable Ξ).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    exact hpath.isConnected.isPreconnected
  set g : ℂ → ℂ := fun s => Complex.exp (B * s) * (xiProduct Ξ) s with hgdef
  have hgd : Differentiable ℂ g := by
    rw [hgdef]
    exact (Differentiable.mul (by fun_prop) (xiProduct_differentiable Ξ))
  have hfn : ∀ s ∈ U, Ξ s ≠ 0 := fun s hs => hs
  have hgn : ∀ s ∈ U, g s ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.exp_ne_zero _) ((xiProduct_ne_zero Ξ) hs)
  have heq : Set.EqOn (logDeriv Ξ) (logDeriv g) U := by
    intro s hs
    have h1 : logDeriv g s = B + logDeriv (xiProduct Ξ) s := by
      rw [hgdef,
        logDeriv_mul (f := fun z => Complex.exp (B * z)) (g := (xiProduct Ξ)) s
          (Complex.exp_ne_zero _) ((xiProduct_ne_zero Ξ) hs)
          (by fun_prop) ((xiProduct_differentiable Ξ) s),
        logDeriv_exp_mul]
    have h2 : logDeriv Ξ s = (logDerivDiff Ξ) s + logDeriv (xiProduct Ξ) s := by
      rw [(logDerivDiff_eq_off_zeros Ξ) hs]; ring
    rw [h2, hB s, h1]
  have hiff := logDeriv_eqOn_iff
    ((xi_differentiable Ξ).differentiableOn) (hgd.differentiableOn) hUopen hUconn hgn hfn
  obtain ⟨c, hc0, hcg⟩ := hiff.mp heq
  -- 2 is off the zero set (nontrivial zeros live in the open strip)
  have hU2 : (2 : ℂ) ∈ U := by
    rw [hUdef]
    simp only [Set.mem_setOf_eq, Ne]
    intro h2
    have h3 := ((xi_strip Ξ) 2 h2).2
    norm_num at h3
  have hev : Ξ =ᶠ[nhds 2] (fun s => c * g s) := by
    filter_upwards [hUopen.mem_nhds hU2] with s hs
    simpa [smul_eq_mul] using hcg hs
  have hxian : AnalyticOnNhd ℂ Ξ Set.univ := fun z _ => (xi_differentiable Ξ).analyticAt z
  have hcgan : AnalyticOnNhd ℂ (fun s => c * g s) Set.univ := fun z _ =>
    Differentiable.analyticAt (hgd.const_mul c) z
  have hall : Set.EqOn Ξ (fun s => c * g s) Set.univ :=
    hxian.eqOn_of_preconnected_of_eventuallyEq hcgan isPreconnected_univ
      (Set.mem_univ 2) hev
  refine ⟨Complex.log c, B, fun s => ?_⟩
  have hs := hall (Set.mem_univ s)
  rw [hs, hgdef]
  rw [Complex.exp_add, Complex.exp_log hc0]
  ring

/-- ξ's meromorphic order at a zero is its divisor. -/
lemma xi_meromorphicOrderAt (u₀ : (XiZeros Ξ)) :
    meromorphicOrderAt Ξ u₀.val = (((xiDivisor Ξ) u₀.val).toNat : ℤ) := by
  have hA : AnalyticAt ℂ Ξ u₀.val := (xi_differentiable Ξ).analyticAt u₀.val
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((xi_analyticOrderAt_ne_top Ξ) u₀.val)
  have hmeroU : MeromorphicOn Ξ (Set.univ : Set ℂ) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  have hdiv : (xiDivisor Ξ) u₀.val = (n : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hA.meromorphicOrderAt_eq, ← hn, hdiv]
  rfl

/-- The shifted power has meromorphic order `m` at its base point. -/
lemma meromorphicOrderAt_pow_sub (a : ℂ) (m : ℕ) :
    meromorphicOrderAt (fun z : ℂ => (z - a) ^ m) a = (m : ℤ) := by
  have hA : AnalyticAt ℂ (fun z : ℂ => (z - a) ^ m) a := by fun_prop
  rw [hA.meromorphicOrderAt_eq]
  have h : analyticOrderAt (fun z : ℂ => (z - a) ^ m) a = (m : ℕ∞) := by
    rw [hA.analyticOrderAt_eq_natCast]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, by
      filter_upwards with z
      simp⟩
  rw [h]
  rfl

/-- The product's meromorphic order at each zero is the divisor. -/
lemma xiProduct_meromorphicOrderAt (u₀ : (XiZeros Ξ)) :
    meromorphicOrderAt (xiProduct Ξ) u₀.val = (((xiDivisor Ξ) u₀.val).toNat : ℤ) := by
  set m : ℕ := ((xiDivisor Ξ) u₀.val).toNat with hm
  set G : ℂ → ℂ := fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ m
      * ∏' v : ({u₀}ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s with hGdef
  have hGan : AnalyticAt ℂ G u₀.val := (xiProduct_unit_analyticAt Ξ) u₀
  have hG0 : G u₀.val ≠ 0 := (xiProduct_unit_ne_zero Ξ) u₀
  have hPfun : (xiProduct Ξ) = fun s => (s - u₀.val) ^ m * G s :=
    funext fun s => (xiProduct_eq_pow_mul Ξ) u₀ s
  rw [hPfun]
  have hbridge : (fun s => (s - u₀.val) ^ m * G s)
      = (fun z : ℂ => (z - u₀.val) ^ m) * G := rfl
  rw [hbridge,
    meromorphicOrderAt_mul
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z - u₀.val) ^ m) u₀.val).meromorphicAt
      hGan.meromorphicAt,
    meromorphicOrderAt_pow_sub]
  have hGord : meromorphicOrderAt G u₀.val = 0 := by
    rw [hGan.meromorphicOrderAt_eq]
    have h0 : analyticOrderAt G u₀.val = 0 := by
      rw [analyticOrderAt_eq_zero]
      exact Or.inr hG0
    rw [h0]
    rfl
  rw [hGord, add_zero]

/-- The quotient ξ/P has meromorphic order ZERO at every point. -/
lemma xi_div_xiProduct_orderAt (z : ℂ) :
    meromorphicOrderAt (fun s => Ξ s / (xiProduct Ξ) s) z = 0 := by
  have hxA : AnalyticAt ℂ Ξ z := (xi_differentiable Ξ).analyticAt z
  have hPA : AnalyticAt ℂ (xiProduct Ξ) z := (xiProduct_differentiable Ξ).analyticAt z
  have hdiv : (fun s => Ξ s / (xiProduct Ξ) s) = fun s => Ξ s * ((xiProduct Ξ) s)⁻¹ := by
    funext s; rw [div_eq_mul_inv]
  have hbridge : (fun s => Ξ s * ((xiProduct Ξ) s)⁻¹) = Ξ * (xiProduct Ξ)⁻¹ := rfl
  rw [hdiv, hbridge, meromorphicOrderAt_mul hxA.meromorphicAt hPA.meromorphicAt.inv,
    meromorphicOrderAt_inv]
  by_cases hz : Ξ z = 0
  · rw [(xi_meromorphicOrderAt Ξ) ⟨z, hz⟩, (xiProduct_meromorphicOrderAt Ξ) ⟨z, hz⟩]
    simp
  · have h1 : meromorphicOrderAt Ξ z = 0 := by
      rw [hxA.meromorphicOrderAt_eq]
      have : analyticOrderAt Ξ z = 0 := by
        rw [analyticOrderAt_eq_zero]; exact Or.inr hz
      rw [this]; rfl
    have h2 : meromorphicOrderAt (xiProduct Ξ) z = 0 := by
      rw [hPA.meromorphicOrderAt_eq]
      have : analyticOrderAt (xiProduct Ξ) z = 0 := by
        rw [analyticOrderAt_eq_zero]
        exact Or.inr ((xiProduct_ne_zero Ξ) hz)
      rw [this]; rfl
    rw [h1, h2]
    simp

/-- The raw quotient is meromorphic. -/
lemma xi_div_xiProduct_meromorphicOn :
    MeromorphicOn (fun s => Ξ s / (xiProduct Ξ) s) Set.univ := by
  have h1 : MeromorphicOn Ξ Set.univ :=
    fun z _ => ((xi_differentiable Ξ).analyticAt z).meromorphicAt
  have h2 : MeromorphicOn (xiProduct Ξ) Set.univ :=
    fun z _ => ((xiProduct_differentiable Ξ).analyticAt z).meromorphicAt
  exact h1.div h2

/-- **The Hadamard quotient** — the entire, nowhere-vanishing normal-form
representative of ξ/P. -/
noncomputable def xiQuotient : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => Ξ s / (xiProduct Ξ) s) Set.univ

/-- The quotient's order is zero everywhere (transported through the NF agreement). -/
lemma xiQuotient_orderAt (z : ℂ) : meromorphicOrderAt (xiQuotient Ξ) z = 0 := by
  have hagree := (xi_div_xiProduct_meromorphicOn Ξ).toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ z)
  rw [show (xiQuotient Ξ) = toMeromorphicNFOn (fun s => Ξ s / (xiProduct Ξ) s) Set.univ from rfl,
    meromorphicOrderAt_congr hagree]
  exact (xi_div_xiProduct_orderAt Ξ) z

/-- The quotient is entire. -/
lemma xiQuotient_analyticAt (z : ℂ) : AnalyticAt ℂ (xiQuotient Ξ) z := by
  have hNF : MeromorphicNFOn (xiQuotient Ξ) Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have := (hNF (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt
  exact this.mp (by rw [(xiQuotient_orderAt Ξ)])

/-- The quotient never vanishes. -/
lemma xiQuotient_ne_zero (z : ℂ) : (xiQuotient Ξ) z ≠ 0 := by
  have hNF : MeromorphicNFOn (xiQuotient Ξ) Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  exact ((hNF (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff).mp ((xiQuotient_orderAt Ξ) z)

/-- Off the zero set, the quotient IS ξ/P. -/
lemma xiQuotient_eq_off_zeros {s : ℂ} (hs : Ξ s ≠ 0) :
    (xiQuotient Ξ) s = Ξ s / (xiProduct Ξ) s := by
  have han : AnalyticAt ℂ (fun z => Ξ z / (xiProduct Ξ) z) s := by
    exact ((xi_differentiable Ξ).analyticAt s).div
      ((xiProduct_differentiable Ξ).analyticAt s) ((xiProduct_ne_zero Ξ) hs)
  have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    (xi_div_xiProduct_meromorphicOn Ξ) (Set.mem_univ s)
  have h2 : toMeromorphicNFAt (fun z => Ξ z / (xiProduct Ξ) z) s
      = (fun z => Ξ z / (xiProduct Ξ) z) :=
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt
  have h3 : (xiQuotient Ξ) s = toMeromorphicNFAt (fun z => Ξ z / (xiProduct Ξ) z) s s :=
    h1.self_of_nhds
  rw [h3, h2]

/-- `2` is not a zero of ξ (nontrivial zeros live in the open strip). -/
lemma xi_two_ne_zero : Ξ 2 ≠ 0 := by
  intro h2
  have h3 := ((xi_strip Ξ) 2 h2).2
  norm_num at h3

/-- **(d2) — the wire**: the log-derivative of the Hadamard quotient IS the entire
extension of `logDeriv ξ − logDeriv P` (identity theorem from the zero-free set). -/
lemma logDeriv_xiQuotient_eq : logDeriv (xiQuotient Ξ) = (logDerivDiff Ξ) := by
  have hUopen : IsOpen {s : ℂ | Ξ s ≠ 0} :=
    (xi_differentiable Ξ).continuous.isOpen_preimage _ isOpen_ne
  have hlQ : AnalyticOnNhd ℂ (logDeriv (xiQuotient Ξ)) Set.univ := fun z _ =>
    (((xiQuotient_analyticAt Ξ) z).deriv).div ((xiQuotient_analyticAt Ξ) z) ((xiQuotient_ne_zero Ξ) z)
  have hev : logDeriv (xiQuotient Ξ) =ᶠ[nhds 2] (logDerivDiff Ξ) := by
    filter_upwards [hUopen.mem_nhds (xi_two_ne_zero Ξ)] with s hs
    have hPne := (xiProduct_ne_zero Ξ) hs
    have hevQ : (xiQuotient Ξ) =ᶠ[nhds s] fun z => Ξ z / (xiProduct Ξ) z := by
      filter_upwards [hUopen.mem_nhds hs] with z hz
      exact (xiQuotient_eq_off_zeros Ξ) hz
    have h1 : logDeriv (xiQuotient Ξ) s = logDeriv (fun z => Ξ z / (xiProduct Ξ) z) s := by
      unfold logDeriv
      rw [Pi.div_apply, Pi.div_apply, hevQ.deriv_eq, hevQ.self_of_nhds]
    rw [h1,
      logDeriv_div (f := Ξ) (g := (xiProduct Ξ)) s hs hPne
        ((xi_differentiable Ξ) s) ((xiProduct_differentiable Ξ) s),
      (logDerivDiff_eq_off_zeros Ξ) hs]
  have hall := hlQ.eqOn_of_preconnected_of_eventuallyEq (logDerivDiff_analyticOnNhd Ξ)
    isPreconnected_univ (Set.mem_univ 2) hev
  funext s
  exact hall (Set.mem_univ s)

open Metric
/-- Elementary: `e^{−2x} ≤ 1 − x` on `[0, ½]` — from `(1−x)(1+2x) = 1+x−2x² ≥ 1`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1 - x := by
  have he : 1 + 2*x ≤ Real.exp (2*x) := by
    have := Real.add_one_le_exp (2*x)
    linarith
  have h1 : 1 ≤ (1 - x) * Real.exp (2*x) := by
    calc (1:ℝ) ≤ (1 - x) * (1 + 2*x) := by nlinarith
      _ ≤ (1 - x) * Real.exp (2*x) := by
          apply mul_le_mul_of_nonneg_left he (by linarith)
  have hepos : (0:ℝ) < Real.exp (2*x) := Real.exp_pos _
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ hepos]
  linarith [h1]

/-- Far-factor root bound: for `‖z‖ ≤ 1/3`, `‖(1−z)e^z‖ ≥ e^{−6‖z‖²}`. -/
lemma norm_E1_ge {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    Real.exp (-(6 * ‖z‖^2)) ≤ ‖(1 - z) * Complex.exp z‖ := by
  have h1 : ‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖^2 :=
    norm_E1_sub_one_le (by linarith)
  have h2 : 1 - 3*‖z‖^2 ≤ ‖(1 - z) * Complex.exp z‖ := by
    have h3 : ‖(1:ℂ)‖ - ‖(1 - z) * Complex.exp z‖ ≤ ‖(1:ℂ) - (1 - z) * Complex.exp z‖ :=
      norm_sub_norm_le _ _
    rw [norm_one] at h3
    have h4 : ‖(1:ℂ) - (1 - z) * Complex.exp z‖ = ‖(1 - z) * Complex.exp z - 1‖ :=
      norm_sub_rev _ _
    linarith [h4 ▸ h3]
  have h5 : Real.exp (-(2 * (3*‖z‖^2))) ≤ 1 - 3*‖z‖^2 := by
    apply exp_neg_two_mul_le_one_sub (by positivity)
    nlinarith [norm_nonneg z]
  calc Real.exp (-(6*‖z‖^2)) = Real.exp (-(2*(3*‖z‖^2))) := by ring_nf
    _ ≤ 1 - 3*‖z‖^2 := h5
    _ ≤ ‖(1 - z) * Complex.exp z‖ := h2

/-- **The far-factor lower bound**: `‖(xiFactor Ξ) v s‖ ≥ e^{−6m‖s/v‖²}` when
`‖s/v‖ ≤ 1/3`. -/
lemma norm_xiFactor_ge (v : (XiZeros Ξ)) (s : ℂ) (h : ‖s / (v.val : ℂ)‖ ≤ 1/3) :
    Real.exp (-(6 * (((xiDivisor Ξ) v.val).toNat : ℝ) * ‖s / (v.val : ℂ)‖^2))
      ≤ ‖(xiFactor Ξ) v s‖ := by
  rw [xiFactor, norm_pow]
  have h1 := norm_E1_ge h
  calc Real.exp (-(6 * (((xiDivisor Ξ) v.val).toNat : ℝ) * ‖s / (v.val : ℂ)‖^2))
      = (Real.exp (-(6 * ‖s / (v.val : ℂ)‖^2))) ^ ((xiDivisor Ξ) v.val).toNat := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ ‖(1 - s / (v.val : ℂ)) * Complex.exp (s / (v.val : ℂ))‖
          ^ ((xiDivisor Ξ) v.val).toNat := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le h1

/-- The exact telescope: `a(n) = (2n+4)·2⁻ⁿ` has `a(n) − a(n+1) = (n+1)·2⁻ⁿ`. -/
lemma tail_geom_sum_eq (n₀ : ℕ) : ∀ N : ℕ, n₀ ≤ N →
    ∑ n ∈ Finset.Icc n₀ N, ((n : ℝ) + 1) * (1/2)^n
      = (2*(n₀:ℝ) + 4) * (1/2)^n₀ - (2*(N:ℝ) + 6) * (1/2)^(N+1) := by
  refine Nat.le_induction ?_ ?_
  · rw [Finset.Icc_self, Finset.sum_singleton, pow_succ]
    ring
  · intro N hN ih
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [pow_succ, pow_succ]
    ring

/-- The tail of the bucket series is controlled by its first term's budget. -/
lemma tail_geom_sum_le (n₀ N : ℕ) :
    ∑ n ∈ Finset.Icc n₀ N, ((n : ℝ) + 1) * (1/2)^n
      ≤ (2*(n₀:ℝ) + 4) * (1/2)^n₀ := by
  by_cases h : n₀ ≤ N
  · rw [tail_geom_sum_eq n₀ N h]
    have hpos : (0:ℝ) ≤ (2*(N:ℝ) + 6) * (1/2)^(N+1) := by positivity
    linarith
  · push_neg at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **The far-tail sum bound (Stage A2)**: the divisor-weighted inverse-square sum
over zeros beyond radius `3r` decays like `log r / r` — the dyadic-shell bucket
comparison with the telescoped tail. -/
lemma xiZeros_tail_sum_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ r : ℝ, 2 ≤ r → ∀ F : Finset (XiZeros Ξ),
      (∀ v ∈ F, 3*r < ‖v.val‖) →
      ∑ v ∈ F, ((xiDivisor Ξ) v.val : ℝ) / ‖v.val‖ ^ 2 ≤ C₃ * Real.log r / r := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball Ξ)
  have hnorm_ge : ∀ u : (XiZeros Ξ), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set σf : (XiZeros Ξ) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : (XiZeros Ξ), 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros Ξ), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  refine ⟨40 * B * C * Real.log 2, by positivity, ?_⟩
  intro r hr F hF
  have hrpos : (0:ℝ) < r := by linarith
  have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [Finset.sum_empty]
    positivity
  set n₀ : ℕ := Nat.log 2 ⌊3*r⌋₊ with hn₀def
  -- every far zero lands in a bucket ≥ n₀
  have hfar_bucket : ∀ u ∈ F, n₀ ≤ σf u := by
    intro u hu
    apply Nat.log_mono_right
    apply Nat.floor_mono
    linarith [hF u hu]
  -- 2^n₀ > r  (so (1/2)^n₀ ≤ 1/r)
  have hfl3r : (6:ℕ) ≤ ⌊3*r⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have h2n₀_gt : r < (2:ℝ) ^ n₀ := by
    have h1 : (⌊3*r⌋₊ : ℝ) < 2 ^ (n₀ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊3*r⌋₊
      exact_mod_cast this
    have h2 : 3*r - 1 < (⌊3*r⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (3*r)
      have hfl := Nat.floor_le (by positivity : (0:ℝ) ≤ 3*r)
      linarith [Nat.lt_floor_add_one (3*r)]
    rw [pow_succ] at h1
    nlinarith
  have hhalf : ((1:ℝ)/2) ^ n₀ ≤ 1 / r := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le hrpos h2n₀_gt.le
  -- n₀ ≤ 6 log r
  have hn₀_le : (n₀ : ℝ) ≤ 6 * Real.log r := by
    have h2n₀ : (2:ℝ) ^ n₀ ≤ 3 * r := by
      have h1 : (2:ℕ) ^ n₀ ≤ ⌊3*r⌋₊ := Nat.pow_log_le_self 2 (by omega)
      calc (2:ℝ) ^ n₀ = ((2^n₀ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊3*r⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ 3*r := Nat.floor_le (by positivity)
    have hlog : (n₀:ℝ) * Real.log 2 ≤ Real.log (3*r) := by
      calc (n₀:ℝ) * Real.log 2 = Real.log ((2:ℝ)^n₀) := (Real.log_pow 2 n₀).symm
        _ ≤ Real.log (3*r) := Real.log_le_log (by positivity) h2n₀
    have hlog3r : Real.log (3*r) = Real.log 3 + Real.log r :=
      Real.log_mul (by norm_num) hrpos.ne'
    have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
      calc Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
            push_cast; ring
    have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hlog2half : (1:ℝ)/2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    nlinarith [hlog, hlog3r, hlog3, hlog2r, hlog2half, hlogr]
  -- the mass bound per bucket (mirror of the summability proof)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor Ξ) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball Ξ) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  -- N: the top occupied bucket
  set N : ℕ := (F.image σf).max' (hFne.image σf) with hNdef
  have himg_sub : F.image σf ⊆ Finset.Icc n₀ N := by
    intro n hn
    rw [Finset.mem_Icc]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨hfar_bucket u hu, Finset.le_max' _ _ hn⟩
  -- assemble
  calc ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) ((xiDivisor_nonneg Ξ) u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor Ξ) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (2 * B * C * Real.log 2) * (((n:ℝ) + 1) * (1/2)^n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : ((1:ℝ)/4)^n * 2^(n+1) = 2 * (1/2)^n := by
          rw [pow_succ, show ((1:ℝ)/4) = (1/2)*(1/2) by norm_num, mul_pow]
          have hone : ((1:ℝ)/2)^n * 2^n = 1 := by
            rw [← mul_pow]; norm_num
          calc ((1:ℝ)/2)^n * (1/2)^n * (2^n * 2)
              = ((1/2:ℝ)^n * 2^n) * ((1/2)^n * 2) := by ring
            _ = 2 * (1/2)^n := by rw [hone]; ring
        linear_combination (B * C * ((n:ℝ)+1) * Real.log 2) * hpow
    _ = (2 * B * C * Real.log 2) * ∑ n ∈ F.image σf, (((n:ℝ) + 1) * (1/2)^n) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * B * C * Real.log 2) * ∑ n ∈ Finset.Icc n₀ N, (((n:ℝ) + 1) * (1/2)^n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        intro n _ _
        positivity
    _ ≤ (2 * B * C * Real.log 2) * ((2*(n₀:ℝ) + 4) * (1/2)^n₀) := by
        apply mul_le_mul_of_nonneg_left (tail_geom_sum_le n₀ N) (by positivity)
    _ ≤ (2 * B * C * Real.log 2) * ((20 * Real.log r) * (1/r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (2*(n₀:ℝ) + 4) ≤ 20 * Real.log r := by
          have h4 : (4:ℝ) ≤ 8 * Real.log r := by
            have := Real.log_two_gt_d9
            have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
            nlinarith
          linarith [hn₀_le]
        have hhalfpos : (0:ℝ) ≤ ((1:ℝ)/2)^n₀ := by positivity
        calc (2*(n₀:ℝ) + 4) * (1/2)^n₀ ≤ (20 * Real.log r) * (1/2)^n₀ := by
              apply mul_le_mul_of_nonneg_right h1 hhalfpos
          _ ≤ (20 * Real.log r) * (1/r) := by
              apply mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = 40 * B * C * Real.log 2 * Real.log r / r := by
        field_simp
        ring

/-- The general finite split: `P(s) = (∏ over F) · (∏' over Fᶜ)`. -/
lemma xiProduct_split_finset (F : Finset (XiZeros Ξ)) (s : ℂ) :
    (xiProduct Ξ) s = (∏ v ∈ F, (xiFactor Ξ) v s)
      * ∏' v : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s := by
  have hms : Multipliable ((fun u : (XiZeros Ξ) => (xiFactor Ξ) u s) ∘ (↑) :
      (↑F : Set (XiZeros Ξ)) → ℂ) := by
    haveI : Finite (↑F : Set (XiZeros Ξ)) := F.finite_toSet.to_subtype
    exact Multipliable.of_finite
  have hmc : Multipliable ((fun u : (XiZeros Ξ) => (xiFactor Ξ) u s) ∘ (↑) :
      ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)) → ℂ) := by
    have hnorm := ((xiFactor_sub_one_summable Ξ) s).subtype ((↑F : Set (XiZeros Ξ))ᶜ)
    have h2 : Summable (fun v : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)) =>
        (xiFactor Ξ) v.val s - 1) := hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by simp only [Function.comp_apply]; ring
  have h := Multipliable.tprod_mul_tprod_compl
    (f := fun u : (XiZeros Ξ) => (xiFactor Ξ) u s) hms hmc
  calc (xiProduct Ξ) s = ∏' u : (XiZeros Ξ), (xiFactor Ξ) u s := rfl
    _ = (∏' u : (↑F : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s)
        * ∏' u : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s := h.symm
    _ = (∏ v ∈ F, (xiFactor Ξ) v s)
        * ∏' u : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) u.val s := by
        congr 1
        exact Finset.tprod_subtype F (fun u : (XiZeros Ξ) => (xiFactor Ξ) u s)

/-- **(d3) Stage A3 — the far-product lower bound**: for `‖s‖ ≤ r`, the product over
the zeros beyond `3r` is at least `exp(−C₄·r·log r)`. Every finite partial product
carries the uniform bound (the per-factor bound + the tail sum), and the `HasProd`
limit inherits it. -/
lemma norm_tprod_far_ge :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ r : ℝ, 2 ≤ r → ∀ s : ℂ, ‖s‖ ≤ r →
      ∀ F : Finset (XiZeros Ξ), (∀ v : (XiZeros Ξ), v ∉ F → 3*r < ‖v.val‖) →
      Real.exp (-(C₄ * r * Real.log r))
        ≤ ‖∏' v : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s‖ := by
  classical
  obtain ⟨C₃, hC₃pos, hC₃⟩ := (xiZeros_tail_sum_le Ξ)
  refine ⟨6 * C₃, by positivity, ?_⟩
  intro r hr s hs F hF
  have hrpos : (0:ℝ) < r := by linarith
  have hmc : Multipliable (fun v : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)) =>
      (xiFactor Ξ) v.val s) := by
    have hnorm := ((xiFactor_sub_one_summable Ξ) s).subtype ((↑F : Set (XiZeros Ξ))ᶜ)
    have h2 : Summable (fun v : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)) =>
        (xiFactor Ξ) v.val s - 1) := hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by ring
  obtain ⟨L, hL⟩ := hmc
  rw [hL.tprod_eq]
  have hT : Filter.Tendsto
      (fun G : Finset ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)) =>
        ∏ v ∈ G, (xiFactor Ξ) v.val s) Filter.atTop (nhds L) := hL
  apply ge_of_tendsto hT.norm
  filter_upwards with G
  -- the far property for members of G
  have hGfar : ∀ v : ((↑F : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), 3*r < ‖(v.val.val : ℂ)‖ := by
    intro v
    exact hF v.val v.property
  -- the tail-sum bound over G's image
  have himgfar : ∀ w ∈ G.image Subtype.val, 3*r < ‖(w : (XiZeros Ξ)).val‖ := by
    intro w hw
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
    exact hGfar g
  have htail := hC₃ r hr (G.image Subtype.val) himgfar
  have hnatcast : ∀ w : (XiZeros Ξ), (((xiDivisor Ξ) w.val).toNat : ℝ) = ((xiDivisor Ξ) w.val : ℝ) := by
    intro w
    exact_mod_cast Int.toNat_of_nonneg
      (by exact_mod_cast (xiDivisor_nonneg Ξ) w.val : (0:ℤ) ≤ (xiDivisor Ξ) w.val)
  have htail' : ∑ w ∈ G.image Subtype.val, (((xiDivisor Ξ) w.val).toNat : ℝ) / ‖w.val‖^2
      ≤ C₃ * Real.log r / r := by
    have heq : (∑ w ∈ G.image Subtype.val, (((xiDivisor Ξ) w.val).toNat : ℝ) / ‖w.val‖^2)
        = ∑ w ∈ G.image Subtype.val, ((xiDivisor Ξ) w.val : ℝ) / ‖w.val‖^2 :=
      Finset.sum_congr rfl fun w _ => by rw [hnatcast w]
    rw [heq]; exact htail
  -- Σ over G of the weighted squares ≤ 6C₃·r·log r
  have hsum : ∑ v ∈ G, 6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
      ≤ 6 * C₃ * r * Real.log r := by
    have hstep : ∀ v ∈ G, 6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
        ≤ 6 * r^2 * ((((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) := by
      intro v _
      have hvpos : (0:ℝ) < ‖(v.val.val : ℂ)‖ := by linarith [hGfar v]
      have hs2 : ‖s‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [norm_div, div_pow]
      rw [show 6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ) * (‖s‖^2 / ‖(v.val.val : ℂ)‖^2)
            = 6 * ((((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) * ‖s‖^2 by ring,
          show 6 * r^2 * ((((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2)
            = 6 * ((((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) * r^2 by ring]
      apply mul_le_mul_of_nonneg_left hs2 (by positivity)
    have himg : ∑ w ∈ G.image Subtype.val, (((xiDivisor Ξ) w.val).toNat : ℝ) / ‖w.val‖^2
        = ∑ v ∈ G, (((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2 :=
      Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)
    calc ∑ v ∈ G, 6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
        ≤ ∑ v ∈ G, 6 * r^2 * ((((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) :=
          Finset.sum_le_sum hstep
      _ = 6 * r^2 * ∑ v ∈ G, ((((xiDivisor Ξ) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) := by
          rw [Finset.mul_sum]
      _ = 6 * r^2 * ∑ w ∈ G.image Subtype.val,
            (((xiDivisor Ξ) w.val).toNat : ℝ) / ‖w.val‖^2 := by rw [himg]
      _ ≤ 6 * r^2 * (C₃ * Real.log r / r) := by
          apply mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = 6 * C₃ * r * Real.log r := by field_simp
  -- the per-factor bound applies (‖s/v‖ ≤ 1/3)
  have hfactor : ∀ v ∈ G,
      Real.exp (-(6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2))
        ≤ ‖(xiFactor Ξ) v.val s‖ := by
    intro v _
    apply (norm_xiFactor_ge Ξ)
    rw [norm_div, div_le_iff₀ (by linarith [hGfar v] : (0:ℝ) < ‖(v.val.val : ℂ)‖)]
    calc ‖s‖ ≤ r := hs
      _ = (1/3) * (3*r) := by ring
      _ ≤ (1/3) * ‖(v.val.val : ℂ)‖ := by
          apply mul_le_mul_of_nonneg_left (hGfar v).le (by norm_num)
  -- assemble: uniform bound on every partial product
  calc Real.exp (-(6 * C₃ * r * Real.log r))
      ≤ Real.exp (-(∑ v ∈ G, 6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ)
          * ‖s / (v.val.val : ℂ)‖^2)) := by
        apply Real.exp_le_exp.mpr
        exact neg_le_neg hsum
    _ = ∏ v ∈ G, Real.exp (-(6 * (((xiDivisor Ξ) v.val.val).toNat : ℝ)
          * ‖s / (v.val.val : ℂ)‖^2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ ∏ v ∈ G, ‖(xiFactor Ξ) v.val s‖ := by
        apply Finset.prod_le_prod
        · intro v _; positivity
        · exact hfactor
    _ = ‖∏ v ∈ G, (xiFactor Ξ) v.val s‖ := (norm_prod _ _).symm

/-- **(d3) Stage C prerequisite — the near-sum bound**: the divisor-weighted
inverse-first-power sum over zeros within `6r` grows like `log² r` — the bucket
comparison where the geometric factors cancel per shell. -/
lemma xiZeros_near_sum_le :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ r : ℝ, 2 ≤ r → ∀ F : Finset (XiZeros Ξ),
      (∀ v ∈ F, ‖v.val‖ ≤ 6*r) →
      ∑ v ∈ F, ((xiDivisor Ξ) v.val : ℝ) / ‖v.val‖ ≤ C₆ * (Real.log r)^2 := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball Ξ)
  have hnorm_ge : ∀ u : (XiZeros Ξ), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set σf : (XiZeros Ξ) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  -- 2^σf ≤ ‖u‖ for occupied buckets (σf ≥ 1); shared by hpoint and himg_sub
  have h2sig : ∀ u : (XiZeros Ξ), 0 < σf u → (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
    intro u h1
    have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
    have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
      intro hfl
      rw [hfl, Nat.log_zero_right] at h1'
      exact absurd h1' (lt_irrefl 0)
    have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ := Nat.pow_log_le_self 2 hfl_ne
    calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
  -- pointwise domination at FIRST power: 1/‖u‖ ≤ B·(1/2)^σf
  have hpoint : ∀ u : (XiZeros Ξ), 1 / ‖u.val‖ ≤ B * (1/2 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀pos (hnorm_ge u)
        _ ≤ B := by rw [hBdef]; linarith
    · calc 1 / ‖u.val‖ ≤ 1 / (2 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) (h2sig u h1)
        _ = (1/2 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/2 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros Ξ), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  refine ⟨288 * B * C * Real.log 2, by positivity, ?_⟩
  intro r hr F hF
  have hrpos : (0 : ℝ) < r := by linarith
  have hlogr : (0 : ℝ) < Real.log r := Real.log_pos (by linarith)
  set M : ℕ := ⌊8 * Real.log r⌋₊ with hMdef
  have hM_le : (M : ℝ) ≤ 8 * Real.log r := by
    rw [hMdef]; exact Nat.floor_le (by positivity)
  have hM1_le : (M : ℝ) + 1 ≤ 12 * Real.log r := by
    have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    linarith [hM_le, hlog2r, Real.log_two_gt_d9]
  -- the mass bound per bucket (verbatim from the summability proof, weight-independent)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor Ξ) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball Ξ) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  -- occupied buckets sit in range (M+1) with M = ⌊8 log r⌋₊
  have himg_sub : F.image σf ⊆ Finset.range (M + 1) := by
    intro n hn
    rw [Finset.mem_range]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    suffices h : σf u ≤ M by omega
    rw [hMdef]
    apply Nat.le_floor
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, Nat.cast_zero]; positivity
    · have h6r : ‖u.val‖ ≤ 6 * r := hF u hu
      have hlog : (σf u : ℝ) * Real.log 2 ≤ Real.log (6 * r) := by
        calc (σf u : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (σf u)) :=
              (Real.log_pow 2 (σf u)).symm
          _ ≤ Real.log (6 * r) := Real.log_le_log (by positivity) (le_trans (h2sig u h1) h6r)
      have hlog6r : Real.log (6 * r) = Real.log 6 + Real.log r :=
        Real.log_mul (by norm_num) hrpos.ne'
      have hlog6 : Real.log 6 ≤ 3 * Real.log r := by
        have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
        have h68 : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        have h8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
        linarith
      have hσnn : (0 : ℝ) ≤ (σf u : ℝ) := Nat.cast_nonneg _
      have hlog2half : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hkey : (σf u : ℝ) * Real.log 2 ≤ 4 * Real.log r := by
        rw [hlog6r] at hlog
        linarith [hlog, hlog6]
      nlinarith [hkey, hlog2half, hσnn]
  -- the linear-in-n bucket series over range (M+1) is ≤ 144 (log r)²
  have hsum_le : ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) ≤ 144 * (Real.log r) ^ 2 := by
    calc ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1)
        ≤ ∑ n ∈ Finset.range (M + 1), ((M : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_range] at hn
          have hnM : (n : ℝ) ≤ (M : ℝ) := by
            have : n ≤ M := by omega
            exact_mod_cast this
          linarith
      _ = ((M : ℝ) + 1) * ((M : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (12 * Real.log r) * (12 * Real.log r) :=
          mul_le_mul hM1_le hM1_le (by positivity) (by positivity)
      _ = 144 * (Real.log r) ^ 2 := by ring
  -- assemble: bucket comparison, geometric factors cancel per shell
  calc ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖
      ≤ ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) * (B * (1/2 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) ((xiDivisor_nonneg Ξ) u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor Ξ) u.val : ℝ) * (B * (1/2 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/2 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/2 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (2 * B * C * Real.log 2) * ((n : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : ((1 : ℝ) / 2) ^ n * 2 ^ (n + 1) = 2 := by
          rw [pow_succ]
          have hone : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc ((1 : ℝ) / 2) ^ n * (2 ^ n * 2) = (((1 : ℝ) / 2) ^ n * 2 ^ n) * 2 := by ring
            _ = 2 := by rw [hone]; ring
        linear_combination (B * C * ((n : ℝ) + 1) * Real.log 2) * hpow
    _ ≤ ∑ n ∈ Finset.range (M + 1), (2 * B * C * Real.log 2) * ((n : ℝ) + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        intro n _ _
        positivity
    _ = (2 * B * C * Real.log 2) * ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * B * C * Real.log 2) * (144 * (Real.log r) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 288 * B * C * Real.log 2 * (Real.log r) ^ 2 := by ring

/-- The count of ξ-zeros collected in a finite set of modulus `≤ R` (with `R ≥ 2`)
is at most `C·R·log R`: the count bridge `(card_le_of_zeros_in_ball Ξ)`, transported
along the injection `Subtype.val : (XiZeros Ξ) → ℂ`. -/
lemma card_xiZeros_le {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (Z : Finset (XiZeros Ξ))
    (hZ : ∀ v ∈ Z, ‖v.val‖ ≤ R) :
    (Z.card : ℝ) ≤ C * R * Real.log R := by
  classical
  have hGz : ∀ z ∈ Z.image Subtype.val, Ξ z = 0 := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact v.property
  have hGR : ∀ z ∈ Z.image Subtype.val, ‖z‖ ≤ R := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hZ v hv
  have hG := (card_le_of_zeros_in_ball Ξ) hCount hR (Z.image Subtype.val) hGz hGR
  exact (congrArg Nat.cast (Finset.card_image_of_injective Z Subtype.val_injective).symm).trans_le hG

/-- **(d3) Stage B — the good radius**: every dyadic window `[r, 2r]` contains a
radius `R` whose distance to EVERY zero's modulus is at least `c₅/log r` — the
pigeonhole on the zero count. -/
lemma exists_good_radius :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ r : ℝ, 2 ≤ r →
      ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
        ∀ v : (XiZeros Ξ), c₅ / Real.log r ≤ |‖v.val‖ - R| := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  set c5 : ℝ := 1 / (2 * (4 * C + 1)) with hc5def
  have h4C1 : (0:ℝ) < 2 * (4 * C + 1) := by nlinarith [hCpos]
  have hc5pos : 0 < c5 := by rw [hc5def]; exact div_pos one_pos h4C1
  refine ⟨c5, hc5pos, ?_⟩
  intro r hr
  have hrpos : (0:ℝ) < r := by linarith
  have hr1 : (1:ℝ) < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  -- `1 ≤ r · log r` (since `r ≥ 2` and `log 2 > 0.69`)
  have hrlogr : (1:ℝ) ≤ r * Real.log r := by
    have hl2 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hgt : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith [hlogr, hr, hl2, hgt]
  -- finite zero set of modulus `≤ 2r`, its cardinality `N`
  have hZfin := (xiZeros_finite_norm_le Ξ) (2*r)
  set Z : Finset (XiZeros Ξ) := hZfin.toFinset with hZset
  have hZmem : ∀ v : (XiZeros Ξ), v ∈ Z ↔ ‖v.val‖ ≤ 2*r := by
    intro v
    rw [hZset]
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  set N : ℕ := Z.card with hNdef
  -- count bound `N ≤ 4 C r log r`
  have hNbound : (N:ℝ) ≤ 4 * C * r * Real.log r := by
    have h1 : (N:ℝ) ≤ C * (2*r) * Real.log (2*r) := by
      rw [hNdef]
      exact (card_xiZeros_le Ξ) hCount (by linarith) Z (fun v hv => (hZmem v).mp hv)
    have h2r : Real.log (2*r) ≤ 2 * Real.log r := by
      rw [Real.log_mul (by norm_num) hrpos.ne']
      have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
      linarith
    have hCr : 0 ≤ C * (2*r) := by positivity
    calc (N:ℝ) ≤ C * (2*r) * Real.log (2*r) := h1
      _ ≤ C * (2*r) * (2 * Real.log r) := mul_le_mul_of_nonneg_left h2r hCr
      _ = 4 * C * r * Real.log r := by ring
  have hNp1 : (N:ℝ) + 1 ≤ (4*C+1) * r * Real.log r := by
    have hexp : (4*C+1)*r*Real.log r = 4*C*r*Real.log r + r*Real.log r := by ring
    rw [hexp]; linarith [hNbound, hrlogr]
  -- `K` buckets of width `w` over `[r, 2r]`
  set K : ℕ := N + 1 with hKdef
  have hKpos : 0 < K := Nat.succ_pos N
  have hKRpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast hKpos
  have hKcast : (K:ℝ) = (N:ℝ) + 1 := by rw [hKdef]; push_cast; ring
  set w : ℝ := r / (K:ℝ) with hwdef
  have hwpos : 0 < w := by rw [hwdef]; exact div_pos hrpos hKRpos
  have hKw : (K:ℝ) * w = r := by
    rw [hwdef, mul_comm, div_mul_cancel₀ r hKRpos.ne']
  have hw2 : w / 2 = r / (2 * (K:ℝ)) := by rw [hwdef]; ring
  have h2K : (0:ℝ) < 2 * (K:ℝ) := mul_pos (by norm_num) hKRpos
  -- `c₅ / log r ≤ w/2`
  have hc5w : c5 / Real.log r ≤ w / 2 := by
    rw [hw2, hc5def, div_le_div_iff₀ hlogr h2K]
    rw [hKcast, div_mul_eq_mul_div, one_mul, div_le_iff₀ h4C1]
    nlinarith [hNp1]
  -- pigeonhole: an unhit bucket `js`
  have hlt : (Z.image (fun v => ⌊(‖v.val‖ - r) / w⌋₊)).card
      < (Finset.range K).card := by
    rw [Finset.card_range]
    have h1 : (Z.image (fun v => ⌊(‖v.val‖ - r) / w⌋₊)).card ≤ N := by
      rw [hNdef]; exact Finset.card_image_le
    omega
  obtain ⟨js, hjsrange, hjsnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hjsrange
  have hjsN : (js:ℝ) ≤ (N:ℝ) := by
    have : js ≤ N := by omega
    exact_mod_cast this
  have hnothit : ∀ v : (XiZeros Ξ), v ∈ Z → ⌊(‖v.val‖ - r) / w⌋₊ ≠ js := by
    intro v hv heq
    exact hjsnot (Finset.mem_image.mpr ⟨v, hv, heq⟩)
  -- the good radius `R` = center of bucket `js`
  set R : ℝ := r + (js:ℝ) * w + w / 2 with hRdef
  have hjw_nonneg : 0 ≤ (js:ℝ) * w := mul_nonneg (Nat.cast_nonneg js) hwpos.le
  have hj1K : (js:ℝ) + 1 ≤ (K:ℝ) := by rw [hKcast]; linarith [hjsN]
  have hjw_ub : (js:ℝ)*w + w ≤ r := by
    have h := mul_le_mul_of_nonneg_right hj1K hwpos.le
    rw [hKw] at h
    calc (js:ℝ)*w + w = ((js:ℝ)+1)*w := by ring
      _ ≤ r := h
  have hRub2 : R ≤ 2*r - w/2 := by rw [hRdef]; linarith [hjw_ub]
  have hRub : R ≤ 2*r := by linarith [hRub2, hwpos]
  have hRlb2 : r + w/2 ≤ R := by rw [hRdef]; linarith [hjw_nonneg]
  have hRlb : r ≤ R := by linarith [hRlb2, hwpos]
  refine ⟨R, hRlb, hRub, ?_⟩
  intro v
  refine le_trans hc5w ?_
  by_cases hlo_r : ‖v.val‖ < r
  · -- Case B: modulus below the window
    rw [abs_of_nonpos (by linarith [hRlb] : ‖v.val‖ - R ≤ 0)]
    linarith [hRlb2]
  · push_neg at hlo_r
    by_cases hhi_r : ‖v.val‖ ≤ 2*r
    · -- Case C: modulus inside the window, lands in a bucket `≠ js`
      have hvZ : v ∈ Z := (hZmem v).mpr hhi_r
      set j : ℕ := ⌊(‖v.val‖ - r) / w⌋₊ with hjdef
      have hjne : j ≠ js := by rw [hjdef]; exact hnothit v hvZ
      have ht0 : 0 ≤ (‖v.val‖ - r) / w := div_nonneg (by linarith) hwpos.le
      have hlo : r + (j : ℝ) * w ≤ ‖v.val‖ := by
        have h2 : (j : ℝ) ≤ (‖v.val‖ - r)/w := by rw [hjdef]; exact Nat.floor_le ht0
        have h4 : (j : ℝ) * w ≤ ((‖v.val‖ - r)/w) * w :=
          mul_le_mul_of_nonneg_right h2 hwpos.le
        rw [div_mul_cancel₀ (‖v.val‖ - r) hwpos.ne'] at h4
        linarith [h4]
      have hhi : ‖v.val‖ ≤ r + ((j : ℝ) + 1) * w := by
        have h2 : (‖v.val‖ - r)/w < (j : ℝ) + 1 := by
          rw [hjdef]; exact Nat.lt_floor_add_one _
        have h4 : ((‖v.val‖ - r)/w) * w < ((j : ℝ)+1) * w :=
          mul_lt_mul_of_pos_right h2 hwpos
        rw [div_mul_cancel₀ (‖v.val‖ - r) hwpos.ne'] at h4
        linarith [h4]
      rcases lt_trichotomy j js with hlt' | heq' | hgt'
      · -- `j < js`: modulus sits to the left of the center
        have hc : (j : ℝ) + 1 ≤ (js : ℝ) := by
          have h : j + 1 ≤ js := hlt'
          exact_mod_cast h
        have hprod : ((j:ℝ)+1)*w ≤ (js:ℝ)*w :=
          mul_le_mul_of_nonneg_right hc hwpos.le
        rw [abs_of_nonpos (by linarith [hhi, hprod, hRdef, hwpos] : ‖v.val‖ - R ≤ 0)]
        linarith [hhi, hprod, hRdef, hwpos]
      · exact absurd heq' hjne
      · -- `j > js`: modulus sits to the right of the center
        have hc : (js : ℝ) + 1 ≤ (j : ℝ) := by
          have h : js + 1 ≤ j := hgt'
          exact_mod_cast h
        have hprod : ((js:ℝ)+1)*w ≤ (j:ℝ)*w :=
          mul_le_mul_of_nonneg_right hc hwpos.le
        have hEB : ((js:ℝ)+1)*w = (js:ℝ)*w + w := by ring
        rw [abs_of_nonneg (by linarith [hlo, hprod, hRdef, hwpos, hEB] : 0 ≤ ‖v.val‖ - R)]
        linarith [hlo, hprod, hRdef, hwpos, hEB]
    · push_neg at hhi_r
      -- Case A: modulus above the window
      rw [abs_of_nonneg (by linarith [hRub] : 0 ≤ ‖v.val‖ - R)]
      linarith [hRub2]

/-- **(d3) Stage D — the assembly**: on good balls the Hadamard quotient obeys
`exp(C₈·r·log²r)`. The sphere estimate splits P at the `6r` boundary (far: A3;
near: B's gap + C's sum + the S3a mass), divides ξ's growth by it, and the
maximum principle carries the sphere bound into the ball. -/
lemma xiQuotient_growth_on_good_balls :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ r : ℝ, 2 ≤ r → ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖(xiQuotient Ξ) z‖ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
  classical
  obtain ⟨Cξ, hCξpos, hCξ⟩ := (xi_growth Ξ)
  obtain ⟨C₄, hC₄pos, hC₄⟩ := (norm_tprod_far_ge Ξ)
  obtain ⟨C₆, hC₆pos, hC₆⟩ := (xiZeros_near_sum_le Ξ)
  obtain ⟨c₅o, hc₅poso, hc₅o⟩ := (exists_good_radius Ξ)
  obtain ⟨CN, hCNpos, hCN⟩ := (xi_zeroCount Ξ)
  -- normalize the gap constant into (0, 1]
  set c₅ : ℝ := min c₅o 1 with hc₅def
  have hc₅pos : (0:ℝ) < c₅ := lt_min hc₅poso one_pos
  have hc₅le1 : c₅ ≤ 1 := min_le_right _ _
  set L : ℝ := Real.log (1 / c₅) with hLdef
  have hL0 : (0:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_nonneg
    rw [le_div_iff₀ hc₅pos, one_mul]
    exact hc₅le1
  set C₈ : ℝ := 8*Cξ + 8*C₄ + 2*C₆ + 120*CN + 48*CN*L + 1 with hC₈def
  have hC₈pos : (0:ℝ) < C₈ := by rw [hC₈def]; positivity
  refine ⟨C₈, hC₈pos, ?_⟩
  intro r hr
  obtain ⟨R, hRr, hR2r, hgapo⟩ := hc₅o r hr
  have hrpos : (0:ℝ) < r := by linarith
  have hRpos : (0:ℝ) < R := by linarith
  have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
  have hlogr_half : (1:ℝ)/2 < Real.log r := by
    have h2 := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
    linarith
  have hgap : ∀ v : (XiZeros Ξ), c₅ / Real.log r ≤ |‖v.val‖ - R| := by
    intro v
    refine le_trans ?_ (hgapo v)
    gcongr
    exact min_le_left _ _
  have hlog2r : Real.log (2*r) ≤ 2 * Real.log r := by
    rw [Real.log_mul (by norm_num) hrpos.ne']
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
    linarith
  have hlog6r : Real.log (6*r) ≤ 4 * Real.log r := by
    rw [Real.log_mul (by norm_num) hrpos.ne']
    have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
      calc Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 2 := by
            rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
            push_cast; ring
    have h2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    linarith
  refine ⟨R, hRr, hR2r, ?_⟩
  -- the near cutoff
  set Fn : Finset (XiZeros Ξ) := ((xiZeros_finite_norm_le Ξ) (6*r)).toFinset with hFndef
  have hFn_mem : ∀ v : (XiZeros Ξ), v ∈ Fn ↔ ‖v.val‖ ≤ 6*r := by
    intro v
    rw [hFndef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  -- the near-factor exponent
  set A : ℝ := Real.log (6 * r * Real.log r / c₅) with hAdef
  have h6rl_pos : (0:ℝ) < 6 * r * Real.log r / c₅ := by positivity
  have hA_le : A ≤ (5 + 2*L) * Real.log r := by
    rw [hAdef, div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hlogr.ne', ← one_div, ← hLdef]
    have hloglog : Real.log (Real.log r) ≤ Real.log r := by
      calc Real.log (Real.log r) ≤ Real.log r - 1 :=
            Real.log_le_sub_one_of_pos hlogr
        _ ≤ Real.log r := by linarith
    have hLbound : L ≤ 2*L * Real.log r := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * (2 * Real.log r) := by
            apply mul_le_mul_of_nonneg_left _ hL0
            linarith
        _ = 2*L * Real.log r := by ring
    linarith [hlog6r]
  -- the mass of the near set
  have hmass : (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ)) ≤ 24 * CN * r * Real.log r := by
    have h6r2 : (2:ℝ) ≤ 6*r := by linarith
    have himg : (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ))
        = ∑ z ∈ Fn.image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 (6*r))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(xiDivisor_eq_ball_divisor Ξ) ((hFn_mem v).mp hv)]
    rw [himg]
    calc (∑ z ∈ Fn.image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 (6*r))) z : ℝ))
        ≤ CN * (6*r) * Real.log (6*r) := by
          apply (divisorSum_le_of_zeros_in_ball Ξ) hCN h6r2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact (hFn_mem u).mp hu
      _ ≤ CN * (6*r) * (4 * Real.log r) := by
          apply mul_le_mul_of_nonneg_left hlog6r (by positivity)
      _ = 24 * CN * r * Real.log r := by ring
  -- the sphere bound
  have hsphere : ∀ s : ℂ, ‖s‖ = R →
      ‖(xiQuotient Ξ) s‖ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
    intro s hsR
    have hxine : Ξ s ≠ 0 := by
      intro h0
      have hg := hgap ⟨s, h0⟩
      simp only at hg
      rw [hsR, sub_self, abs_zero] at hg
      have : (0:ℝ) < c₅ / Real.log r := by positivity
      linarith
    have hPne : (xiProduct Ξ) s ≠ 0 := (xiProduct_ne_zero Ξ) hxine
    have hs2 : (2:ℝ) ≤ ‖s‖ := by rw [hsR]; linarith
    -- ξ up
    have hxi_up : ‖Ξ s‖ ≤ Real.exp (4 * Cξ * r * Real.log r) := by
      calc ‖Ξ s‖ ≤ Real.exp (Cξ * ‖s‖ * Real.log ‖s‖) := hCξ s hs2
        _ ≤ Real.exp (4 * Cξ * r * Real.log r) := by
            apply Real.exp_le_exp.mpr
            have h1 : ‖s‖ ≤ 2*r := by rw [hsR]; linarith
            have h2 : Real.log ‖s‖ ≤ 2 * Real.log r :=
              le_trans (Real.log_le_log (by linarith) h1) hlog2r
            have h3 : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
            calc Cξ * ‖s‖ * Real.log ‖s‖
                ≤ Cξ * (2*r) * Real.log ‖s‖ := by
                  apply mul_le_mul_of_nonneg_right _ h3
                  apply mul_le_mul_of_nonneg_left h1 hCξpos.le
              _ ≤ Cξ * (2*r) * (2 * Real.log r) := by
                  apply mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = 4 * Cξ * r * Real.log r := by ring
    -- near down: per-factor exp(−m(A + 2r/‖v‖))
    have hfactor : ∀ v ∈ Fn,
        Real.exp (-((((xiDivisor Ξ) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)))
          ≤ ‖(xiFactor Ξ) v s‖ := by
      intro v hv
      have hvne : (v.val : ℂ) ≠ 0 := (xiZero_ne_zero Ξ) v
      have hvpos : (0:ℝ) < ‖(v.val : ℂ)‖ := norm_pos_iff.mpr hvne
      have hv6r : ‖(v.val : ℂ)‖ ≤ 6*r := (hFn_mem v).mp hv
      -- base part 1: |1 − s/v| ≥ exp(−A)
      have hb1 : Real.exp (-A) ≤ ‖1 - s / (v.val : ℂ)‖ := by
        have h1 : (1:ℂ) - s / v.val = ((v.val : ℂ) - s) / v.val := by
          field_simp
        rw [h1, norm_div]
        have h2 : |‖(v.val : ℂ)‖ - ‖s‖| ≤ ‖(v.val : ℂ) - s‖ :=
          abs_norm_sub_norm_le _ _
        have h3 : c₅ / Real.log r ≤ ‖(v.val : ℂ) - s‖ := by
          have := hgap v
          rw [hsR] at h2
          linarith [this]
        have h4 : Real.exp (-A) = c₅ / (6 * r * Real.log r) := by
          rw [hAdef, Real.exp_neg, Real.exp_log h6rl_pos]
          field_simp
        rw [h4]
        rw [div_le_div_iff₀ (by positivity) hvpos]
        calc c₅ * ‖(v.val : ℂ)‖ ≤ c₅ * (6*r) := by
              apply mul_le_mul_of_nonneg_left hv6r hc₅pos.le
          _ = (c₅ / Real.log r) * (6 * r * Real.log r) := by
              field_simp
          _ ≤ ‖(v.val : ℂ) - s‖ * (6 * r * Real.log r) := by
              apply mul_le_mul_of_nonneg_right h3 (by positivity)
      -- base part 2: |exp(s/v)| ≥ exp(−2r/‖v‖)
      have hb2 : Real.exp (-(2*r / ‖(v.val : ℂ)‖)) ≤ ‖Complex.exp (s / v.val)‖ := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 : |(s / (v.val : ℂ)).re| ≤ ‖s / (v.val : ℂ)‖ := Complex.abs_re_le_norm _
        have h2 : ‖s / (v.val : ℂ)‖ = R / ‖(v.val : ℂ)‖ := by
          rw [norm_div, hsR]
        have h3 : R / ‖(v.val : ℂ)‖ ≤ 2*r / ‖(v.val : ℂ)‖ := by
          gcongr
        have h4 := neg_abs_le (s / (v.val : ℂ)).re
        linarith
      -- fold
      rw [xiFactor, norm_pow, norm_mul]
      have hbase : Real.exp (-(A + 2*r / ‖(v.val : ℂ)‖))
          ≤ ‖1 - s / (v.val : ℂ)‖ * ‖Complex.exp (s / v.val)‖ := by
        rw [show -(A + 2*r / ‖(v.val : ℂ)‖) = -A + -(2*r / ‖(v.val : ℂ)‖) by ring,
          Real.exp_add]
        apply mul_le_mul hb1 hb2 (Real.exp_pos _).le (norm_nonneg _)
      calc Real.exp (-((((xiDivisor Ξ) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)))
          = Real.exp (-(A + 2*r / ‖(v.val : ℂ)‖)) ^ ((xiDivisor Ξ) v.val).toNat := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ (‖1 - s / (v.val : ℂ)‖ * ‖Complex.exp (s / v.val)‖)
              ^ ((xiDivisor Ξ) v.val).toNat := by
            apply pow_le_pow_left₀ (Real.exp_pos _).le hbase
    -- the near product
    have hnear : Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
          + 2*C₆ * r * (Real.log r)^2))
        ≤ ‖∏ v ∈ Fn, (xiFactor Ξ) v s‖ := by
      have hnatcast : ∀ w : (XiZeros Ξ), (((xiDivisor Ξ) w.val).toNat : ℝ) = ((xiDivisor Ξ) w.val : ℝ) := by
        intro w
        have hz : (0:ℤ) ≤ (xiDivisor Ξ) w.val := by exact_mod_cast (xiDivisor_nonneg Ξ) w.val
        exact_mod_cast Int.toNat_of_nonneg hz
      have hsum_bound : ∑ v ∈ Fn, (((xiDivisor Ξ) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)
          ≤ (120*CN + 48*CN*L) * r * (Real.log r)^2 + 2*C₆ * r * (Real.log r)^2 := by
        have hsplit : ∑ v ∈ Fn, (((xiDivisor Ξ) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)
            = A * (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ))
              + 2*r * (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ) / ‖(v.val : ℂ)‖) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hnatcast v]
          field_simp
        rw [hsplit]
        have hA0 : (0:ℝ) ≤ A := by
          rw [hAdef]
          apply Real.log_nonneg
          rw [le_div_iff₀ hc₅pos, one_mul]
          calc c₅ ≤ 1 := hc₅le1
            _ ≤ 6 * r * Real.log r := by nlinarith
        have h1 : A * (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ))
            ≤ ((5 + 2*L) * Real.log r) * (24 * CN * r * Real.log r) := by
          apply mul_le_mul hA_le hmass
          · apply Finset.sum_nonneg
            intro v _
            exact (xiDivisor_nonneg Ξ) v.val
          · positivity
        have h2 : 2*r * (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ) / ‖(v.val : ℂ)‖)
            ≤ 2*r * (C₆ * (Real.log r)^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hC₆ r hr Fn (fun v hv => (hFn_mem v).mp hv)
        calc A * (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ))
              + 2*r * (∑ v ∈ Fn, ((xiDivisor Ξ) v.val : ℝ) / ‖(v.val : ℂ)‖)
            ≤ ((5 + 2*L) * Real.log r) * (24 * CN * r * Real.log r)
              + 2*r * (C₆ * (Real.log r)^2) := add_le_add h1 h2
          _ = (120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 := by ring
      calc Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2))
          ≤ Real.exp (-(∑ v ∈ Fn, (((xiDivisor Ξ) v.val).toNat : ℝ)
              * (A + 2*r / ‖(v.val : ℂ)‖))) := by
            apply Real.exp_le_exp.mpr
            exact neg_le_neg hsum_bound
        _ = ∏ v ∈ Fn, Real.exp (-((((xiDivisor Ξ) v.val).toNat : ℝ)
              * (A + 2*r / ‖(v.val : ℂ)‖))) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ ∏ v ∈ Fn, ‖(xiFactor Ξ) v s‖ := by
            apply Finset.prod_le_prod
            · intro v _; positivity
            · exact hfactor
        _ = ‖∏ v ∈ Fn, (xiFactor Ξ) v s‖ := (norm_prod _ _).symm
    -- the far product
    have hfar : Real.exp (-(8*C₄ * r * (Real.log r)^2))
        ≤ ‖∏' v : ((↑Fn : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s‖ := by
      have h2r2 : (2:ℝ) ≤ 2*r := by linarith
      have hs2r : ‖s‖ ≤ 2*r := by rw [hsR]; linarith
      have hFnfar : ∀ v : (XiZeros Ξ), v ∉ Fn → 3*(2*r) < ‖v.val‖ := by
        intro v hv
        have := (hFn_mem v).not.mp hv
        push_neg at this
        linarith
      calc Real.exp (-(8*C₄ * r * (Real.log r)^2))
          ≤ Real.exp (-(C₄ * (2*r) * Real.log (2*r))) := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            have hlog2r0 : (0:ℝ) ≤ Real.log (2*r) := Real.log_nonneg (by linarith)
            calc C₄ * (2*r) * Real.log (2*r)
                ≤ C₄ * (2*r) * (2 * Real.log r) := by
                  apply mul_le_mul_of_nonneg_left hlog2r (by positivity)
              _ = 4*C₄ * r * Real.log r := by ring
              _ ≤ 8*C₄ * r * (Real.log r)^2 := by
                  have hkey : (0:ℝ) < (C₄ * r * Real.log r) * (2 * Real.log r - 1) :=
                    mul_pos (mul_pos (mul_pos hC₄pos hrpos) hlogr) (by linarith)
                  nlinarith [hkey]
        _ ≤ ‖∏' v : ((↑Fn : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s‖ :=
            hC₄ (2*r) h2r2 s hs2r Fn hFnfar
    -- assemble on the sphere
    have hP_lower : Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
          + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2))
        ≤ ‖(xiProduct Ξ) s‖ := by
      rw [(xiProduct_split_finset Ξ) Fn s, norm_mul]
      calc Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2))
          = Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2))
            * Real.exp (-(8*C₄ * r * (Real.log r)^2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ ‖∏ v ∈ Fn, (xiFactor Ξ) v s‖
            * ‖∏' v : ((↑Fn : Set (XiZeros Ξ))ᶜ : Set (XiZeros Ξ)), (xiFactor Ξ) v.val s‖ :=
            mul_le_mul hnear hfar (Real.exp_pos _).le (norm_nonneg _)
    -- Q on the sphere
    rw [(xiQuotient_eq_off_zeros Ξ) hxine, norm_div]
    have hPpos : (0:ℝ) < ‖(xiProduct Ξ) s‖ := norm_pos_iff.mpr hPne
    calc ‖Ξ s‖ / ‖(xiProduct Ξ) s‖
        ≤ Real.exp (4 * Cξ * r * Real.log r)
          / Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2)) := by
          apply div_le_div₀ (Real.exp_pos _).le hxi_up (Real.exp_pos _) hP_lower
      _ = Real.exp (4 * Cξ * r * Real.log r
            + ((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2)) := by
          rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]
      _ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
          apply Real.exp_le_exp.mpr
          have h1 : 4 * Cξ * r * Real.log r ≤ 8 * Cξ * r * (Real.log r)^2 := by
            have hkey : (0:ℝ) < (Cξ * r * Real.log r) * (2 * Real.log r - 1) :=
              mul_pos (mul_pos (mul_pos hCξpos hrpos) hlogr) (by linarith)
            nlinarith [hkey]
          rw [hC₈def]
          nlinarith
  -- max modulus into the ball
  intro z hz
  have hQd : Differentiable ℂ (xiQuotient Ξ) := fun w => ((xiQuotient_analyticAt Ξ) w).differentiableAt
  have hfr : frontier (Metric.ball (0:ℂ) R) = Metric.sphere 0 R :=
    frontier_ball 0 hRpos.ne'
  have hcl : closure (Metric.ball (0:ℂ) R) = Metric.closedBall 0 R :=
    closure_ball 0 hRpos.ne'
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball (hQd.diffContOnCl)
  · intro w hw
    rw [hfr] at hw
    apply hsphere
    simpa [Metric.mem_sphere, dist_zero_right] using hw
  · rw [hcl]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- **(d3) Stage E — the constancy machine at log²**: the good-ball growth bound
forces the entire extension to be constant. Mirror of the proved machine, radii
recomposed: primitive on `ball(0,R)`, Borel–Carathéodory to `R/2`, Cauchy at
radius `r/4` around points with `‖s₀‖ ≤ r/4`, and the limit along `r → ∞` via
`log²r/r → 0`. -/
lemma logDerivDiff_const_of_good_growth
    (hgrowth : ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ r : ℝ, 2 ≤ r → ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖(xiQuotient Ξ) z‖ ≤ Real.exp (C₈ * r * (Real.log r)^2)) :
    ∃ B : ℂ, ∀ s : ℂ, (logDerivDiff Ξ) s = B := by
  classical
  obtain ⟨C₈, hC₈pos, hC₈⟩ := hgrowth
  have hHan : ∀ z : ℂ, AnalyticAt ℂ (logDerivDiff Ξ) z :=
    fun z => (logDerivDiff_analyticOnNhd Ξ) z (Set.mem_univ z)
  have hHd : Differentiable ℂ (logDerivDiff Ξ) := fun z => (hHan z).differentiableAt
  have hQd : Differentiable ℂ (xiQuotient Ξ) := fun z => ((xiQuotient_analyticAt Ξ) z).differentiableAt
  set K : ℝ := |Real.log ‖(xiQuotient Ξ) 0‖| + 1 with hKdef
  have hK1 : (1:ℝ) ≤ K := by
    rw [hKdef]
    have : (0:ℝ) ≤ |Real.log ‖(xiQuotient Ξ) 0‖| := abs_nonneg _
    linarith
  -- the per-radius derivative bound
  have hcore : ∀ s₀ : ℂ, ∀ r : ℝ, 2 ≤ r → ‖s₀‖ ≤ r/4 →
      ‖deriv (logDerivDiff Ξ) s₀‖ ≤ 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by
    intro s₀ r hr2 hs₀r
    obtain ⟨R, hRr, hR2r, hRQ⟩ := hC₈ r hr2
    have hrpos : (0:ℝ) < r := by linarith
    have hRpos : (0:ℝ) < R := by linarith
    have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
    set M : ℝ := C₈ * r * (Real.log r)^2 + K with hMdef
    have hMpos : (0:ℝ) < M := by
      rw [hMdef]
      have h1 : (0:ℝ) ≤ C₈ * r * (Real.log r)^2 := by positivity
      linarith
    -- Morera's primitive, normalized at 0
    obtain ⟨g₀, hg₀⟩ := (hHd.differentiableOn :
      DifferentiableOn ℂ (logDerivDiff Ξ) (ball (0:ℂ) R)).isExactOn_ball
    set g : ℂ → ℂ := fun z => g₀ z - g₀ 0 with hgdef
    have hg : ∀ z ∈ ball (0:ℂ) R, HasDerivAt g ((logDerivDiff Ξ) z) z := by
      intro z hz
      simpa [hgdef] using (hg₀ z hz).sub_const (g₀ 0)
    have hg0 : g 0 = 0 := by simp [hgdef]
    have h0mem : (0:ℂ) ∈ ball (0:ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right, norm_zero]
      linarith
    have hgd : DifferentiableOn ℂ g (ball (0:ℂ) R) :=
      fun z hz => ((hg z hz).differentiableAt).differentiableWithinAt
    have hexpgd : DifferentiableOn ℂ (fun z => Complex.exp (g z)) (ball (0:ℂ) R) :=
      fun z hz => (((hg z hz).cexp).differentiableAt).differentiableWithinAt
    have hEqLog : Set.EqOn (logDeriv fun z => Complex.exp (g z)) (logDeriv (xiQuotient Ξ))
        (ball (0:ℂ) R) := by
      intro z hz
      have hd := (hg z hz).cexp
      have h1 : logDeriv (fun w => Complex.exp (g w)) z = (logDerivDiff Ξ) z := by
        rw [logDeriv_apply, hd.deriv]
        field_simp
      have h2 : logDeriv (xiQuotient Ξ) z = (logDerivDiff Ξ) z := congrFun (logDeriv_xiQuotient_eq Ξ) z
      rw [h1, h2]
    obtain ⟨c, hc0, hceq⟩ := (logDeriv_eqOn_iff hexpgd hQd.differentiableOn
      isOpen_ball (convex_ball (0:ℂ) R).isPreconnected
      (fun z _ => (xiQuotient_ne_zero Ξ) z)
      (fun z _ => Complex.exp_ne_zero _)).mp hEqLog
    -- Re g < M on the ball
    have hReg : Set.MapsTo g (ball (0:ℂ) R) {z : ℂ | z.re < M} := by
      intro z hz
      simp only [Set.mem_setOf_eq]
      have hzeq := hceq hz
      have h0eq := hceq h0mem
      simp only [Pi.smul_apply, smul_eq_mul] at hzeq h0eq
      rw [hg0, Complex.exp_zero] at h0eq
      have hnc : ‖c‖ = ‖(xiQuotient Ξ) 0‖⁻¹ := by
        have hQ0 : ‖(xiQuotient Ξ) 0‖ ≠ 0 := norm_ne_zero_iff.mpr ((xiQuotient_ne_zero Ξ) 0)
        have h1 : ‖c‖ * ‖(xiQuotient Ξ) 0‖ = 1 := by
          rw [← norm_mul, ← h0eq, norm_one]
        field_simp
        linear_combination h1
      have hexpre : Real.exp ((g z).re) = ‖c‖ * ‖(xiQuotient Ξ) z‖ := by
        rw [← Complex.norm_exp, hzeq, norm_mul]
      have hlog : (g z).re = Real.log ‖c‖ + Real.log ‖(xiQuotient Ξ) z‖ := by
        have hcpos : (0:ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
        have hQpos : (0:ℝ) < ‖(xiQuotient Ξ) z‖ := norm_pos_iff.mpr ((xiQuotient_ne_zero Ξ) z)
        have := congrArg Real.log hexpre
        rwa [Real.log_exp, Real.log_mul hcpos.ne' hQpos.ne'] at this
      have hlogc : Real.log ‖c‖ = - Real.log ‖(xiQuotient Ξ) 0‖ := by
        rw [hnc, Real.log_inv]
      have hzR : ‖z‖ ≤ R := by
        have := mem_ball.mp hz
        rw [dist_zero_right] at this
        linarith
      have hQb : Real.log ‖(xiQuotient Ξ) z‖ ≤ C₈ * r * (Real.log r)^2 := by
        have hQpos : (0:ℝ) < ‖(xiQuotient Ξ) z‖ := norm_pos_iff.mpr ((xiQuotient_ne_zero Ξ) z)
        calc Real.log ‖(xiQuotient Ξ) z‖
            ≤ Real.log (Real.exp (C₈ * r * (Real.log r)^2)) :=
              Real.log_le_log hQpos (hRQ z hzR)
          _ = C₈ * r * (Real.log r)^2 := Real.log_exp _
      rw [hlog, hlogc, hMdef, hKdef]
      have habs : - Real.log ‖(xiQuotient Ξ) 0‖ ≤ |Real.log ‖(xiQuotient Ξ) 0‖| := neg_le_abs _
      linarith
    -- BC then the sphere bound around s₀
    have hgball : ∀ z ∈ sphere s₀ (r/4), ‖g z‖ ≤ 2 * M := by
      intro z hz
      have hzn : ‖z‖ ≤ r/2 := by
        have h1 : dist z s₀ = r/4 := mem_sphere.mp hz
        calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ = dist z s₀ + ‖s₀‖ := by rw [dist_eq_norm]
          _ ≤ r/4 + r/4 := by rw [h1]; linarith
          _ = r/2 := by ring
      have hzmem : z ∈ ball (0:ℂ) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have hBC := borelCaratheodory hMpos hgd (hReg.mono_right fun w (hw : w.re < M) => hw.le) hRpos hzmem
      rw [hg0] at hBC
      simp only [norm_zero, zero_mul, zero_div, add_zero] at hBC
      calc ‖g z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hBC
        _ ≤ 2 * M := by
            rw [div_le_iff₀ (by linarith : (0:ℝ) < R - ‖z‖)]
            nlinarith [hMpos.le, norm_nonneg z]
    -- Cauchy at s₀
    have hρpos : (0:ℝ) < r/4 := by linarith
    have hdcc : DiffContOnCl ℂ g (ball s₀ (r/4)) := by
      have hsub : closedBall s₀ (r/4) ⊆ ball (0:ℂ) R := by
        intro z hz
        have h1 : dist z s₀ ≤ r/4 := mem_closedBall.mp hz
        have h3 : ‖z - s₀‖ ≤ r/4 := by rw [← dist_eq_norm]; exact h1
        have h4 : ‖z‖ ≤ r/2 := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
            _ ≤ r/4 + r/4 := add_le_add h3 hs₀r
            _ = r/2 := by ring
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      constructor
      · intro z hz
        exact ((hg z (hsub (ball_subset_closedBall hz))).differentiableAt).differentiableWithinAt
      · apply ContinuousOn.mono (s := closedBall s₀ (r/4)) _ closure_ball_subset_closedBall
        intro z hz
        exact ((hg z (hsub hz)).differentiableAt).continuousAt.continuousWithinAt
    have hCauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hρpos hdcc hgball
    have hs₀mem : s₀ ∈ ball (0:ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      have : ‖s₀‖ ≤ r/4 := hs₀r
      linarith
    have hIter : iteratedDeriv 2 g s₀ = deriv (logDerivDiff Ξ) s₀ := by
      rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_ball.mem_nhds hs₀mem] with z hz
      exact (hg z hz).deriv
    rw [← hIter]
    calc ‖iteratedDeriv 2 g s₀‖ ≤ (2:ℕ).factorial * (2*M) / (r/4)^2 := hCauchy
      _ = 64 * M / r^2 := by
          have h2fac : (((2:ℕ).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [h2fac]
          field_simp
          ring
      _ = 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by rw [hMdef]
  -- the limit
  have hderiv0 : ∀ s₀ : ℂ, deriv (logDerivDiff Ξ) s₀ = 0 := by
    intro s₀
    have hlim : Filter.Tendsto
        (fun r : ℝ => 64 * (C₈ * r * (Real.log r)^2 + K) / r^2)
        Filter.atTop (nhds 0) := by
      have hlog2 : Filter.Tendsto (fun r : ℝ => (Real.log r)^2 / r) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hinv : Filter.Tendsto (fun r : ℝ => 1 / r) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hinv2 : Filter.Tendsto (fun r : ℝ => 1 / r^2) Filter.atTop (nhds 0) := by
        have h2 := hinv.mul hinv
        rw [mul_zero] at h2
        apply h2.congr
        intro R
        ring
      have hsum : Filter.Tendsto
          (fun r : ℝ => (64*C₈) * ((Real.log r)^2 / r) + (64*K) * (1/r^2))
          Filter.atTop (nhds 0) := by
        have h1 := hlog2.const_mul (64*C₈)
        have h2 := hinv2.const_mul (64*K)
        have := h1.add h2
        simpa using this
      apply hsum.congr'
      filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with r hr
      have hrpos : (0:ℝ) < r := by linarith
      field_simp
    have hev : ∀ᶠ r : ℝ in Filter.atTop,
        ‖deriv (logDerivDiff Ξ) s₀‖ ≤ 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (4*‖s₀‖))] with r hr
      have h1 : (2:ℝ) ≤ r := le_trans (le_max_left _ _) hr
      have h2 : ‖s₀‖ ≤ r/4 := by
        have := le_trans (le_max_right _ _) hr
        linarith
      exact hcore s₀ r h1 h2
    have hge := ge_of_tendsto hlim hev
    have hn := norm_nonneg (deriv (logDerivDiff Ξ) s₀)
    have : ‖deriv (logDerivDiff Ξ) s₀‖ = 0 := le_antisymm hge hn
    exact norm_eq_zero.mp this
  -- constancy
  refine ⟨(logDerivDiff Ξ) 0, fun s => ?_⟩
  have hfd : ∀ x : ℂ, fderiv ℂ (logDerivDiff Ξ) x = 0 := by
    intro x
    have h0 : HasDerivAt (logDerivDiff Ξ) 0 x := by
      have := (hHd x).hasDerivAt
      rwa [hderiv0 x] at this
    have := h0.hasFDerivAt.fderiv
    simpa using this
  exact is_const_of_fderiv_eq_zero hHd hfd s 0

/-- **Step 4 — the Hadamard factorization of ξ.** Fill route: ξ/(xiProduct Ξ)
is entire and zero-free (the orders cancel by construction), so it has a
global logarithm (ℂ is simply connected); Borel–Carathéodory (imported
with `Xi.lean`) + `(xi_growth Ξ)` bound the log by `O(‖s‖ log ‖s‖)`, and
Liouville forces it to be a polynomial of degree ≤ 1. -/
theorem xi_eq_exp_mul_xiProduct :
    ∃ A B : ℂ, ∀ s : ℂ, Ξ s = cexp (A + B * s) * (xiProduct Ξ) s :=
  (xi_eq_exp_mul_xiProduct_of_const Ξ)
    ((logDerivDiff_const_of_good_growth Ξ) (xiQuotient_growth_on_good_balls Ξ))

/-- **S4′ given S4**: the factorization hands the log-derivative form through the
proved engine lemma. -/
lemma logDeriv_xi_eq_add_tsum_of_factorization
    (hS4 : ∃ A B : ℂ, ∀ s : ℂ, Ξ s = Complex.exp (A + B * s) * (xiProduct Ξ) s) :
    ∃ B : ℂ, ∀ s : ℂ, Ξ s ≠ 0 →
      logDeriv Ξ s
        = B + ∑' u : (XiZeros Ξ),
            (((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  obtain ⟨A, B, hAB⟩ := hS4
  refine ⟨B, fun s hs => ?_⟩
  have hPne : (xiProduct Ξ) s ≠ 0 := (xiProduct_ne_zero Ξ) hs
  have hfun : Ξ = fun z => Complex.exp (A + B * z) * (xiProduct Ξ) z := funext hAB
  have h1 : logDeriv Ξ s = B + logDeriv (xiProduct Ξ) s := by
    conv_lhs => rw [hfun]
    rw [logDeriv_mul (f := fun z => Complex.exp (A + B * z)) (g := (xiProduct Ξ)) s
      (Complex.exp_ne_zero _) hPne (by fun_prop) ((xiProduct_differentiable Ξ) s)]
    congr 1
    have hcomp : (fun z : ℂ => Complex.exp (A + B * z))
        = fun z => Complex.exp A * Complex.exp (B * z) := by
      funext z
      rw [← Complex.exp_add]
    rw [hcomp, logDeriv_const_mul s (Complex.exp A) (Complex.exp_ne_zero A),
      logDeriv_exp_mul]
  rw [h1, (logDeriv_xiProduct Ξ) hs]

/-- **Step 4′ — the log-derivative form** (what the explicit formula on
windows consumes): away from the zeros,
`ξ′/ξ(s) = B + Σ_ρ m_ρ·(1/(s−ρ) + 1/ρ)`. Fill route: Mathlib's
`logDeriv_tprod_eq_tsum` at S3b, plus the per-factor computation
`logDeriv (E₁(·/ρ)^m) s = m·(1/(s−ρ) + 1/ρ)`. -/
theorem logDeriv_xi_eq_add_tsum :
    ∃ B : ℂ, ∀ s : ℂ, Ξ s ≠ 0 →
      logDeriv Ξ s
        = B + ∑' u : (XiZeros Ξ),
            (((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) :=
  (logDeriv_xi_eq_add_tsum_of_factorization Ξ) (xi_eq_exp_mul_xiProduct Ξ)

end RH.FieldWeilLevels.Xi
end
section
namespace RH.FieldWeilLevels
open RH.Thesis

variable (Ξ : ℂ → ℂ) [RH.FieldWeilLevels.Xi.ZeroData Ξ]

open Complex RH.FieldWeilLevels.Xi
/-- **The log-derivative flips sign under `s ↦ 1 − s`**:
`logDeriv ξ(1 − s) = −logDeriv ξ(s)`. From `ξ(1 − s) = ξ(s)`, the chain rule gives
`ξ′(1 − s) = −ξ′(s)`, and dividing by the equal values transfers the sign. -/
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv Ξ (1 - s) = - logDeriv Ξ s := by
  have hderiv : deriv Ξ (1 - s) = - deriv Ξ s := by
    have h1 : HasDerivAt Ξ (deriv Ξ (1 - s)) (1 - s) :=
      ((xi_differentiable Ξ) (1 - s)).hasDerivAt
    have hcomp : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) s := by
      exact ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℂ => Ξ (1 - z)) (deriv Ξ (1 - s) * (-1)) s :=
      h1.comp s hcomp
    have hfun : (fun z : ℂ => Ξ (1 - z)) = Ξ := funext (fun z => (xi_one_sub Ξ) z)
    rw [hfun] at h2
    have h3 : HasDerivAt Ξ (deriv Ξ s) s := ((xi_differentiable Ξ) s).hasDerivAt
    have heq := h2.unique h3
    linear_combination -heq
  rw [logDeriv_apply, logDeriv_apply, hderiv, (xi_one_sub Ξ) s]
  ring

end RH.FieldWeilLevels
