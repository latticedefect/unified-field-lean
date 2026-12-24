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
# Windows, digamma and Mellin transforms on vertical lines (the `ζ`-free part of the thesis explicit formula)

The declarations of the thesis explicit formula on windows (`Vendor/Whole/Nov05/EFBridge.lean`, where they are private)
that do not read `ξ`: the autocorrelation of a window, Weierstrass's product for `1/Γ` and the digamma series, the zero
transform `Z_g(ρ) = ∫ A_g(w) e^{(ρ−½)w} dw` and its square on the critical line, `Γℝ`'s log-derivative, the decay and
inversion of the window transform on vertical lines. On the proof path they serve the explicit formula on windows of
every completed `L`-function of the shape of `ξ` (`FieldWeilLevels.Formula`), the `χ₋₄`, `χ₋₃`, `χ₅` routes.
-/

set_option autoImplicit false

section
namespace RH.FieldWeilLevels
open RH.Thesis
open MeasureTheory
open scoped ArithmeticFunction
/-- The autocorrelation is even in `t` (translation invariance of Lebesgue
measure). -/
theorem autocorr_neg (g : ℝ → ℝ) (t : ℝ) : autocorr g (-t) = autocorr g t := by
  unfold autocorr
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun y => g y * g (y + t)) t
  simp only [sub_add_cancel] at h
  rw [← h]
  congr 1
  ext w
  rw [sub_eq_add_neg, mul_comm]

/-- **Window support law**: autocorrelations of a level-x window vanish beyond
`log x` — the comb's cutoff `n ≤ x` is forced by the window itself. -/
theorem autocorr_eq_zero_of_window (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (t : ℝ) (ht : Real.log x < |t|) : autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log x / 2 < |w|
    · rw [hg.support w h]
      ring
    · push_neg at h
      have h2 : Real.log x / 2 < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + t) h2]
      ring
  rw [key]
  simp

end RH.FieldWeilLevels
end
section
namespace RH.FieldWeilLevels.ArchKernel
open RH.Thesis
open Complex
/-- Step 1: the Weierstrass factor at the archimedean place —
`(1 + w/(n+1))·e^{−w/(n+1)}`, the `n`-th local factor of `1/Γ`. -/
noncomputable def weierstrassFactor (n : ℕ) (w : ℂ) : ℂ :=
  (1 + w / ((n : ℂ) + 1)) * Complex.exp (-w / ((n : ℂ) + 1))

/-- Step 2: pointwise multipliability of the factors. -/
lemma multipliable_weierstrassFactor (w : ℂ) :
    Multipliable fun n : ℕ => weierstrassFactor n w := by
  have hsum : Summable (fun n : ℕ => weierstrassFactor n w - 1) := by
    -- eventually ‖w/(n+1)‖ ≤ 1; compare with 3‖w‖²/(n+1)² there
    have hbase : Summable (fun n : ℕ => 3 * ‖w‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
      apply Summable.mul_left
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine hbase.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈‖w‖⌉₊] with n hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hwn : ‖w‖ ≤ (n : ℝ) + 1 := by
      calc ‖w‖ ≤ (⌈‖w‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ ≤ (n : ℝ) + 1 := by linarith
    set u : ℂ := w / ((n : ℂ) + 1) with hu
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hnu : ‖u‖ = ‖w‖ / ((n : ℝ) + 1) := by
      rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hnu, div_le_one hn1]; exact hwn
    have hfac : weierstrassFactor n w - 1
        = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
      rw [weierstrassFactor, hu]; ring
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    calc ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := hb
      _ = 3 * (‖w‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hnu]
      _ = 3 * ‖w‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  have := Complex.multipliable_one_add_of_summable hsum
  refine this.congr fun n => by ring

/-- Step 3: the finite identity — `1/GammaSeq` IS the partial product
(`1/GammaSeq_n = w·e^{w(H_n − log n)}·∏_{k<n} factor_k`). -/
lemma one_div_GammaSeq_eq (w : ℂ) (n : ℕ) (hn : 0 < n) :
    (Complex.GammaSeq w n)⁻¹ =
      w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ))) *
        ∏ k ∈ Finset.range n, weierstrassFactor k w := by
  have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hkne : ∀ k : ℕ, ((k : ℂ) + 1) ≠ 0 := by
    intro k h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at h0
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hF : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  set P : ℂ := ∏ k ∈ Finset.range n, (1 + w / ((k : ℂ) + 1)) with hP
  set Hc : ℂ := ((harmonic n : ℝ) : ℂ) with hHc
  set Lc : ℂ := ((Real.log n : ℝ) : ℂ) with hLc
  -- the harmonic number as the finite sum of inverses, over ℂ
  have hharmgen : ∀ m : ℕ, ((harmonic m : ℝ) : ℂ)
      = ∑ k ∈ Finset.range m, ((k : ℂ) + 1)⁻¹ := by
    intro m
    induction m with
    | zero => simp [harmonic]
    | succ m ih =>
        rw [harmonic_succ, Finset.sum_range_succ, ← ih]
        push_cast
        ring
  have hharm : Hc = ∑ k ∈ Finset.range n, ((k : ℂ) + 1)⁻¹ := by
    rw [hHc]
    exact hharmgen n
  -- the factor product splits as P · exp(−w·H_n)
  have hsplit : ∏ k ∈ Finset.range n, weierstrassFactor k w
      = P * Complex.exp (-(w * Hc)) := by
    have hterm : ∀ k : ℕ, weierstrassFactor k w
        = (1 + w / ((k : ℂ) + 1)) * Complex.exp (-(w * ((k : ℂ) + 1)⁻¹)) := by
      intro k
      rw [weierstrassFactor]
      congr 2
      rw [div_eq_mul_inv]
      ring
    rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_mul_distrib,
      ← Complex.exp_sum, hP]
    congr 1
    congr 1
    rw [hharm, Finset.mul_sum, Finset.sum_neg_distrib]
  -- peel j = 0 from the GammaSeq denominator
  have hpeel : ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))
      = (∏ k ∈ Finset.range n, (w + ((k : ℂ) + 1))) * w := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      push_cast
      ring
    · simp
  -- the factorial as the product of (k+1)
  have hfact : ((n.factorial : ℕ) : ℂ) = ∏ k ∈ Finset.range n, ((k : ℂ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  -- regroup: ∏(w + (k+1)) = P · n!
  have hfacprod : ∏ k ∈ Finset.range n, (w + ((k : ℂ) + 1))
      = P * ((n.factorial : ℕ) : ℂ) := by
    rw [hP, hfact, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp
    ring
  -- the power as an exponential
  have hcpow : (n : ℂ) ^ w = Complex.exp (Lc * w) := by
    rw [Complex.cpow_def_of_ne_zero hn0]
    congr 1
    rw [hLc, Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_num
  -- assemble
  rw [Complex.GammaSeq, inv_div, hsplit, hpeel, hfacprod, hcpow]
  have hexp : Complex.exp (w * (Hc - Lc)) * Complex.exp (-(w * Hc))
      = Complex.exp (-(Lc * w)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show w * Complex.exp (w * (Hc - Lc)) * (P * Complex.exp (-(w * Hc)))
      = w * P * (Complex.exp (w * (Hc - Lc)) * Complex.exp (-(w * Hc))) from by ring,
    hexp, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- Step 4: the Weierstrass product for `1/Γ`, POINTWISE on the right
half-plane — limits of step 3 (`GammaSeq_tendsto_Gamma` ×
`tendsto_harmonic_sub_log` × step 2). No uniformity needed. -/
lemma one_div_Gamma_eq_weierstrass {w : ℂ} (hw : 0 < w.re) :
    (Complex.Gamma w)⁻¹ =
      w * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)) *
        ∏' n : ℕ, weierstrassFactor n w := by
  have hΓne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  have h1 : Filter.Tendsto (fun n : ℕ => (Complex.GammaSeq w n)⁻¹)
      Filter.atTop (nhds (Complex.Gamma w)⁻¹) :=
    (Complex.GammaSeq_tendsto_Gamma w).inv₀ hΓne
  have hexp : Filter.Tendsto
      (fun n : ℕ =>
        Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ))))
      Filter.atTop
      (nhds (Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)))) := by
    have hreal : Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n)
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log
    have hcast : Filter.Tendsto
        (fun n : ℕ => (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ))
        Filter.atTop (nhds ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    have hmul : Filter.Tendsto
        (fun n : ℕ => w * (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ))
        Filter.atTop (nhds (w * (Real.eulerMascheroniConstant : ℂ))) :=
      tendsto_const_nhds.mul hcast
    have hcomp := (Complex.continuous_exp.tendsto _).comp hmul
    refine hcomp.congr fun n => ?_
    push_cast
    rfl
  have hprod : Filter.Tendsto
      (fun n : ℕ => ∏ k ∈ Finset.range n, weierstrassFactor k w)
      Filter.atTop (nhds (∏' k : ℕ, weierstrassFactor k w)) :=
    (multipliable_weierstrassFactor w).hasProd.tendsto_prod_nat
  have h2 : Filter.Tendsto
      (fun n : ℕ =>
        w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)))
          * ∏ k ∈ Finset.range n, weierstrassFactor k w)
      Filter.atTop
      (nhds (w * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ))
        * ∏' k : ℕ, weierstrassFactor k w)) :=
    (tendsto_const_nhds.mul hexp).mul hprod
  have hEE : (fun n : ℕ => (Complex.GammaSeq w n)⁻¹)
      =ᶠ[Filter.atTop]
      (fun n : ℕ =>
        w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)))
          * ∏ k ∈ Finset.range n, weierstrassFactor k w) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact one_div_GammaSeq_eq w n hn
  exact tendsto_nhds_unique (h1.congr' hEE) h2

/-- Step 5: locally-uniform multipliability on a ball around any point of
the half-plane (bounded set ⟹ one summable envelope; the eventual `3‖u‖²`
bound; the `eta_logDeriv` pattern via Mathlib's `nat_one_add` M-test).
The engine (step 7) fires at `w` with `s := ball w (w.re/2)`. -/
lemma multipliableLocallyUniformlyOn_weierstrass {w : ℂ} (hw : 0 < w.re) :
    MultipliableLocallyUniformlyOn (fun n z => weierstrassFactor n z)
      (Metric.ball w (w.re / 2)) := by
  set R : ℝ := ‖w‖ + w.re / 2 with hR
  refine MultipliableLocallyUniformlyOn_congr
    (f := fun n (z : ℂ) => 1 + (weierstrassFactor n z - 1))
    (fun n z _ => by ring) ?_
  have hu : Summable (fun n : ℕ => 3 * R ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2; exact h2
  refine hu.multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop ⌈R⌉₊] with n hn z hz
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa using norm_add_le (z - w) w
      have h2 : ‖z - w‖ < w.re / 2 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
      rw [hR]; linarith
    have hwn : ‖z‖ ≤ (n : ℝ) + 1 := by
      calc ‖z‖ ≤ R := hzR
        _ ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ ≤ (n : ℝ) + 1 := by linarith
    set u : ℂ := z / ((n : ℂ) + 1) with hu
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hnu : ‖u‖ = ‖z‖ / ((n : ℝ) + 1) := by
      rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hnu, div_le_one hn1]; exact hwn
    have hfac : weierstrassFactor n z - 1
        = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
      rw [weierstrassFactor, hu]; ring
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n z - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    have hRnn : (0 : ℝ) ≤ R := by rw [hR]; positivity
    calc ‖weierstrassFactor n z - 1‖ ≤ 3 * ‖u‖ ^ 2 := hb
      _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hnu]
      _ ≤ 3 * (R / ((n : ℝ) + 1)) ^ 2 := by gcongr
      _ = 3 * R ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  · intro n
    unfold weierstrassFactor
    fun_prop

/-- Step 6: the factor's log-derivative — `1/(w+n+1) − 1/(n+1)`. -/
lemma logDeriv_weierstrassFactor (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    logDeriv (weierstrassFactor n) w
      = (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnne : ((n : ℂ) + 1) ≠ 0 := by
    rw [hnc]
    exact_mod_cast ne_of_gt hn1
  have h1ne : (1 + w / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    rw [hnc] at h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.zero_re] at h0
    have hpos : 0 < w.re / ((n : ℝ) + 1) := by positivity
    linarith
  have hwne : w + ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsplit : weierstrassFactor n =
      fun z : ℂ => (1 + z / ((n : ℂ) + 1)) * Complex.exp (-z / ((n : ℂ) + 1)) := rfl
  have hmul := logDeriv_mul (f := fun z : ℂ => 1 + z / ((n : ℂ) + 1))
      (g := fun z : ℂ => Complex.exp (-z / ((n : ℂ) + 1))) w h1ne
      (Complex.exp_ne_zero _) (by fun_prop) (by fun_prop)
  have hlog1 : logDeriv (fun z : ℂ => 1 + z / ((n : ℂ) + 1)) w
      = (w + ((n : ℂ) + 1))⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ => 1 + z / ((n : ℂ) + 1)) (((n : ℂ) + 1)⁻¹) w := by
      simpa [one_div] using (((hasDerivAt_id w).div_const ((n : ℂ) + 1)).const_add 1)
    rw [logDeriv_apply, hd.deriv]
    field_simp
    rw [add_comm ((n : ℂ) + 1) w, div_self hwne]
  have hlog2 : logDeriv (fun z : ℂ => Complex.exp (-z / ((n : ℂ) + 1))) w
      = -((n : ℂ) + 1)⁻¹ := by
    have hlin : HasDerivAt (fun z : ℂ => -z / ((n : ℂ) + 1)) (-((n : ℂ) + 1)⁻¹) w := by
      simpa [one_div, neg_div] using ((hasDerivAt_neg w).div_const ((n : ℂ) + 1))
    have hd := hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  rw [hsplit, hmul, hlog1, hlog2]
  ring

/-- Step 6b: summability of the factor log-derivatives. -/
lemma summable_logDeriv_weierstrassFactor {w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ => logDeriv (weierstrassFactor n) w := by
  have hcongr : ∀ n : ℕ, logDeriv (weierstrassFactor n) w
      = (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹ :=
    fun n => logDeriv_weierstrassFactor n hw
  rw [summable_congr hcongr]
  apply Summable.of_norm
  have hbase : Summable (fun n : ℕ => ‖w‖ * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2; exact h2
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnne : ((n : ℂ) + 1) ≠ 0 := by rw [hnc]; exact_mod_cast ne_of_gt hn1
  have hwne : w + ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hid : (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹
      = -w / ((w + ((n : ℂ) + 1)) * ((n : ℂ) + 1)) := by
    field_simp
    ring
  rw [hid, norm_div, norm_neg, norm_mul]
  have hden1 : ((n : ℝ) + 1) ≤ ‖w + ((n : ℂ) + 1)‖ := by
    have h := Complex.re_le_norm (w + ((n : ℂ) + 1))
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
    linarith
  have hden2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [hnc, Complex.norm_real, Real.norm_of_nonneg hn1.le]
  calc ‖w‖ / (‖w + ((n : ℂ) + 1)‖ * ‖((n : ℂ) + 1)‖)
      ≤ ‖w‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg w) (by positivity)
        rw [hden2]
        exact mul_le_mul_of_nonneg_right hden1 hn1.le
    _ = ‖w‖ * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

/-- Step 7: the partial-fraction identity in product-indexed form —
the engine (`logDeriv_tprod_eq_tsum`) fired on steps 4–6b through
`Γ·(w·e^{γw}·P) = 1`. -/
lemma digamma_eq_neg_gamma_sub_inv_add_tsum {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = -(Real.eulerMascheroniConstant : ℂ) - w⁻¹
      + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
  classical
  set γc : ℂ := (Real.eulerMascheroniConstant : ℂ) with hγc
  set s : Set ℂ := Metric.ball w (w.re / 2) with hs_def
  have hs : IsOpen s := Metric.isOpen_ball
  have hws : w ∈ s := Metric.mem_ball_self (by positivity)
  have hzre : ∀ z ∈ s, 0 < z.re := by
    intro z hz
    have hd : ‖z - w‖ < w.re / 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have habs : |z.re - w.re| ≤ ‖z - w‖ := by
      have := Complex.abs_re_le_norm (z - w)
      simpa [Complex.sub_re] using this
    have h2 := abs_lt.mp (lt_of_le_of_lt habs hd)
    linarith [h2.1]
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  set P : ℂ → ℂ := fun z => ∏' n : ℕ, weierstrassFactor n z with hPdef
  have hΓne : ∀ z ∈ s, Complex.Gamma z ≠ 0 := fun z hz =>
    Complex.Gamma_ne_zero_of_re_pos (hzre z hz)
  have hfne : ∀ (n : ℕ) (z : ℂ), 0 < z.re → weierstrassFactor n z ≠ 0 := by
    intro n z hz
    rw [weierstrassFactor]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h
    have h0 := congrArg Complex.re h
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hnc] at h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.zero_re] at h0
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 0 < z.re / ((n : ℝ) + 1) := by positivity
    linarith
  have hPval : ∀ z ∈ s, (Complex.Gamma z)⁻¹ = z * Complex.exp (z * γc) * P z :=
    fun z hz => one_div_Gamma_eq_weierstrass (hzre z hz)
  have hPw : P w ≠ 0 := by
    intro h0
    have hv := hPval w hws
    rw [h0, mul_zero] at hv
    exact (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hw)) hv
  -- THE ENGINE (the eta_logDeriv assembly, transposed)
  have HG := logDeriv_tprod_eq_tsum (s := s) hs hws
    (f := fun n z => weierstrassFactor n z)
    (fun n => hfne n w hw)
    (fun n => by unfold weierstrassFactor; fun_prop)
    (summable_logDeriv_weierstrassFactor hw)
    (multipliableLocallyUniformlyOn_weierstrass hw)
    hPw
  -- P is differentiable at w (locally uniform limit of finite products)
  have hPdiff : DifferentiableAt ℂ P w := by
    have htend :=
      (multipliableLocallyUniformlyOn_weierstrass hw).hasProdLocallyUniformlyOn
    have htlu := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp htend
    have hdiff : DifferentiableOn ℂ P s := by
      refine htlu.differentiableOn ?_ hs
      refine Filter.Eventually.of_forall fun b => ?_
      have hfn : (fun x : ℂ => ∏ i ∈ b, weierstrassFactor i x)
          = ∏ i ∈ b, (fun z : ℂ => weierstrassFactor i z) := by
        funext z
        simp [Finset.prod_apply]
      rw [hfn]
      refine DifferentiableOn.finset_prod fun i _ => ?_
      unfold weierstrassFactor
      fun_prop
    exact (hdiff w hws).differentiableAt (hs.mem_nhds hws)
  -- the eventual identity Γ·(z·e^{γz}·P) = 1 near w
  have hone : (fun z => Complex.Gamma z * (z * Complex.exp (z * γc) * P z))
      =ᶠ[nhds w] (fun _ => (1 : ℂ)) := by
    filter_upwards [hs.mem_nhds hws] with z hz
    rw [← hPval z hz, mul_inv_cancel₀ (hΓne z hz)]
  have hlogone : logDeriv
      (fun z => Complex.Gamma z * (z * Complex.exp (z * γc) * P z)) w = 0 := by
    rw [logDeriv_apply, hone.deriv_eq, hone.eq_of_nhds]
    simp
  -- split by logDeriv_mul
  have hΓdiff : DifferentiableAt ℂ Complex.Gamma w := by
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    rw [h] at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hF1ne : w * Complex.exp (w * γc) ≠ 0 :=
    mul_ne_zero hw0 (Complex.exp_ne_zero _)
  have hF1diff : DifferentiableAt ℂ (fun z : ℂ => z * Complex.exp (z * γc)) w := by
    fun_prop
  have hsplit1 := logDeriv_mul (f := Complex.Gamma)
    (g := fun z => z * Complex.exp (z * γc) * P z) w
    (Complex.Gamma_ne_zero_of_re_pos hw) (mul_ne_zero hF1ne hPw)
    hΓdiff (hF1diff.mul hPdiff)
  have hsplit2 := logDeriv_mul (f := fun z : ℂ => z * Complex.exp (z * γc))
    (g := P) w hF1ne hPw hF1diff hPdiff
  have hsplit3 := logDeriv_mul (f := fun z : ℂ => z)
    (g := fun z : ℂ => Complex.exp (z * γc)) w hw0 (Complex.exp_ne_zero _)
    differentiableAt_id (by fun_prop)
  have hlogexp : logDeriv (fun z : ℂ => Complex.exp (z * γc)) w = γc := by
    have hlin : HasDerivAt (fun z : ℂ => z * γc) γc w := by
      simpa using (hasDerivAt_id w).mul_const γc
    have hd := hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  have htsum : ∑' n : ℕ, logDeriv (weierstrassFactor n) w
      = ∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) :=
    tsum_congr fun n => logDeriv_weierstrassFactor n hw
  -- assemble: ψ + (1/w + γ + Σ) = 0
  have h0 := hlogone
  rw [hsplit1, hsplit2, hsplit3, logDeriv_id'] at h0
  rw [hlogexp] at h0
  have hHG' : logDeriv P w
      = ∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) := by
    rw [hPdef]
    rw [show (fun z => ∏' n : ℕ, weierstrassFactor n z)
        = (∏' n : ℕ, weierstrassFactor n ·) from rfl]
    rw [HG]
    exact htsum
  rw [hHG'] at h0
  have hψ : logDeriv Complex.Gamma w = Complex.digamma w := by
    rw [Complex.digamma_def]
  rw [hψ] at h0
  have hflip : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = -∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) := by
    rw [← tsum_neg]
    exact tsum_congr fun n => by ring
  rw [hflip]
  have hone_div : (1 : ℂ) / w = w⁻¹ := one_div w
  linear_combination h0 - hone_div

/-- Step 8a: the telescoping constant for the reindex. -/
lemma tsum_telescope_inv :
    ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) = 1 := by
  set f : ℕ → ℂ := fun k => ((k : ℂ) + 1)⁻¹ with hf
  have hstep : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹ = f n - f (n + 1) := by
    intro n; rw [hf]; push_cast; ring_nf
  have hsum : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹
        = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hn2
    have hreal : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
        = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hcast, Complex.norm_real, hreal,
      Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 2)⁻¹)
      = 1 - ((N : ℂ) + 1)⁻¹ := by
    intro N
    have := Finset.sum_range_sub' f N
    rw [Finset.sum_congr rfl (fun k _ => hstep k), this, hf]
    simp
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 2)⁻¹))
      Filter.atTop (nhds 1) := by
    simp only [htel]
    have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1))
          Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hcast : Filter.Tendsto (fun N : ℕ => (((1 / ((N : ℝ) + 1) : ℝ)) : ℂ))
          Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hreal
      refine hcast.congr fun N => ?_
      push_cast
      rw [one_div]
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_nhds_unique (hsum.hasSum.tendsto_sum_nat) hlim

/-- **Euler's series for the digamma function** (classical): for `Re w > 0`,
`ψ(w) = −γ + Σ_{n≥0} (1/(n+1) − 1/(w+n))`. -/
theorem digamma_eq_neg_gamma_add_tail_series {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = (-(Real.eulerMascheroniConstant : ℂ))
      + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) := by
  have h7 := digamma_eq_neg_gamma_sub_inv_add_tsum hw
  -- summabilities: T1 (the socket-7 tail), the telescope, T2 (the shifted tail)
  have hT1 : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    have hneg := (summable_logDeriv_weierstrassFactor hw).neg
    refine hneg.congr fun n => ?_
    rw [logDeriv_weierstrassFactor n hw]
    ring
  have htel : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹
        = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hn2
    have hreal : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
        = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hcast, Complex.norm_real, hreal,
      Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have hT2 : Summable (fun n : ℕ => ((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    have hsub := hT1.sub htel
    refine hsub.congr fun n => ?_
    ring
  have hTarget : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine hT2.congr fun n => ?_
    push_cast
    ring
  -- the target sum splits at n = 0 into (1 − w⁻¹) + T2
  have hsplit : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹)
      = (1 - w⁻¹) + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [Summable.tsum_eq_zero_add hTarget]
    congr 1
    · norm_num
    · refine tsum_congr fun n => ?_
      push_cast
      ring
  -- T1 = telescope + T2 = 1 + T2
  have hcombine : (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹))
      + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [← Summable.tsum_add htel hT2]
    exact tsum_congr fun n => by ring
  have hT1split : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = 1 + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [← hcombine, tsum_telescope_inv]
  rw [h7, hT1split, hsplit]
  ring

end RH.FieldWeilLevels.ArchKernel
end
section
namespace RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.Thesis
open RH.Thesis MeasureTheory
noncomputable section
/-- The window's analytic transform at a point ρ: the Laplace-type integral of its
autocorrelation against e^{(ρ−½)w}. The zero-side carrier of the W2 split. -/
def zeroTransform (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- Pole match: at ρ = 0 and ρ = 1 the transform is the pole moment squared
(Fubini + substitution u = t + w; evenness of the window). -/
theorem zeroTransform_pole (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    zeroTransform g 0 = (poleMoment g : ℂ) ^ 2 ∧
    zeroTransform g 1 = (poleMoment g : ℂ) ^ 2 := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  -- The Fubini + translation core: `∫ w, autocorr g w * exp(a w) = J(a) * J(-a)`,
  -- with `J(b) := ∫ w, g w * exp(b w)`.
  have hI : ∀ a : ℝ, (∫ w : ℝ, autocorr g w * Real.exp (a * w)) =
      (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ w : ℝ, g w * Real.exp ((-a) * w)) := by
    intro a
    have hswap : (∫ w : ℝ, ∫ t : ℝ, g t * g (t + w) * Real.exp (a * w)) =
        ∫ t : ℝ, ∫ w : ℝ, g t * g (t + w) * Real.exp (a * w) := by
      have hcs : Continuous (Function.uncurry (fun t w : ℝ => g t * g (t + w) * Real.exp (a * w))) ∧
          HasCompactSupport
            (Function.uncurry (fun t w : ℝ => g t * g (t + w) * Real.exp (a * w))) := by
        constructor
        · apply Continuous.mul
          apply Continuous.mul
          · exact hcont.comp continuous_fst
          · exact hcont.comp (continuous_fst.add continuous_snd)
          · exact Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        · apply HasCompactSupport.of_support_subset_isCompact
            (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
              ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
          · exact isCompact_Icc.prod isCompact_Icc
          · rintro ⟨t, w⟩ hmem
            simp only [Function.uncurry, Function.mem_support] at hmem
            have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; ring
            have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; ring
            have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
            have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
            rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
            rw [abs_le] at hb1 hb2
            exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
      exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
    calc (∫ w : ℝ, autocorr g w * Real.exp (a * w))
        = ∫ w : ℝ, (∫ t, g t * g (t + w)) * Real.exp (a * w) := by unfold autocorr; rfl
      _ = ∫ w : ℝ, ∫ t, g t * g (t + w) * Real.exp (a * w) := by
            congr 1; funext w; rw [MeasureTheory.integral_mul_const]
      _ = ∫ t : ℝ, ∫ w : ℝ, g t * g (t + w) * Real.exp (a * w) := hswap
      _ = ∫ t : ℝ, g t * (Real.exp (-(a * t)) * ∫ w : ℝ, g w * Real.exp (a * w)) := by
            congr 1; funext t
            rw [show (∫ w : ℝ, g t * g (t + w) * Real.exp (a * w)) =
                g t * ∫ w : ℝ, g (t + w) * Real.exp (a * w) from by
              rw [← MeasureTheory.integral_const_mul]
              congr 1; funext w; ring]
            congr 1
            have key := MeasureTheory.integral_add_right_eq_self
              (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
              (fun w : ℝ => g w * Real.exp (a * (w - t))) t
            simp only [add_sub_cancel_right] at key
            have keyed : (∫ w : ℝ, g (t + w) * Real.exp (a * w)) =
                ∫ y : ℝ, g y * Real.exp (a * (y - t)) := by
              rw [← key]; congr 1; funext w; rw [add_comm t w]
            rw [keyed]
            rw [show (∫ w : ℝ, g w * Real.exp (a * (w - t))) =
                ∫ w : ℝ, g w * Real.exp (a * w) * Real.exp (-(a * t)) from by
              congr 1; funext w
              rw [show a * (w - t) = a * w + (-(a * t)) by ring, Real.exp_add]; ring]
            rw [MeasureTheory.integral_mul_const]; ring
      _ = (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ w : ℝ, g w * Real.exp ((-a) * w)) := by
            have e1 : (∫ t : ℝ, g t * (Real.exp (-(a * t)) * ∫ w : ℝ, g w * Real.exp (a * w))) =
                (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ t : ℝ, g t * Real.exp (-(a * t))) := by
              rw [mul_comm (∫ w : ℝ, g w * Real.exp (a * w)) _, ← MeasureTheory.integral_mul_const]
              congr 1; funext t; ring
            rw [e1]
            congr 1
            congr 1
            funext t
            rw [neg_mul]
  -- Evenness: `J(b) = J(-b)`.
  have hJsym : ∀ b : ℝ, (∫ w : ℝ, g w * Real.exp (b * w)) = ∫ w : ℝ, g w * Real.exp (-(b * w)) := by
    intro b
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.exp (b * w)) MeasureTheory.volume
    rw [← h]
    congr 1
    funext w
    rw [hg.even w, mul_neg]
  -- Cast bridge: the real integral, cast to ℂ, is `zeroTransform` at `ρ = a + 1/2`.
  have hcast : ∀ a : ℝ, zeroTransform g ((a : ℂ) + 1 / 2) =
      ((∫ w : ℝ, autocorr g w * Real.exp (a * w) : ℝ) : ℂ) := by
    intro a
    unfold zeroTransform
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hJ_neghalf : (∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w)) = poleMoment g := by
    unfold poleMoment
    congr 1
    funext w
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [h0, hcast, hI (-(1 / 2))]
    have hJhalf : (∫ w : ℝ, g w * Real.exp ((-(-(1 / 2) : ℝ)) * w)) = poleMoment g := by
      rw [show (∫ w : ℝ, g w * Real.exp ((-(-(1 / 2) : ℝ)) * w)) =
          ∫ w : ℝ, g w * Real.exp (-((-(1 / 2) : ℝ) * w)) from by
        congr 1; funext w; congr 1; ring]
      rw [← hJsym (-(1 / 2) : ℝ)]
      exact hJ_neghalf
    rw [hJ_neghalf, hJhalf]
    push_cast
    ring
  · have h1 : (1 : ℂ) = ((1 / 2 : ℝ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [h1, hcast, hI (1 / 2 : ℝ)]
    have hJhalf : (∫ w : ℝ, g w * Real.exp ((1 / 2 : ℝ) * w)) = poleMoment g := by
      rw [hJsym (1 / 2 : ℝ)]
      rw [show (∫ w : ℝ, g w * Real.exp (-((1 / 2 : ℝ) * w))) =
          ∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w) from by
        congr 1; funext w; congr 1; ring]
      exact hJ_neghalf
    rw [hJhalf, hJ_neghalf]
    push_cast
    ring

/-- The window's Mellin root: the pole leg `e^{−w/2}` dressed by `e^{ρw}` — the
multiplicative Θ_E8 direction evaluated at ρ. -/
noncomputable def mellinWindow (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- Fubini + translation core for the single-window transform `J_c := ∫ g(w) e^{cw} dw`:
the autocorrelation transform splits as `J_c · J_{-c}`, for every complex `c`
(`hIc` of `zeroTransform_archimedean`, generalized to a standalone lemma). -/
lemma autocorr_ftransform (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (c : ℂ) :
    (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w)) =
      (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
        (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  have hswap : (∫ w : ℝ, ∫ t : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
      ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
    have hcs : Continuous (Function.uncurry
        (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) ∧
        HasCompactSupport (Function.uncurry
          (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) := by
      constructor
      · apply Continuous.mul
        apply Continuous.mul
        · exact Complex.continuous_ofReal.comp (hcont.comp continuous_fst)
        · exact Complex.continuous_ofReal.comp (hcont.comp (continuous_fst.add continuous_snd))
        · exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      · apply HasCompactSupport.of_support_subset_isCompact
          (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
            ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
        · exact isCompact_Icc.prod isCompact_Icc
        · rintro ⟨t, w⟩ hmem
          simp only [Function.uncurry, Function.mem_support] at hmem
          have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; simp
          have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; simp
          have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
          have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
          rw [abs_le] at hb1 hb2
          exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
    exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
  calc (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w))
      = ∫ w : ℝ, (∫ t, (g t : ℂ) * (g (t + w) : ℂ)) * Complex.exp (c * w) := by
          congr 1; funext w
          congr 1
          rw [autocorr, ← integral_complex_ofReal]
          congr 1; funext t; push_cast; ring
    _ = ∫ w : ℝ, ∫ t, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
          congr 1; funext w; rw [MeasureTheory.integral_mul_const]
    _ = ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := hswap
    _ = ∫ t : ℝ, (g t : ℂ) *
          (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) := by
          congr 1; funext t
          rw [show (∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
              (g t : ℂ) * ∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w) from by
            rw [← MeasureTheory.integral_const_mul]
            congr 1; funext w; ring]
          congr 1
          have key := MeasureTheory.integral_add_right_eq_self
            (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
            (fun w : ℝ => (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) t
          have keyed : (∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w)) =
              ∫ y : ℝ, (g y : ℂ) * Complex.exp (c * ((y : ℂ) - (t : ℂ))) := by
            rw [← key]
            congr 1; funext w
            rw [show ((w : ℝ) + t : ℝ) = t + w from by ring, add_comm t w]
            congr 2
            push_cast
            ring
          rw [keyed]
          rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) =
              ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) * Complex.exp (-(c * t)) from by
            congr 1; funext w
            rw [show c * ((w : ℂ) - (t : ℂ)) = c * (w : ℂ) + (-(c * (t : ℂ))) by ring,
              Complex.exp_add]
            ring]
          rw [MeasureTheory.integral_mul_const]; ring
    _ = (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
          (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
          have e1 : (∫ t : ℝ, (g t : ℂ) *
                (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w))) =
              (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
                (∫ t : ℝ, (g t : ℂ) * Complex.exp (-(c * t))) := by
            rw [mul_comm (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) _,
              ← MeasureTheory.integral_mul_const]
            congr 1; funext t; ring
          rw [e1]
          congr 1
          congr 1
          funext t
          rw [neg_mul]

/-- Reflection of the single-window transform: `J_c = J_{-c}` for any complex `c`, from
evenness alone (`hJcsym` of `zeroTransform_archimedean`, generalized to a standalone
lemma). -/
lemma gTransform_symm (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (c : ℂ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp (-(c * w)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w)) MeasureTheory.volume
  rw [← h]
  congr 1
  funext w
  rw [heven w]
  congr 2
  push_cast
  ring

/-- Real evenness of the single-window transform: `∫ g e^{bw} = ∫ g e^{-bw}` for real `b`
(the real-valued companion of `gTransform_symm`, mirroring `hJsym` of `zeroTransform_pole`). -/
lemma gReal_symm (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (b : ℝ) :
    (∫ w : ℝ, g w * Real.exp (b * w)) = ∫ w : ℝ, g w * Real.exp (-(b * w)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => g w * Real.exp (b * w)) MeasureTheory.volume
  rw [← h]
  congr 1
  funext w
  rw [heven w, mul_neg]

/-- Real-to-complex bridge: the single-window transform at a real exponent constant equals
the real integral cast to `ℂ` (the pointwise cast step of `hcast` in `zeroTransform_pole`,
generalized to a standalone lemma). -/
lemma gTransform_ofReal (g : ℝ → ℝ) (a : ℝ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp ((a : ℂ) * (w : ℂ))) =
      ((∫ w : ℝ, g w * Real.exp (a * w) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1
  funext w
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The single-window transform on the critical line is the cosine transform — the sine
part killed by evenness (`hJcval` of `zeroTransform_archimedean`, generalized to a
standalone lemma). -/
lemma gTransform_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w)) =
      (cosTransform g τ : ℂ) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  have hsin0 : (∫ w : ℝ, g w * Real.sin (τ * w)) = 0 := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.sin (τ * w)) MeasureTheory.volume
    have heq : (fun w : ℝ => g (-w) * Real.sin (τ * (-w))) =
        fun w => -(g w * Real.sin (τ * w)) := by
      funext w
      rw [hg.even w, show τ * (-w) = -(τ * w) by ring, Real.sin_neg]
      ring
    rw [heq] at h
    rw [MeasureTheory.integral_neg] at h
    linarith
  have hgsupp : Function.support g ⊆ Set.Icc (-(Real.log x / 2)) (Real.log x / 2) :=
    fun w hw => Set.mem_Icc.mpr (abs_le.mp (hbound w hw))
  have hIntCos : Integrable (fun w : ℝ => g w * Real.cos (τ * w)) := by
    apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.cos (τ * w))
      (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    apply hgsupp
    simp only [Function.mem_support] at hw ⊢
    intro h; apply hw; rw [h]; ring
  have hIntSin : Integrable (fun w : ℝ => g w * Real.sin (τ * w)) := by
    apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.sin (τ * w))
      (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    apply hgsupp
    simp only [Function.mem_support] at hw ⊢
    intro h; apply hw; rw [h]; ring
  have hpt : ∀ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w) =
      ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
    intro w
    rw [show ((τ : ℂ) * Complex.I) * (w : ℂ) = ((τ : ℂ) * (w : ℂ)) * Complex.I from by ring,
      show (τ : ℂ) * (w : ℂ) = ((τ * w : ℝ) : ℂ) from by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  calc (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w))
      = ∫ w : ℝ,
          ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
        simp_rw [hpt]
    _ = (∫ w : ℝ, ((g w * Real.cos (τ * w) : ℝ) : ℂ)) +
        ∫ w : ℝ, Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) :=
        integral_add (hIntCos.ofReal) (hIntSin.ofReal.const_mul Complex.I)
    _ = ((∫ w : ℝ, g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_complex_ofReal,
          hsin0]
    _ = (cosTransform g τ : ℂ) := by unfold cosTransform; simp

/-- **The square**: the transform of every window is a perfect square at EVERY ρ —
the multiplicative root-shifting square (assembly design, layer 1). The two previously
proved identities (`zeroTransform_pole`, `zeroTransform_archimedean`) are its ρ = 0, 1
and critical-line specializations. -/
theorem zeroTransform_sq (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    zeroTransform g ρ = (mellinWindow g ρ) ^ 2 := by
  unfold zeroTransform mellinWindow
  rw [autocorr_ftransform x g hg (ρ - 1 / 2)]
  have hsym := gTransform_symm g hg.even (ρ - 1 / 2)
  have hrw : (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-(ρ - 1 / 2)) * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * w) := by
    rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-(ρ - 1 / 2)) * w)) =
        ∫ w : ℝ, (g w : ℂ) * Complex.exp (-((ρ - 1 / 2) * w)) from by
      congr 1; funext w; rw [neg_mul]]
    exact hsym.symm
  rw [hrw]
  ring

/-- The root at the pole points is the pole moment. -/
theorem mellinWindow_pole (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    mellinWindow g 0 = (poleMoment g : ℂ) ∧ mellinWindow g 1 = (poleMoment g : ℂ) := by
  have hnegHalf : (∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w)) = poleMoment g := by
    unfold poleMoment
    congr 1
    funext w
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · unfold mellinWindow
    rw [show ((0 : ℂ) - 1 / 2) = (((-(1 / 2) : ℝ)) : ℂ) from by push_cast; ring]
    rw [gTransform_ofReal g (-(1 / 2))]
    rw [hnegHalf]
  · unfold mellinWindow
    rw [show ((1 : ℂ) - 1 / 2) = ((1 / 2 : ℝ) : ℂ) from by push_cast; ring]
    rw [gTransform_ofReal g (1 / 2)]
    rw [gReal_symm g hg.even (1 / 2)]
    rw [show (∫ w : ℝ, g w * Real.exp (-((1 / 2 : ℝ) * w))) =
        ∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w) from by
      congr 1; funext w; congr 1; ring]
    rw [hnegHalf]

/-- The root on the critical line is the cosine transform. -/
theorem mellinWindow_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I) = (cosTransform g τ : ℂ) := by
  unfold mellinWindow
  rw [show (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I from by ring]
  exact gTransform_critical x g hg τ

end
end RH.FieldWeilLevels.ExplicitFormulaWindows
end
section
namespace RH.FieldWeilLevels.ArchWeld
open RH.Thesis
open Complex
/-- The Γℝ-factor is differentiable where `Re s > 0`. -/
lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have : (s / 2).re = (-(m : ℂ)).re := by rw [h]
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : s.re / 2 > 0 := by positivity
    simp_all
    linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hgamma : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    have := Complex.differentiableAt_Gamma (s / 2) h2
    exact this.comp s (by fun_prop)
  have : DifferentiableAt ℂ
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2)) s := hpow.mul hgamma
  exact this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (Gammaℝ_def z))

/-- **The log-derivative of the completed-zeta Γ-factor**:
`logDeriv Γℝ(s) = −(log π)/2 + ψ(s/2)/2` for `Re s > 0`. -/
theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log Real.pi) / 2 + digamma (s / 2) / 2 := by
  have h2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have : (s / 2).re = (-(m : ℂ)).re := by rw [h]
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : s.re / 2 > 0 := by positivity
    simp_all
    linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- logDeriv of the power factor: π^(−s/2) = exp((−s/2)·log π).
  have hpow_eq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      = fun z : ℂ => cexp ((-z / 2) * Complex.log Real.pi) := by
    funext z
    rw [cpow_def_of_ne_zero hπ]
    ring_nf
  have hpow_logDeriv : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s
      = -(Complex.log Real.pi) / 2 := by
    rw [hpow_eq, logDeriv_apply]
    have hlin : HasDerivAt (fun z : ℂ => -z / 2 * Complex.log Real.pi)
        (-1 / 2 * Complex.log Real.pi) s := by
      simpa using (((hasDerivAt_id s).neg.div_const 2).mul_const (Complex.log Real.pi))
    rw [hlin.cexp.deriv]
    have hne : cexp (-s / 2 * Complex.log Real.pi) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  -- logDeriv of the Gamma factor via the chain rule.
  have hgamma_logDeriv : logDeriv (fun z : ℂ => Gamma (z / 2)) s
      = digamma (s / 2) / 2 := by
    have hcomp : (fun z : ℂ => Gamma (z / 2)) = Gamma ∘ (fun z : ℂ => z / 2) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (Complex.differentiableAt_Gamma _ h2) (by fun_prop)
    rw [hcomp, hstep, ← Complex.digamma_def]
    have hderiv : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
      simp
    rw [hderiv]
    ring
  -- Assemble via logDeriv_mul.
  have hGne : Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero h2
  have hPne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hπ]
    exact Complex.exp_ne_zero _
  have hGdiff : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ h2).comp s (by fun_prop)
  have hPdiff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hπ)
  have hfun : Gammaℝ = fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) :=
    funext Gammaℝ_def
  rw [hfun, logDeriv_mul s hPne hGne hPdiff hGdiff, hpow_logDeriv, hgamma_logDeriv]
  have hlog : Complex.log Real.pi = (Real.log Real.pi : ℂ) := by
    rw [Complex.ofReal_log Real.pi_pos.le]
  rw [hlog]

/-- **THE ARCH WELD**: the window form's archimedean kernel is twice the
real part of the Γ-factor's log-derivative on the critical line —
`archKernel τ = 2·Re(logDeriv Γℝ(½ + iτ))`. -/
theorem archKernel_eq_two_re_logDeriv_Gammaℝ (τ : ℝ) :
    archKernel τ = 2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re := by
  have hre : (0 : ℝ) < (1 / 2 + (τ : ℂ) * I).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [logDeriv_Gammaℝ hre]
  have harg : (1 / 2 + (τ : ℂ) * I) / 2 = 1 / 4 + (τ : ℂ) / 2 * I := by ring
  rw [harg]
  unfold archKernel
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
  ring_nf

end RH.FieldWeilLevels.ArchWeld
end
section
namespace RH.FieldWeilLevels.GuinandWeil
open RH.Thesis
open RH.Thesis MeasureTheory Filter
open RH.FieldWeilLevels.ExplicitFormulaWindows
/-- One integration-by-parts step against the oscillatory kernel `e^{iτw}`:
for a `C¹`, compactly supported `F` with derivative `F'` (also continuous and
compactly supported) and `τ ≠ 0`, the oscillatory integral of `F` equals
`-(1/(iτ))` times that of `F'`. Boundary terms vanish since `F` is compactly
supported (the `_of_integrable` IBP: three compact-support integrabilities in
place of the boundary limits). -/
lemma ibp_step (F F' : ℝ → ℂ) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFco : Continuous F) (hF'co : Continuous F')
    (hFcs : HasCompactSupport F) (hF'cs : HasCompactSupport F') :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = -(1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
  have hexpcont : Continuous (fun w : ℝ => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
    apply Complex.continuous_exp.comp; fun_prop
  set v : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) / ((τ : ℂ) * Complex.I)
    with hvdef
  have hvcont : Continuous v := hexpcont.div_const _
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => (τ : ℂ) * (w : ℂ) * Complex.I)
        ((τ : ℂ) * Complex.I) w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using (h1.const_mul (τ : ℂ)).mul_const Complex.I
    have hdiv := (hinner.cexp).div_const ((τ : ℂ) * Complex.I)
    rwa [mul_div_assoc, div_self hτI, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) :=
    (hFco.mul hexpcont).integrable_of_hasCompactSupport hFcs.mul_right
  have int2 : Integrable (fun w : ℝ => F' w * v w) :=
    (hF'co.mul hvcont).integrable_of_hasCompactSupport hF'cs.mul_right
  have int3 : Integrable (fun w : ℝ => F w * v w) :=
    (hFco.mul hvcont).integrable_of_hasCompactSupport hFcs.mul_right
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / ((τ : ℂ) * Complex.I)) *
            (F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-- Product rule for `P(w)·e^{cw}`: the derivative is `(P'(w) + c·P(w))·e^{cw}`.
The building block for the `C²` derivative ladder of `h = (g:ℂ)·e^{(σ-½)w}`. -/
lemma deriv_Pcexp (c : ℂ) (P P' : ℝ → ℂ) (hP : ∀ w, HasDerivAt P (P' w) w) (w : ℝ) :
    HasDerivAt (fun w : ℝ => P w * Complex.exp (c * (w : ℂ)))
      ((P' w + c * P w) * Complex.exp (c * (w : ℂ))) w := by
  have e2 : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (Complex.exp (c * (w : ℂ)) * c) w := by
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    exact hinner.cexp
  have hm := (hP w).mul e2
  have hcalc : P' w * Complex.exp (c * (w : ℂ)) + P w * (Complex.exp (c * (w : ℂ)) * c)
      = (P' w + c * P w) * Complex.exp (c * (w : ℂ)) := by ring
  rwa [hcalc] at hm

/-- **W3 stage 1 — vertical-line decay**: on every vertical line the window
transform decays quadratically, by double integration by parts (windows are
smooth with compact support, so boundary terms die and two derivatives buy
`τ⁻²`). -/
lemma mellinWindow_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) :
    ∃ C : ℝ, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ^2) := by
  -- Smoothness ladder: g is `C^∞`, so `g`, `deriv g` are differentiable and
  -- `g`, `deriv g`, `deriv (deriv g)` are continuous.
  obtain ⟨hg_diff, hdg_C⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  obtain ⟨hdg_diff, hddg_C⟩ := contDiff_infty_iff_deriv.mp hdg_C
  have hg_cont : Continuous g := hg.smooth.continuous
  have hdg_cont : Continuous (deriv g) := hdg_C.continuous
  have hddg_cont : Continuous (deriv (deriv g)) := hddg_C.continuous
  have hg_hasDeriv : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun w => (hg_diff w).hasDerivAt
  have hdg_hasDeriv : ∀ w : ℝ, HasDerivAt (deriv g) (deriv (deriv g) w) w :=
    fun w => (hdg_diff w).hasDerivAt
  -- Compact support of g (window support ⊆ a compact box).
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  set c : ℂ := (σ : ℂ) - 1 / 2 with hcdef
  -- The dressed window `h = (g:ℂ)·e^{cw}` and its first two derivatives.
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (c * (w : ℂ)) with hh
  set h1 : ℝ → ℂ := fun w => (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) * Complex.exp (c * (w : ℂ))
    with hh1
  set h2 : ℝ → ℂ := fun w =>
      ((((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) + c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)))
        * Complex.exp (c * (w : ℂ)) with hh2
  have hcexpc : Continuous (fun w : ℝ => Complex.exp (c * (w : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- Continuity of h, h1, h2.
  have hh_cont : Continuous h := by
    rw [hh]; exact (Complex.continuous_ofReal.comp hg_cont).mul hcexpc
  have hh1_cont : Continuous h1 := by
    rw [hh1]
    exact ((Complex.continuous_ofReal.comp hdg_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))).mul hcexpc
  have hh2_cont : Continuous h2 := by
    rw [hh2]
    have cA : Continuous (fun w : ℝ => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hddg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdg_cont))
    have cB : Continuous (fun w : ℝ => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) :=
      (Complex.continuous_ofReal.comp hdg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))
    exact (cA.add (continuous_const.mul cB)).mul hcexpc
  -- Derivative chain: h' = h1, h1' = h2.
  have hderiv_h : ∀ w : ℝ, HasDerivAt h (h1 w) w := by
    intro w
    rw [hh, hh1]
    exact deriv_Pcexp c (fun w => (g w : ℂ)) (fun w => ((deriv g w : ℝ) : ℂ))
      (fun w => (hg_hasDeriv w).ofReal_comp) w
  have hderiv_h1 : ∀ w : ℝ, HasDerivAt h1 (h2 w) w := by
    intro w
    rw [hh1, hh2]
    exact deriv_Pcexp c (fun w => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))
      (fun w => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ))
      (fun w => ((hdg_hasDeriv w).ofReal_comp).add (((hg_hasDeriv w).ofReal_comp).const_mul c)) w
  -- Compact support of h, h1, h2, all supported inside `tsupport g`.
  have hzero : ∀ w : ℝ, w ∉ tsupport g →
      g w = 0 ∧ deriv g w = 0 ∧ deriv (deriv g) w = 0 := by
    have htdg : tsupport (deriv g) ⊆ tsupport g :=
      closure_minimal support_deriv_subset isClosed_closure
    intro w hw
    refine ⟨image_eq_zero_of_notMem_tsupport hw, ?_, ?_⟩
    · by_contra hne
      exact hw (support_deriv_subset (Function.mem_support.mpr hne))
    · by_contra hne
      exact hw (htdg (support_deriv_subset (Function.mem_support.mpr hne)))
  have hh_cs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, _, _⟩ := hzero w hc
    exact hw (by rw [hh]; simp [hg0])
  have hh1_cs : HasCompactSupport h1 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, _⟩ := hzero w hc
    exact hw (by rw [hh1]; simp [hg0, hdg0])
  have hh2_cs : HasCompactSupport h2 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, hddg0⟩ := hzero w hc
    exact hw (by rw [hh2]; simp [hg0, hdg0, hddg0])
  -- The window transform on the vertical line is the oscillatory integral of h.
  have hmw : ∀ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    intro τ
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh]
    have hexp : ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
        = c * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I := by rw [hcdef]; ring
    rw [hexp, Complex.exp_add]
    ring
  refine ⟨2 * (∫ w : ℝ, ‖h w‖) + 2 * (∫ w : ℝ, ‖h2 w‖), fun τ => ?_⟩
  rw [hmw τ]
  -- Per-τ analytic facts.
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hnormτI : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ∀ X : ℂ,
      ‖-(1 / ((τ : ℂ) * Complex.I)) * (-(1 / ((τ : ℂ) * Complex.I)) * X)‖ = (1 / τ ^ 2) * ‖X‖ := by
    intro X
    have h1n : ‖(1 : ℂ) / ((τ : ℂ) * Complex.I)‖ = 1 / |τ| := by
      rw [norm_div, norm_one, hnormτI]
    rw [norm_mul, norm_neg, norm_mul, norm_neg, h1n, ← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  have hIh_nonneg : 0 ≤ ∫ w : ℝ, ‖h w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hIh2_nonneg : 0 ≤ ∫ w : ℝ, ‖h2 w‖ := integral_nonneg (fun w => norm_nonneg _)
  -- Flat bound (all τ) and the τ⁻² bound (τ ≠ 0).
  have hflat : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ ∫ w : ℝ, ‖h w‖ := by
    calc ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, ‖h w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have htau2 : τ ≠ 0 → ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (1 / τ ^ 2) * ∫ w : ℝ, ‖h2 w‖ := by
    intro hτ
    rw [ibp_step h h1 τ hτ hderiv_h hh_cont hh1_cont hh_cs hh1_cs,
      ibp_step h1 h2 τ hτ hderiv_h1 hh1_cont hh2_cont hh1_cs hh2_cs, hconst]
    have hb : ‖∫ w : ℝ, h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w : ℝ, ‖h2 w‖ := by
      calc ‖∫ w : ℝ, h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖h2 w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    gcongr
  -- Assemble: `‖I‖·(1+τ²) = ‖I‖ + ‖I‖·τ² ≤ 2∫‖h‖ + 2∫‖h₂‖ = C`.
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
  have e1 : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ 2 * ∫ w : ℝ, ‖h w‖ := by linarith [hflat, hIh_nonneg]
  have e2 : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
      ≤ 2 * ∫ w : ℝ, ‖h2 w‖ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]; linarith [hIh2_nonneg]
    · have hb := htau2 h0
      calc ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
          ≤ ((1 / τ ^ 2) * ∫ w : ℝ, ‖h2 w‖) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ∫ w : ℝ, ‖h2 w‖ := by
            rw [mul_comm, ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 h0), one_mul]
        _ ≤ 2 * ∫ w : ℝ, ‖h2 w‖ := by linarith [hIh2_nonneg]
  have expand : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
      = ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        + ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2 := by ring
  rw [expand]
  linarith [e1, e2]

open RH.Thesis MeasureTheory Filter
open RH.FieldWeilLevels.ExplicitFormulaWindows
/-- Local re-derivation of the private `ibp_step`: one integration-by-parts step
against `e^{iτw}`. -/
lemma ibp_step2 (F F' : ℝ → ℂ) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFco : Continuous F) (hF'co : Continuous F')
    (hFcs : HasCompactSupport F) (hF'cs : HasCompactSupport F') :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = -(1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
  have hexpcont : Continuous (fun w : ℝ => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
    apply Complex.continuous_exp.comp; fun_prop
  set v : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) / ((τ : ℂ) * Complex.I)
    with hvdef
  have hvcont : Continuous v := hexpcont.div_const _
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => (τ : ℂ) * (w : ℂ) * Complex.I)
        ((τ : ℂ) * Complex.I) w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using (h1.const_mul (τ : ℂ)).mul_const Complex.I
    have hdiv := (hinner.cexp).div_const ((τ : ℂ) * Complex.I)
    rwa [mul_div_assoc, div_self hτI, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) :=
    (hFco.mul hexpcont).integrable_of_hasCompactSupport hFcs.mul_right
  have int2 : Integrable (fun w : ℝ => F' w * v w) :=
    (hF'co.mul hvcont).integrable_of_hasCompactSupport hF'cs.mul_right
  have int3 : Integrable (fun w : ℝ => F w * v w) :=
    (hFco.mul hvcont).integrable_of_hasCompactSupport hFcs.mul_right
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / ((τ : ℂ) * Complex.I)) *
            (F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-- Abstract `C²` decay: for `F` with continuous compactly supported derivative
ladder `F → F1 → F2`, the oscillatory integral decays like `1/(1+τ²)` with the
explicit constant `2∫‖F‖ + 2∫‖F2‖`. -/
lemma osc_decay_C2 (F F1 F2 : ℝ → ℂ)
    (hFco : Continuous F) (hF1co : Continuous F1) (hF2co : Continuous F2)
    (hFcs : HasCompactSupport F) (hF1cs : HasCompactSupport F1) (hF2cs : HasCompactSupport F2)
    (hd1 : ∀ w, HasDerivAt F (F1 w) w) (hd2 : ∀ w, HasDerivAt F1 (F2 w) w) (τ : ℝ) :
    ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (2 * (∫ w : ℝ, ‖F w‖) + 2 * (∫ w : ℝ, ‖F2 w‖)) / (1 + τ ^ 2) := by
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hnormτI : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ∀ X : ℂ,
      ‖-(1 / ((τ : ℂ) * Complex.I)) * (-(1 / ((τ : ℂ) * Complex.I)) * X)‖ = (1 / τ ^ 2) * ‖X‖ := by
    intro X
    have h1n : ‖(1 : ℂ) / ((τ : ℂ) * Complex.I)‖ = 1 / |τ| := by
      rw [norm_div, norm_one, hnormτI]
    rw [norm_mul, norm_neg, norm_mul, norm_neg, h1n, ← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  have hIh_nonneg : 0 ≤ ∫ w : ℝ, ‖F w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hIh2_nonneg : 0 ≤ ∫ w : ℝ, ‖F2 w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hflat : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ ∫ w : ℝ, ‖F w‖ := by
    calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, ‖F w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have htau2 : τ ≠ 0 → ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (1 / τ ^ 2) * ∫ w : ℝ, ‖F2 w‖ := by
    intro hτ
    rw [ibp_step2 F F1 τ hτ hd1 hFco hF1co hFcs hF1cs,
      ibp_step2 F1 F2 τ hτ hd2 hF1co hF2co hF1cs hF2cs, hconst]
    have hb : ‖∫ w : ℝ, F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w : ℝ, ‖F2 w‖ := by
      calc ‖∫ w : ℝ, F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖F2 w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    gcongr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
  have e1 : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ 2 * ∫ w : ℝ, ‖F w‖ := by linarith [hflat, hIh_nonneg]
  have e2 : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
      ≤ 2 * ∫ w : ℝ, ‖F2 w‖ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]; linarith [hIh2_nonneg]
    · have hb := htau2 h0
      calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
          ≤ ((1 / τ ^ 2) * ∫ w : ℝ, ‖F2 w‖) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ∫ w : ℝ, ‖F2 w‖ := by
            rw [mul_comm, ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 h0), one_mul]
        _ ≤ 2 * ∫ w : ℝ, ‖F2 w‖ := by linarith [hIh2_nonneg]
  have expand : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
      = ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        + ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2 := by ring
  rw [expand]
  linarith [e1, e2]

/-- Local re-derivation of the private `deriv_Pcexp`: product rule for `P(w)·e^{cw}`. -/
lemma deriv_Pcexp2 (c : ℂ) (P P' : ℝ → ℂ) (hP : ∀ w, HasDerivAt P (P' w) w) (w : ℝ) :
    HasDerivAt (fun w : ℝ => P w * Complex.exp (c * (w : ℂ)))
      ((P' w + c * P w) * Complex.exp (c * (w : ℂ))) w := by
  have e2 : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (Complex.exp (c * (w : ℂ)) * c) w := by
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    exact hinner.cexp
  have hm := (hP w).mul e2
  have hcalc : P' w * Complex.exp (c * (w : ℂ)) + P w * (Complex.exp (c * (w : ℂ)) * c)
      = (P' w + c * P w) * Complex.exp (c * (w : ℂ)) := by ring
  rwa [hcalc] at hm

/-- On the window support, the real exponential weight `e^{c·w}` is dominated by
`E := e^{K·L}` whenever `|c| ≤ K` and the support radius is `≤ L`. -/
lemma exp_supp_bound (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hsupp : ∀ w, L < |w| → φ w = 0)
    (c K E : ℝ) (hK : 0 ≤ K) (hc : |c| ≤ K) (hE : Real.exp (K * L) ≤ E) :
    ∀ w, ‖φ w‖ * Real.exp (c * w) ≤ E * ‖φ w‖ := by
  intro w
  rcases le_or_gt (|w|) L with hw | hw
  · have hcw : c * w ≤ K * L := by
      calc c * w ≤ |c * w| := le_abs_self _
        _ = |c| * |w| := abs_mul c w
        _ ≤ K * L := mul_le_mul hc hw (abs_nonneg _) hK
    have hexp : Real.exp (c * w) ≤ E := le_trans (Real.exp_le_exp.mpr hcw) hE
    calc ‖φ w‖ * Real.exp (c * w) ≤ ‖φ w‖ * E :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = E * ‖φ w‖ := mul_comm _ _
  · rw [hsupp w hw]; simp

/-- **W3 stage 1b — decay uniform over a compact σ-interval**: one constant
serves every vertical line with real part in `[a, b]`. -/
lemma mellinWindow_decay_uniform (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (a b : ℝ) :
    ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ^2) := by
  -- σ-independent smoothness ladder of g.
  obtain ⟨hg_diff, hdg_C⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  obtain ⟨hdg_diff, hddg_C⟩ := contDiff_infty_iff_deriv.mp hdg_C
  have hg_cont : Continuous g := hg.smooth.continuous
  have hdg_cont : Continuous (deriv g) := hdg_C.continuous
  have hddg_cont : Continuous (deriv (deriv g)) := hddg_C.continuous
  have hg_hasDeriv : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun w => (hg_diff w).hasDerivAt
  have hdg_hasDeriv : ∀ w : ℝ, HasDerivAt (deriv g) (deriv (deriv g) w) w :=
    fun w => (hdg_diff w).hasDerivAt
  -- Compact support ladder for g, g', g''.
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hdgcs : HasCompactSupport (deriv g) := hgcs.deriv
  have hddgcs : HasCompactSupport (deriv (deriv g)) := hgcs.deriv.deriv
  -- Support radius facts.
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hsupp_g : ∀ w, L < |w| → g w = 0 := hg.support
  have htsupp_g : tsupport g ⊆ Set.Icc (-L) L := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have htdg : tsupport (deriv g) ⊆ tsupport g :=
    closure_minimal support_deriv_subset isClosed_closure
  have htddg : tsupport (deriv (deriv g)) ⊆ tsupport g :=
    (closure_minimal support_deriv_subset isClosed_closure).trans htdg
  have hsupp_dg : ∀ w, L < |w| → deriv g w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      have hin : w ∈ Set.Icc (-L) L := htsupp_g (htdg hmem)
      rw [Set.mem_Icc] at hin
      exact (not_le.mpr hw) (abs_le.mpr hin))
  have hsupp_ddg : ∀ w, L < |w| → deriv (deriv g) w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      have hin : w ∈ Set.Icc (-L) L := htsupp_g (htddg hmem)
      rw [Set.mem_Icc] at hin
      exact (not_le.mpr hw) (abs_le.mpr hin))
  have hzero : ∀ w : ℝ, w ∉ tsupport g →
      g w = 0 ∧ deriv g w = 0 ∧ deriv (deriv g) w = 0 := by
    intro w hw
    exact ⟨image_eq_zero_of_notMem_tsupport hw,
      image_eq_zero_of_notMem_tsupport (fun h => hw (htdg h)),
      image_eq_zero_of_notMem_tsupport (fun h => hw (htddg h))⟩
  -- Uniform constants over `[a, b]`.
  set K : ℝ := |a - 1/2| + |b - 1/2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  -- The uniform envelope `ψ` for the second-derivative window.
  set ψ : ℝ → ℝ := fun w => ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖ with hψdef
  have hψnonneg : ∀ w, 0 ≤ ψ w := by intro w; rw [hψdef]; positivity
  have hsupp_ψ : ∀ w, L < |w| → ψ w = 0 := by
    intro w hw
    simp only [hψdef]
    rw [hsupp_g w hw, hsupp_dg w hw, hsupp_ddg w hw]
    simp
  have hψcont : Continuous ψ := by
    rw [hψdef]
    exact ((hddg_cont.norm).add (continuous_const.mul hdg_cont.norm)).add
      (continuous_const.mul hg_cont.norm)
  have hψcs : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hsupp_ψ w h))
  -- Integrability of the two real envelopes.
  have hint_gn : Integrable (fun w => ‖g w‖) :=
    (hg_cont.norm).integrable_of_hasCompactSupport hgcs.norm
  have hint_ψ : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψcs
  -- The uniform constant.
  refine ⟨2 * (E * ∫ w, ‖g w‖) + 2 * (E * ∫ w, ψ w), ?_⟩
  intro σ hσ τ
  rw [Set.mem_Icc] at hσ
  obtain ⟨hσa, hσb⟩ := hσ
  have hσc : |σ - 1/2| ≤ K := by
    rw [hKdef, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (a - 1/2), abs_nonneg (b - 1/2), hσa]
    · nlinarith [le_abs_self (b - 1/2), abs_nonneg (a - 1/2), hσb]
  -- The dressed window `h = (g:ℂ)·e^{cw}` and its first two derivatives at this `σ`.
  set c : ℂ := (σ : ℂ) - 1 / 2 with hcdef
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (c * (w : ℂ)) with hh
  set h1 : ℝ → ℂ := fun w => (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) * Complex.exp (c * (w : ℂ))
    with hh1
  set h2 : ℝ → ℂ := fun w =>
      ((((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
          c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)))
        * Complex.exp (c * (w : ℂ)) with hh2
  have hcexpc : Continuous (fun w : ℝ => Complex.exp (c * (w : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hh_cont : Continuous h := by
    rw [hh]; exact (Complex.continuous_ofReal.comp hg_cont).mul hcexpc
  have hh1_cont : Continuous h1 := by
    rw [hh1]
    exact ((Complex.continuous_ofReal.comp hdg_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))).mul hcexpc
  have hh2_cont : Continuous h2 := by
    rw [hh2]
    have cA : Continuous (fun w : ℝ => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hddg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdg_cont))
    have cB : Continuous (fun w : ℝ => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) :=
      (Complex.continuous_ofReal.comp hdg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))
    exact (cA.add (continuous_const.mul cB)).mul hcexpc
  have hderiv_h : ∀ w : ℝ, HasDerivAt h (h1 w) w := by
    intro w
    rw [hh, hh1]
    exact deriv_Pcexp2 c (fun w => (g w : ℂ)) (fun w => ((deriv g w : ℝ) : ℂ))
      (fun w => (hg_hasDeriv w).ofReal_comp) w
  have hderiv_h1 : ∀ w : ℝ, HasDerivAt h1 (h2 w) w := by
    intro w
    rw [hh1, hh2]
    exact deriv_Pcexp2 c (fun w => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))
      (fun w => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ))
      (fun w => ((hdg_hasDeriv w).ofReal_comp).add (((hg_hasDeriv w).ofReal_comp).const_mul c)) w
  have hh_cs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, _, _⟩ := hzero w hc
    exact hw (by rw [hh]; simp [hg0])
  have hh1_cs : HasCompactSupport h1 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, _⟩ := hzero w hc
    exact hw (by rw [hh1]; simp [hg0, hdg0])
  have hh2_cs : HasCompactSupport h2 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, hddg0⟩ := hzero w hc
    exact hw (by rw [hh2]; simp [hg0, hdg0, hddg0])
  have hmw : mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh]
    have hexp : ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
        = c * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I := by rw [hcdef]; ring
    rw [hexp, Complex.exp_add]
    ring
  -- Uniform pointwise domination of the norms.
  have hnexp : ∀ w : ℝ, ‖Complex.exp (c * (w : ℂ))‖ = Real.exp ((σ - 1/2) * w) := by
    intro w
    rw [show c * (w : ℂ) = (((σ - 1/2) * w : ℝ) : ℂ) by rw [hcdef]; push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hcnorm : ‖c‖ ≤ K := by
    have : ‖c‖ = |σ - 1/2| := by
      rw [show c = (((σ - 1/2 : ℝ)) : ℂ) by rw [hcdef]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [this]; exact hσc
  have hh_bd : ∀ w, ‖h w‖ ≤ E * ‖g w‖ := by
    intro w
    have : ‖h w‖ = ‖g w‖ * Real.exp ((σ - 1/2) * w) := by
      simp only [hh, norm_mul, Complex.norm_real, hnexp w]
    rw [this]
    exact exp_supp_bound g L hLnonneg hsupp_g (σ - 1/2) K E hKnonneg hσc hEdef.ge w
  have hh2_bd : ∀ w, ‖h2 w‖ ≤ E * ψ w := by
    intro w
    have hnorm2 : ‖h2 w‖ ≤ ψ w * Real.exp ((σ - 1/2) * w) := by
      simp only [hh2, norm_mul, hnexp w]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have nA := Complex.norm_real (deriv (deriv g) w)
      have nB := Complex.norm_real (deriv g w)
      have nG := Complex.norm_real (g w)
      have hcnn : 0 ≤ ‖c‖ := norm_nonneg _
      show ‖(((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
          c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖
          ≤ ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖
      calc ‖(((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
              c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖
          ≤ ‖((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)‖ +
              ‖c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖ := norm_add_le _ _
        _ ≤ (‖deriv (deriv g) w‖ + ‖c‖ * ‖deriv g w‖) +
              ‖c‖ * (‖deriv g w‖ + ‖c‖ * ‖g w‖) := by
            apply add_le_add
            · calc ‖((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)‖
                  ≤ ‖((deriv (deriv g) w : ℝ) : ℂ)‖ + ‖c * ((deriv g w : ℝ) : ℂ)‖ :=
                    norm_add_le _ _
                _ = ‖deriv (deriv g) w‖ + ‖c‖ * ‖deriv g w‖ := by rw [norm_mul, nA, nB]
            · rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ hcnn
              calc ‖((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)‖
                  ≤ ‖((deriv g w : ℝ) : ℂ)‖ + ‖c * (g w : ℂ)‖ := norm_add_le _ _
                _ = ‖deriv g w‖ + ‖c‖ * ‖g w‖ := by rw [norm_mul, nB, nG]
        _ = ‖deriv (deriv g) w‖ + 2 * (‖c‖ * ‖deriv g w‖) + (‖c‖ * ‖c‖) * ‖g w‖ := by ring
        _ ≤ ‖deriv (deriv g) w‖ + 2 * (K * ‖deriv g w‖) + (K * K) * ‖g w‖ := by
            gcongr
        _ = ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖ := by ring
    refine le_trans hnorm2 ?_
    have e := exp_supp_bound ψ L hLnonneg hsupp_ψ (σ - 1/2) K E hKnonneg hσc hEdef.ge w
    rwa [Real.norm_of_nonneg (hψnonneg w)] at e
  -- Integral domination.
  have int_h_le : (∫ w, ‖h w‖) ≤ E * ∫ w, ‖g w‖ := by
    have hb : (∫ w, ‖h w‖) ≤ ∫ w, E * ‖g w‖ := by
      apply integral_mono_of_nonneg
      · filter_upwards with w using norm_nonneg _
      · exact hint_gn.const_mul E
      · filter_upwards with w using hh_bd w
    rwa [integral_const_mul] at hb
  have int_h2_le : (∫ w, ‖h2 w‖) ≤ E * ∫ w, ψ w := by
    have hb : (∫ w, ‖h2 w‖) ≤ ∫ w, E * ψ w := by
      apply integral_mono_of_nonneg
      · filter_upwards with w using norm_nonneg _
      · exact hint_ψ.const_mul E
      · filter_upwards with w using hh2_bd w
    rwa [integral_const_mul] at hb
  -- Assemble.
  rw [hmw]
  refine le_trans
    (osc_decay_C2 h h1 h2 hh_cont hh1_cont hh2_cont hh_cs hh1_cs hh2_cs hderiv_h hderiv_h1 τ) ?_
  gcongr

open RH.Thesis MeasureTheory Filter
open RH.FieldWeilLevels.ExplicitFormulaWindows
/-- **Brick A1**: the window transform `mellinWindow g` is entire in `ρ`. -/
theorem mellinWindow_differentiable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Differentiable ℂ (mellinWindow g) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hsupp_g : ∀ w, L < |w| → g w = 0 := hg.support
  intro s₀
  set F : ℂ → ℝ → ℂ := fun s w => (g w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ)) with hFdef
  set F' : ℂ → ℝ → ℂ := fun s w => (g w : ℂ) * (w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ))
    with hF'def
  set φ : ℝ → ℝ := fun w => w * g w with hφdef
  have hsupp_φ : ∀ w, L < |w| → φ w = 0 := by
    intro w hw; rw [hφdef]; simp [hsupp_g w hw]
  have hφcont : Continuous φ := by rw [hφdef]; exact continuous_id.mul hg_cont
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hsupp_φ w h))
  have hFcont : ∀ s : ℂ, Continuous (F s) := by
    intro s
    rw [hFdef]
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF'cont : ∀ s : ℂ, Continuous (F' s) := by
    intro s
    rw [hF'def]
    exact ((Complex.continuous_ofReal.comp hg_cont).mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hFs0_cs : HasCompactSupport (F s₀) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    refine abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) ?_)
    rw [hFdef]; simp [hsupp_g w h]
  have hF_int : Integrable (F s₀) := (hFcont s₀).integrable_of_hasCompactSupport hFs0_cs
  have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall (fun s => (hFcont s).aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := (hF'cont s₀).aestronglyMeasurable
  have hFnorm : ∀ (s : ℂ) (w : ℝ), ‖F' s w‖ = ‖φ w‖ * Real.exp ((s.re - 1 / 2) * w) := by
    intro s w
    have hre : ((s - 1 / 2) * (w : ℂ)).re = (s.re - 1 / 2) * w := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [hF'def, hφdef]
    simp only
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp, hre, norm_mul]
    ring
  set K : ℝ := 1 + |s₀.re - 1 / 2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  have hbound_integrable : Integrable (fun w => E * ‖φ w‖) :=
    (hφcont.norm.integrable_of_hasCompactSupport hφcs.norm).const_mul E
  have hcbound : ∀ s : ℂ, ‖s - s₀‖ < 1 → |s.re - 1 / 2| ≤ K := by
    intro s hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      have := Complex.abs_re_le_norm (s - s₀); simpa [Complex.sub_re] using this
    rw [hKdef]
    calc |s.re - 1 / 2| = |(s.re - s₀.re) + (s₀.re - 1 / 2)| := by ring_nf
      _ ≤ |s.re - s₀.re| + |s₀.re - 1 / 2| := by
          have := norm_add_le (s.re - s₀.re) (s₀.re - 1 / 2)
          simpa [Real.norm_eq_abs] using this
      _ ≤ 1 + |s₀.re - 1 / 2| := by linarith
  have hbound : ∀ᵐ w : ℝ, ∀ s ∈ Metric.ball s₀ (1 : ℝ), ‖F' s w‖ ≤ E * ‖φ w‖ := by
    apply Filter.Eventually.of_forall
    intro w s hs
    have hcw : |s.re - 1 / 2| ≤ K := by
      apply hcbound s
      rwa [Metric.mem_ball, dist_eq_norm] at hs
    have hb := exp_supp_bound φ L hLnonneg hsupp_φ (s.re - 1 / 2) K E hKnonneg hcw hEdef.ge w
    calc ‖F' s w‖ = ‖φ w‖ * Real.exp ((s.re - 1 / 2) * w) := hFnorm s w
      _ ≤ E * ‖φ w‖ := hb
  have hderiv_all : ∀ (w : ℝ) (s : ℂ), HasDerivAt (fun s : ℂ => F s w) (F' s w) s := by
    intro w s
    have h1 : HasDerivAt (fun s : ℂ => (s - 1 / 2) * (w : ℂ)) (w : ℂ) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const (w : ℂ)
    have h3 := (h1.cexp).const_mul ((g w : ℝ) : ℂ)
    rw [hFdef, hF'def]
    exact h3.congr_deriv (by ring)
  have hd : Metric.ball s₀ (1 : ℝ) ∈ nhds s₀ := Metric.ball_mem_nhds s₀ one_pos
  obtain ⟨_, hHasDerivAt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hd hF_meas hF_int hF'_meas hbound hbound_integrable
    (Filter.Eventually.of_forall (fun w s _ => hderiv_all w s))
  have hmw_eq : mellinWindow g = fun n => ∫ w : ℝ, F n w := by
    funext n; unfold mellinWindow; rw [hFdef]
  rw [hmw_eq]
  exact hHasDerivAt.differentiableAt

/-- **Brick A2**: `(mellinWindow g)² · logDeriv Gammaℝ` is differentiable at
every `s` with `Re s > 0` — `Gammaℝ` is analytic and nonvanishing there
(`ArchWeld.differentiableAt_Gammaℝ`, `Complex.Gammaℝ_ne_zero_of_re_pos`), so
`logDeriv Gammaℝ` is too (analyticity of `deriv` via `AnalyticOnNhd.deriv`),
and `mellinWindow g` is entire by Brick A1. -/
theorem mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s => (mellinWindow g s) ^ 2 * logDeriv Complex.Gammaℝ s) s := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiffOn : DifferentiableOn ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    fun z hz => (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ hz).differentiableWithinAt
  have hAnalytic : AnalyticOnNhd ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    hDiffOn.analyticOnNhd hOpen
  have hAnalyticDeriv : AnalyticOnNhd ℂ (deriv Complex.Gammaℝ) {z : ℂ | 0 < z.re} :=
    hAnalytic.deriv
  have hGdiff : DifferentiableAt ℂ Complex.Gammaℝ s :=
    RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ hs
  have hderivGdiff : DifferentiableAt ℂ (deriv Complex.Gammaℝ) s :=
    (hAnalyticDeriv s hs).differentiableAt
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hlogDerivDiff : DifferentiableAt ℂ (logDeriv Complex.Gammaℝ) s :=
    hderivGdiff.div hGdiff hGne
  have hmwDiff : DifferentiableAt ℂ (mellinWindow g) s :=
    mellinWindow_differentiable x hx g hg s
  exact (hmwDiff.pow 2).mul hlogDerivDiff

end RH.FieldWeilLevels.GuinandWeil
end
section
namespace RH.FieldWeilLevels.GuinandWeil
open RH.Thesis
open MeasureTheory Complex Real
open scoped FourierTransform RealInnerProductSpace
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
/-- **W3 stage 3a — the right-line atom.** Vertical Fourier inversion of the window
transform: recovering the dressed window `g(u)·e^{(σ-½)u}` from the vertical integral of
`mellinWindow` against `e^{-iτu}`.  Convention: Mathlib `𝓕 f w = ∫ v, e^{-2πi⟨v,w⟩} f v`,
so `mellinWindow g (σ+iτ) = 𝓕 h (-τ/2π)` with `h w = g(w) e^{(σ-½)w}`, and the change of
variable `ξ = -τ/2π` produces the `1/(2π)` and the `e^{-iτu}` kernel. -/
theorem mellinWindow_inversion (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ u : ℝ) :
    (1 / (2 * Real.pi)) * ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I)
      = (g u : ℂ) * (Real.exp ((σ - 1 / 2) * u) : ℂ) := by
  classical
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (((σ - 1/2 : ℝ) : ℂ) * (w : ℂ)) with hh
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg_cont : Continuous g := hg.smooth.continuous
  -- compact support of g
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    simp only [Function.mem_support] at hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => hw (hg.support w hlt))
  -- the map identity
  have hmap : ∀ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) = 𝓕 h (-τ / (2 * π)) := by
    intro τ
    rw [Real.fourier_eq']
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [show cexp (↑(-2 * π * (-τ / (2 * π) * w)) * I) * (↑(g w) * cexp (↑(σ - 1 / 2) * ↑w))
          = ↑(g w) * (cexp (↑(-2 * π * (-τ / (2 * π) * w)) * I) * cexp (↑(σ - 1 / 2) * ↑w)) from by
        ring]
    rw [← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    field_simp
    ring
  -- h continuous
  have h_cont : Continuous h := by
    rw [hh]
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  -- h compact support
  have h_cs : HasCompactSupport h := by
    rw [hh]
    exact (hgcs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
  -- h integrable
  have h_int : Integrable h := h_cont.integrable_of_hasCompactSupport h_cs
  -- 𝓕 h continuous
  have Fh_cont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h_int
  -- M := mellinWindow along vertical line, continuous
  have M_cont : Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have : (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I))
        = fun τ : ℝ => 𝓕 h (-τ / (2 * π)) := by funext τ; exact hmap τ
    rw [this]
    exact Fh_cont.comp (by fun_prop)
  -- M integrable via decay
  have M_int : Integrable (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
    apply Integrable.mono' (g := fun τ : ℝ => C / (1 + τ^2)) ?_ M_cont.aestronglyMeasurable
      (ae_of_all _ hC)
    have : (fun τ : ℝ => C / (1 + τ^2)) = fun τ : ℝ => C * (1 + τ^2)⁻¹ := by
      funext τ; rw [div_eq_mul_inv]
    rw [this]
    exact integrable_inv_one_add_sq.const_mul C
  -- 𝓕 h integrable via comp with linear map
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have Fh_int : Integrable (𝓕 h) := by
    have key : (𝓕 h) = fun ξ : ℝ => mellinWindow g ((σ : ℂ) + (((-2 * π) * ξ : ℝ) : ℂ) * I) := by
      funext ξ
      rw [hmap ((-2 * π) * ξ)]
      field_simp
    rw [key]
    exact M_int.comp_mul_left'
      (show (-2 * π : ℝ) ≠ 0 from mul_ne_zero (by norm_num) Real.pi_ne_zero)
  -- apply inversion
  have hinv : 𝓕⁻ (𝓕 h) u = h u := h_int.fourierInv_fourier_eq Fh_int h_cont.continuousAt
  -- RHS target equals `h u`
  have hRHS : (g u : ℂ) * (Real.exp ((σ - 1 / 2) * u) : ℂ) = h u := by
    rw [hh]; simp only; rw [Complex.ofReal_exp]; push_cast; ring
  -- pointwise: the `𝓕⁻` integrand at `-τ/(2π)` is exactly the target integrand
  have hGpt : ∀ τ : ℝ,
      Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π))
        = mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
            * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    intro τ
    rw [← hmap τ, smul_eq_mul, mul_comm]
    congr 1
    rw [show (↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I
          = -(τ : ℂ) * (u : ℂ) * Complex.I from by
      rw [show (2 * π * (u * (-τ / (2 * π))) : ℝ) = -(τ * u) from by field_simp]
      push_cast; ring]
  -- `𝓕⁻ (𝓕 h) u` as the vertical integral
  have hFI : 𝓕⁻ (𝓕 h) u
      = ∫ ξ : ℝ, Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ := by
    rw [Real.fourierInv_eq']; simp only [RCLike.inner_apply, conj_trivial]
  -- change of variables `ξ = -τ/(2π)`
  have hcov : (∫ ξ : ℝ, Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ)
      = (2 * π)⁻¹ • ∫ τ : ℝ,
          Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)) := by
    have key := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ => Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ) (-1 / (2 * π))
    have he : (fun x => (fun ξ : ℝ =>
          Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ) ((-1 / (2 * π)) * x))
        = fun τ : ℝ =>
          Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)) := by
      funext τ; simp only; rw [show ((-1 / (2 * π)) * τ : ℝ) = -τ / (2 * π) from by ring]
    rw [he] at key
    have hval : ((-1 / (2 * π))⁻¹) = -(2 * π) := by field_simp
    rw [hval, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at key
    rw [key, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  -- combine into `𝓕⁻ (𝓕 h) u = (2π)⁻¹ • (target integral)`
  have hpt2 : (∫ τ : ℝ,
        Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)))
      = ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    apply MeasureTheory.integral_congr_ae; filter_upwards with τ; exact hGpt τ
  have hmain : 𝓕⁻ (𝓕 h) u = (2 * π)⁻¹ • ∫ τ : ℝ,
      mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    rw [hFI, hcov, hpt2]
  -- final scalar bookkeeping
  rw [hRHS, ← hinv, hmain, Complex.real_smul]
  push_cast
  ring

end RH.FieldWeilLevels.GuinandWeil
end
