/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# PORT: from Mathlib `MeasureTheory/Measure/LevyConvergence.lean` at d13f23b723b8a846827a245b89c10fc7d3f11612 (project-05's
pin), the declarations our pin 0df444a lacks: Lévy's theorem for convergence in distribution of random variables
(`TendstoInDistribution.of_tendsto_charFun`, `TendstoInDistribution.tendsto_charFun`,
`tendstoInDistribution_iff_tendsto_charFun`), on our pin's `ProbabilityMeasure.tendsto_of_tendsto_charFun` and
`ProbabilityMeasure.tendsto_iff_tendsto_charFun`. The block (their lines 224–261) is verbatim, with the file's `variable`
lines for `E` (their line 41).
-/

public section

open Filter BoundedContinuousFunction Real RCLike
open scoped Topology RealInnerProductSpace ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {Ω' : Type*} {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : (n : ℕ) → Ω n → E} {X' : Ω' → E}

/-- If the characteristic functions of a sequence of pushforward measures converge pointwise to the
characteristic function of a pushforward measure, then the random variables converge in
distribution. -/
lemma TendstoInDistribution.of_tendsto_charFun
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hX' : AEMeasurable X' P')
    (h : ∀ t : E, Tendsto (fun n ↦ charFun ((P n).map (X n)) t) atTop (𝓝 (charFun (P'.map X') t))) :
    TendstoInDistribution X atTop X' P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := hX'
  tendsto := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    simpa

/-- If a sequence of random variables converges in distribution to a random variable, then the
characteristic functions of the sequence of pushforward measures under the sequence of random
variables converge pointwise to the characteristic function of the pushforward measure under the
random variable. -/
lemma TendstoInDistribution.tendsto_charFun (h : TendstoInDistribution X atTop X' P P') (t : E) :
    Tendsto (fun n ↦ charFun ((P n).map (X n)) t) atTop (𝓝 (charFun (P'.map X') t)) := by
  simpa only [ProbabilityMeasure.coe_mk] using
      ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto t

/-- The convergence in distribution of random variables is equivalent to the pointwise convergence
of the characteristic functions of their pushforwards. -/
lemma tendstoInDistribution_iff_tendsto_charFun
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hX' : AEMeasurable X' P') :
    TendstoInDistribution X atTop X' P P' ↔
    (∀ t : E, Tendsto (fun n ↦ charFun ((P n).map (X n)) t) atTop (𝓝 (charFun (P'.map X') t))) where
  mp := TendstoInDistribution.tendsto_charFun
  mpr := TendstoInDistribution.of_tendsto_charFun hX hX'

end MeasureTheory
