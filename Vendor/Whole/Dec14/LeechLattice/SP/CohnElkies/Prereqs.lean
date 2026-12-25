-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/CohnElkies/Prereqs.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Algebra.Module.ZLattice.Covolume  -- PORT: was `public import Mathlib.Algebra.Module.ZLattice.Covolume`
import Mathlib.Analysis.CStarAlgebra.Classes  -- PORT: was `public import Mathlib.Analysis.CStarAlgebra.Classes`
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
import Mathlib.Analysis.RCLike.Inner  -- PORT: was `public import Mathlib.Analysis.RCLike.Inner`
import Mathlib.LinearAlgebra.BilinearForm.DualLattice  -- PORT: was `public import Mathlib.LinearAlgebra.BilinearForm.DualLattice`
import Mathlib.Order.CompletePartialOrder  -- PORT: was `public import Mathlib.Order.CompletePartialOrder`
import Mathlib.Topology.Metrizable.Basic  -- PORT: was `public import Mathlib.Topology.Metrizable.Basic`
import Mathlib.Topology.Compactness.Lindelof  -- PORT: was `public import Mathlib.Topology.Compactness.Lindelof`
import Mathlib.Topology.EMetricSpace.Paracompact  -- PORT: was `public import Mathlib.Topology.EMetricSpace.Paracompact`
import Mathlib.Topology.Separation.CompletelyRegular  -- PORT: was `public import Mathlib.Topology.Separation.CompletelyRegular`

import Vendor.Whole.Dec14.LeechLattice.SP.Basic.SpherePacking  -- PORT: was `public import SpherePacking.Basic.SpherePacking`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.Auxiliary  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.AuxLemmas`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.Theorem22  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.Theorem22`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.DensityFormula  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.DensityFormula`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.PeriodicConstant  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.PeriodicConstant`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.BoundaryControl  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.BoundaryControl`
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.PoissonSummationGeneral  -- PORT: was `public import SpherePacking.CohnElkies.PoissonSummationGeneral`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Cohn-Elkies prerequisites

This file collects auxiliary imports, instances, and small lemmas used across the Cohn-Elkies
development (in particular `SpherePacking.CohnElkies.LPBound`).

Many statements here are general-purpose, but keeping them together provides a stable import
boundary for the analytic part of the argument (Poisson summation, Fourier inversion, and
integration/positivity lemmas).
-/

variable {d : ℕ} [Fact (0 < d)]
variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Convenience: `Fin d` is nonempty when `0 < d`. -/
instance instNonemptyFin : Nonempty (Fin d) := ⟨0, Fact.out⟩  -- PORT: dropped `public`

noncomputable section

open scoped BigOperators FourierTransform

namespace SchwartzMap
open _root_.SchwartzMap  -- PORT: inside `SPPort.<name>` the root namespace's names and notation are not in scope; open them

omit [Fact (0 < d)] in
/--
Poisson summation for a Schwartz function over a full-rank `ℤ`-lattice `Λ ⊆ ℝ^d`.

This is a wrapper around `SchwartzMap.poissonSummation_lattice`.
-/
theorem PoissonSummation_Lattices (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)  -- PORT: dropped `public`
  (v : EuclideanSpace ℝ (Fin d)) : ∑' ℓ : Λ, f (v + ℓ) = (1 / ZLattice.covolume Λ) *
  ∑' m : dualLattice (d := d) Λ, (𝓕 ⇑f m) *
    Complex.exp (2 * Real.pi * Complex.I * ⟪v, m⟫_[ℝ]) := by
  simpa using (SchwartzMap.poissonSummation_lattice (d := d) (L := Λ) f v)

section FourierSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
  (f : 𝓢(V, E))

/-- Fourier inversion for Schwartz functions. -/
@[simp]
theorem fourierInversion : 𝓕⁻ (𝓕 ⇑f) = f := by  -- PORT: dropped `public`
  rw [← fourier_coe, ← fourierInv_coe]
  simp

end FourierSchwartz

end SchwartzMap
section Positivity_on_Nhd

variable {E : Type*} [TopologicalSpace E]

open _root_.Continuous in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
theorem Continuous.pos_iff_exists_nhd_pos {f : E → ℝ} (hf₁ : Continuous f) (x : E) :
  0 < f x ↔ ∃ U ∈ (nhds x), ∀ y ∈ U, 0 < f y := by
  refine ⟨?_, fun ⟨U, hU, hUpos⟩ => hUpos x (mem_of_mem_nhds hU)⟩
  intro hx
  refine ⟨{y : E | 0 < f y}, (isOpen_lt continuous_const hf₁).mem_nhds hx, ?_⟩
  exact fun _ hy => hy

open MeasureTheory

variable [MeasureSpace E] [BorelSpace E]

end Positivity_on_Nhd

section Integration

open MeasureTheory Filter _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

variable {E : Type*} [NormedAddCommGroup E]
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [MeasureSpace E] [BorelSpace E]
variable [(volume : Measure E).IsAddLeftInvariant] [(volume : Measure E).Regular]
  [NeZero (volume : Measure E)]

instance : (volume : Measure E).IsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_regular

open _root_.Continuous in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/--
If `f` is continuous, integrable, and pointwise nonnegative, then `∫ f = 0` iff `f = 0`.

This uses that an additive-invariant regular measure is positive on nonempty open sets.
-/
theorem Continuous.integral_zero_iff_zero_of_nonneg {f : E → ℝ} (hf₁ : Continuous f)  -- PORT: dropped `public`
  (hf₂ : Integrable f) (hnn : ∀ x, 0 ≤ f x) : ∫ (v : E), f v = 0 ↔ f = 0 := by
  constructor
  · intro hintf
    have hzero_ae : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hnn hf₂).1 hintf
    have hne_zero : (volume : Measure E) {y | f y ≠ 0} = 0 := by
      assumption
    funext x
    by_contra hx
    have hposatx : 0 < f x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
    obtain ⟨U, hU₁, hU₃⟩ := (Continuous.pos_iff_exists_nhd_pos hf₁ x).1 hposatx  -- PORT: was `(hf₁.pos_iff_exists_nhd_pos x)` (dot notation on a lemma of this file)
    have hUpos : 0 < (volume : Measure E) U :=
      MeasureTheory.Measure.measure_pos_of_mem_nhds volume hU₁
    have hUsub : U ⊆ {y | f y ≠ 0} := by
      intro y hy
      specialize hU₃ y hy
      exact ne_of_gt hU₃
    have : (volume : Measure E) U = 0 := measure_mono_null hUsub hne_zero
    exact hUpos.ne' this
  · intro hf
    simp [hf]

end Integration

section Misc

/-- Decidable equality for Euclidean space in finite dimension. -/
instance : DecidableEq (EuclideanSpace ℝ (Fin d)) := inferInstance  -- PORT: dropped `public`

/-- A point in Euclidean space is decidably equal to `0`. -/
instance (v : EuclideanSpace ℝ (Fin d)) : Decidable (v = 0) := inferInstance  -- PORT: dropped `public`

omit [Fact (0 < d)]
-- Now a small theorem from Complex analysis:
local notation "conj" => starRingEnd ℂ
open _root_.Complex in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/--
Complex exponential conjugation identity for real inner products.

This is used to relate `cexp (2 * pi * I * <x,m>)` and its conjugate.
-/
theorem Complex.exp_neg_real_I_eq_conj (x m : EuclideanSpace ℝ (Fin d)) :  -- PORT: dropped `public`
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ))) =
    conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ))) :=
  calc
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ)))
        = Circle.exp (-2 * Real.pi * ⟪x, m⟫_[ℝ])
      := by
          rw [Circle.coe_exp]
          push_cast
          ring_nf
    _ = conj (Circle.exp (2 * Real.pi * ⟪x, m⟫_[ℝ]))
      := by rw [mul_assoc, neg_mul, ← mul_assoc, ← Circle.coe_inv_eq_conj, Circle.exp_neg]
    _ = conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ)))
      := by
          rw [Circle.coe_exp]
          apply congrArg conj
          push_cast
          ring_nf

end Misc

end

end SPPort  -- PORT: see the namespace line

namespace SchwartzMap  -- PORT: aliases for dot notation on the port's extensions of `SchwartzMap`
export SPPort.SchwartzMap (PoissonSummation_Lattices fourierInversion)
end SchwartzMap

namespace Continuous  -- PORT: aliases for dot notation on the port's extensions of `Continuous`
export SPPort.Continuous (pos_iff_exists_nhd_pos integral_zero_iff_zero_of_nonneg)
end Continuous

namespace Complex  -- PORT: aliases for dot notation on the port's extensions of `Complex`
export SPPort.Complex (exp_neg_real_I_eq_conj)
end Complex
