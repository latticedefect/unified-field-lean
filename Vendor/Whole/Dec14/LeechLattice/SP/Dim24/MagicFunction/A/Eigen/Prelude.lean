-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Eigen/Prelude.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.MkRadial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.MkRadial`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.Radial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.Radial`
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SlashActionAuxil  -- PORT: was `public import SpherePacking.ModularForms.SlashActionAuxil`
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction`
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold`
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner  -- PORT: was `public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner`
import Mathlib.MeasureTheory.Function.JacobianOneDim  -- PORT: was `public import Mathlib.MeasureTheory.Function.JacobianOneDim`
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare  -- PORT: was `public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare`
import Mathlib.MeasureTheory.Integral.ExpDecay  -- PORT: was `public import Mathlib.MeasureTheory.Integral.ExpDecay`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Radial pieces `I₁` through `I₆`

This file packages the six radial Schwartz functions `I₁`, ..., `I₆` built from the
one-dimensional integrals `RealIntegrals.I₁'`, ..., `RealIntegrals.I₆'`.
It also records the decomposition of the magic function `a` as their sum.

## Main definitions
* `I₁`, `I₂`, `I₃`, `I₄`, `I₅`, `I₆`

## Main statement
* `a_eq_sum_integrals`
-/

section

open scoped SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24.AFourier
open MeasureTheory Set Complex Real Filter _root_.Set _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval Topology RealInnerProductSpace UpperHalfPlane Manifold _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section


/-- The radial Schwartz function `I₁` obtained from `RealIntegrals.I₁'`. -/
def I₁ : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  mkRadial RealIntegrals.I₁'
    (by
      simpa using RadialSchwartz.cutoffC_contDiff.mul Schwartz.I1Smooth.contDiff_I₁')
    Schwartz.I1Smooth.decay_I₁'

/-- The radial Schwartz function `I₂` obtained from `RealIntegrals.I₂'`. -/
def I₂ : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  mkRadial RealIntegrals.I₂'
    (by
      simpa using RadialSchwartz.cutoffC_contDiff.mul Schwartz.I2Smooth.contDiff_I₂')
    Schwartz.I2Smooth.decay_I₂'

/-- The radial Schwartz function `I₃` obtained from `RealIntegrals.I₃'`. -/
def I₃ : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  mkRadial RealIntegrals.I₃'
    (by
      simpa using RadialSchwartz.cutoffC_contDiff.mul Schwartz.I3Smooth.contDiff_I₃')
    Schwartz.I3Smooth.decay_I₃'

/-- The radial Schwartz function `I₄` obtained from `RealIntegrals.I₄'`. -/
def I₄ : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  mkRadial RealIntegrals.I₄'
    (by
      simpa using RadialSchwartz.cutoffC_contDiff.mul Schwartz.I4Smooth.contDiff_I₄')
    Schwartz.I4Smooth.decay_I₄'

/-- The radial Schwartz function `I₅` obtained from `RealIntegrals.I₅'`. -/
def I₅ : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  mkRadial RealIntegrals.I₅'
    (by
      simpa using RadialSchwartz.cutoffC_contDiff.mul Schwartz.I5Smooth.contDiff_I₅')
    Schwartz.I5Smooth.decay_I₅'

/-- The radial Schwartz function `I₆` obtained from `RealIntegrals.I₆'`. -/
def I₆ : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  mkRadial RealIntegrals.I₆'
    (by
      simpa using
        (RadialSchwartz.contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1
          (f := RealIntegrals.I₆') Schwartz.I6Smooth.contDiffOn_I₆'_Ioi_neg1))
    Schwartz.I6Smooth.decay_I₆'

/-! ## Simp lemmas -/

/-- Evaluate `I₁` as a radial profile. -/
@[simp] lemma I₁_apply (x : ℝ²⁴) : (I₁ x) = RealIntegrals.I₁' (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [I₁, mkRadial]

/-- Evaluate `I₂` as a radial profile. -/
@[simp] lemma I₂_apply (x : ℝ²⁴) : (I₂ x) = RealIntegrals.I₂' (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [I₂, mkRadial]

/-- Evaluate `I₃` as a radial profile. -/
@[simp] lemma I₃_apply (x : ℝ²⁴) : (I₃ x) = RealIntegrals.I₃' (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [I₃, mkRadial]

/-- Evaluate `I₄` as a radial profile. -/
@[simp] lemma I₄_apply (x : ℝ²⁴) : (I₄ x) = RealIntegrals.I₄' (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [I₄, mkRadial]

/-- Evaluate `I₅` as a radial profile. -/
@[simp] lemma I₅_apply (x : ℝ²⁴) : (I₅ x) = RealIntegrals.I₅' (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [I₅, mkRadial]

/-- Evaluate `I₆` as a radial profile. -/
@[simp] lemma I₆_apply (x : ℝ²⁴) : (I₆ x) = RealIntegrals.I₆' (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [I₆, mkRadial]

/-- Decompose the magic function `a` as the sum of the radial pieces `I₁` through `I₆`. -/
lemma a_eq_sum_integrals : a = I₁ + I₂ + I₃ + I₄ + I₅ + I₆ := by  -- PORT: dropped `public`
  ext x
  simp [Dim24.a, Dim24.aAux, aProfile, RealIntegrals.a', add_assoc, add_left_comm, add_comm]


end

end SpherePacking.Dim24.AFourier

end

end SPPort  -- PORT: see the namespace line
