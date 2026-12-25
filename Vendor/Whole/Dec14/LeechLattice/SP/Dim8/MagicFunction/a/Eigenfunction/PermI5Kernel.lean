-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/Eigenfunction/PermI5Kernel.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Schwartz.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Schwartz.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.IntegralEstimates.I5  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I5`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.IntegralEstimates.I1  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I1`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.IntegralEstimates.I3  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I3`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Integrability.ComplexIntegrands  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Integrability.ComplexIntegrands`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Schwartz.DecayI1  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Schwartz.DecayI1`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.PhiTransform  -- PORT: was `public import SpherePacking.ModularForms.PhiTransform`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ExpNormSqDiv  -- PORT: was `import SpherePacking.ForMathlib.ExpNormSqDiv`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.GaussianFourierCommon  -- PORT: was `import SpherePacking.ForMathlib.GaussianFourierCommon`

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Kernels for `perm_I₅`

We define the phase factor `permI5Phase` and the product kernel `permI5Kernel` used to rewrite
the Fourier transform of `I₅` as an iterated integral. We also record measurability and basic
unfolding lemmas for the functions `I₁`, ..., `I₆`.

## Main definitions
* `permI5Phase`
* `permI5Kernel`

## Main statements
* `aestronglyMeasurable_perm_I₅_kernel`
-/


namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter _root_.SchwartzMap _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

section Integral_Permutations

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

section PermI5

open MeasureTheory Set Complex Real _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Continuity of the integrand `I₅.g` on the domain `univ ×ˢ Ici 1`. -/
lemma continuousOn_I₅_g :  -- PORT: dropped `public`
    ContinuousOn
      (fun p : ℝ⁸ × ℝ ↦ MagicFunction.a.IntegralEstimates.I₅.g (‖p.1‖ ^ 2) p.2)
      (univ ×ˢ Ici (1 : ℝ)) := by
  have hφ :
      ContinuousOn (fun s : ℝ ↦ φ₀'' (I * (s : ℂ))) (Ici (1 : ℝ)) :=
    MagicFunction.a.Schwartz.I1Decay.φ₀''_I_mul_continuousOn
  have hzpow :
      ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ (-4 : ℤ)) (Ici (1 : ℝ)) :=
    MagicFunction.a.Schwartz.I1Decay.zpow_neg_four_continuousOn
  have hφ' :
      ContinuousOn (fun p : ℝ⁸ × ℝ ↦ φ₀'' (I * (p.2 : ℂ))) (univ ×ˢ Ici (1 : ℝ)) := by
    refine hφ.comp continuousOn_snd ?_
    intro _ hp
    exact (Set.mem_prod.mp hp).2
  have hzpow' :
      ContinuousOn (fun p : ℝ⁸ × ℝ ↦ (p.2 : ℂ) ^ (-4 : ℤ)) (univ ×ˢ Ici (1 : ℝ)) := by
    refine hzpow.comp continuousOn_snd ?_
    intro _ hp
    exact (Set.mem_prod.mp hp).2
  have hconst : ContinuousOn (fun _ : ℝ⁸ × ℝ ↦ (-I : ℂ)) (univ ×ˢ Ici (1 : ℝ)) :=
    continuousOn_const
  refine
      (((hconst.mul hφ').mul hzpow').mul
            (SpherePacking.ForMathlib.continuousOn_exp_norm_sq_div (E := ℝ⁸))).congr ?_
  intro p hp
  simp [MagicFunction.a.IntegralEstimates.I₅.g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The phase factor `v ↦ exp(-2π i ⟪v, w⟫)` used in the kernel for `perm_I₅`. -/
def permI5Phase (w : ℝ⁸) : ℝ⁸ → ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  fun v ↦ cexp ((↑(-2 * (π * ⟪v, w⟫)) : ℂ) * I)

/-- The product kernel used to rewrite the Fourier transform of `I₅` as an iterated integral. -/
def permI5Kernel (w : ℝ⁸) : ℝ⁸ × ℝ → ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  fun p =>
    permI5Phase w p.1 * MagicFunction.a.IntegralEstimates.I₅.g (‖p.1‖ ^ 2) p.2

/-- Measurability of `permI5Kernel` with respect to the product measure
`volume × (volume.restrict (Ici 1))`. -/
lemma aestronglyMeasurable_perm_I₅_kernel (w : ℝ⁸) :  -- PORT: dropped `public`
    AEStronglyMeasurable
      (permI5Kernel w)
      ((volume : Measure ℝ⁸).prod ((volume : Measure ℝ).restrict (Ici (1 : ℝ)))) := by
  have hphase :
      ContinuousOn (fun p : ℝ⁸ × ℝ ↦ permI5Phase w p.1) (univ ×ˢ Ici (1 : ℝ)) := by
    have hinner : Continuous fun p : ℝ⁸ × ℝ => (⟪p.1, w⟫ : ℝ) := by
      simpa using (continuous_fst.inner continuous_const)
    have harg :
        Continuous fun p : ℝ⁸ × ℝ =>
            (↑(((-2 : ℝ) * ((π : ℝ) * (⟪p.1, w⟫ : ℝ)))) : ℂ) * I :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul hinner))).mul
        continuous_const
    refine (harg.cexp.continuousOn).congr ?_
    intro p hp
    simp [permI5Phase]
  have hkernel : ContinuousOn (permI5Kernel w) (univ ×ˢ Ici (1 : ℝ)) := by
    simpa [permI5Kernel] using! (hphase.mul continuousOn_I₅_g)
  have hmeas :
      AEStronglyMeasurable
        (permI5Kernel w)
        (((volume : Measure ℝ⁸).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ici (1 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable hkernel (MeasurableSet.univ.prod measurableSet_Ici)
  have hμ :
      (volume : Measure ℝ⁸).prod ((volume : Measure ℝ).restrict (Ici (1 : ℝ))) =
        (((volume : Measure ℝ⁸).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ici (1 : ℝ))) := by
    simpa [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ⁸)) (ν := (volume : Measure ℝ))
          (s := (univ : Set ℝ⁸)) (t := Ici (1 : ℝ)))
  simpa [hμ] using hmeas

/-- Unfolding lemma for `I₅` as a radial function in terms of `I₅'`. -/
lemma I₅_apply (x : ℝ⁸) :  -- PORT: dropped `public`
    (I₅ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₅' (‖x‖ ^ 2) := by
  simp [I₅]

/-- Unfolding lemma for `I₆` as a radial function in terms of `I₆'`. -/
lemma I₆_apply (x : ℝ⁸) :  -- PORT: dropped `public`
    (I₆ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₆' (‖x‖ ^ 2) := by
  simp [I₆]

/-- Unfolding lemma for `I₁` as a radial function in terms of `I₁'`. -/
lemma I₁_apply (x : ℝ⁸) :  -- PORT: dropped `public`
    (I₁ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₁' (‖x‖ ^ 2) := by
  simp [I₁]

/-- Unfolding lemma for `I₂` as a radial function in terms of `I₂'`. -/
lemma I₂_apply (x : ℝ⁸) :  -- PORT: dropped `public`
    (I₂ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₂' (‖x‖ ^ 2) := by
  simp [I₂]

/-- Unfolding lemma for `I₃` as a radial function in terms of `I₃'`. -/
lemma I₃_apply (x : ℝ⁸) :  -- PORT: dropped `public`
    (I₃ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₃' (‖x‖ ^ 2) := by
  simp [I₃]

/-- Unfolding lemma for `I₄` as a radial function in terms of `I₄'`. -/
lemma I₄_apply (x : ℝ⁸) :  -- PORT: dropped `public`
    (I₄ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₄' (‖x‖ ^ 2) := by
  simp [I₄]

end Integral_Permutations.PermI5
end
end MagicFunction.a.Fourier

end SPPort  -- PORT: see the namespace line
