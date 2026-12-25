-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/PermJ12DiffContOnCl.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Order.Filter.Basic

import Mathlib.Analysis.Calculus.FDeriv.Defs  -- PORT: was `public import Mathlib.Analysis.Calculus.FDeriv.Defs`
import Mathlib.Analysis.Calculus.TangentCone.Defs  -- PORT: was `public import Mathlib.Analysis.Calculus.TangentCone.Defs`
import Mathlib.Analysis.Calculus.DiffContOnCl  -- PORT: was `public import Mathlib.Analysis.Calculus.DiffContOnCl`

import Vendor.Whole.Dec14.LeechLattice.SP.Basic.Domains.WedgeSet  -- PORT: was `public import SpherePacking.Basic.Domains.WedgeSet`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneForm  -- PORT: was `public import SpherePacking.ForMathlib.ScalarOneForm`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormDiffContOnCl  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormDiffContOnCl`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormFDeriv  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormFDeriv`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Regularity lemmas on `wedgeSet` for contour arguments

The contour deformation step in the `perm_J12` development uses the Poincare lemma for curve
integrals on `wedgeSet`. For a scalar 1-form `scalarOneForm f`, the Poincare lemma requires:
- `DiffContOnCl` regularity on `wedgeSet`; and
- symmetry of `fderivWithin` on tangent directions (i.e. the form is closed).

This file provides small wrappers establishing these hypotheses from complex differentiability of
`f` on the upper half-plane.
-/

namespace SpherePacking.Contour

noncomputable section

/--
Upgrade complex differentiability on the upper half-plane to `DiffContOnCl` on `wedgeSet`.

The only boundary point that needs extra care is `z = 1`; we use the supplied `Tendsto` and value
assumptions there.
-/
lemma diffContOnCl_wedgeSet_of  -- PORT: dropped `public`
    {f : ℂ → ℂ}
    (hdiffC : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (htend : Filter.Tendsto f (nhdsWithin (1 : ℂ) (closure wedgeSet)) (nhds 0))
    (hval : f (1 : ℂ) = 0) :
    DiffContOnCl ℝ f wedgeSet := by
  refine ⟨(hdiffC.restrictScalars ℝ).mono wedgeSet_subset_upperHalfPlaneSet, ?_⟩
  · intro z hzcl
    by_cases h1 : z = (1 : ℂ)
    · subst h1
      simpa [ContinuousWithinAt, hval] using htend
    · have hzU : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
        mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one hzcl h1
      exact
        (hdiffC.continuousOn.continuousAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzU)).continuousWithinAt

/--
On `wedgeSet`, the `fderivWithin` of `scalarOneForm f` is symmetric when `f` is complex
differentiable on the upper half-plane.

This supplies the "closedness" hypothesis used by the Poincare lemma.
-/
lemma fderivWithin_scalarOneForm_wedgeSet_symm_of  -- PORT: dropped `public`
    {f : ℂ → ℂ}
    (hdiffC : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    ∀ x ∈ wedgeSet, ∀ u ∈ tangentConeAt ℝ wedgeSet x, ∀ v ∈ tangentConeAt ℝ wedgeSet x,
      fderivWithin ℝ (MagicFunction.scalarOneForm f) wedgeSet x u v =
        fderivWithin ℝ (MagicFunction.scalarOneForm f) wedgeSet x v u := by
  intro x hx u _ v _
  simpa using
    (SpherePacking.ForMathlib.fderivWithin_scalarOneForm_symm_of_isOpen (f := f) (s := wedgeSet)
      isOpen_wedgeSet hx (u := u) (v := v)
      (hdiffC.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (wedgeSet_subset_upperHalfPlaneSet hx))))

end

end SpherePacking.Contour

end SPPort  -- PORT: see the namespace line
