-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/Eigenfunction/PermI12ContourAux.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12WedgeDomain  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12WedgeDomain`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.WedgeSet  -- PORT: was `public import SpherePacking.Contour.MobiusInv.WedgeSet`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Integrability.ComplexIntegrands  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Integrability.ComplexIntegrands`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.LineMap  -- PORT: was `public import SpherePacking.Contour.MobiusInv.LineMap`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormDiffContOnCl  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormDiffContOnCl`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormFDeriv  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormFDeriv`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Auxiliary lemmas for `perm_I12_contour`

We verify regularity and symmetry conditions needed to apply the Poincare lemma for curve
integrals of closed `1`-forms on the wedge domain `wedgeSet`.

## Main statements
* `diffContOnCl_ω_wedgeSet`
* `fderivWithin_ω_wedgeSet_symm`
-/

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open Filter SpherePacking _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

section Integral_Permutations

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

private lemma diffContOnCl_Φ₃'_wedgeSet (r : ℝ) :
    DiffContOnCl ℝ (MagicFunction.a.ComplexIntegrands.Φ₃' r) wedgeSet := by
  refine ⟨?_, ?_⟩
  · have h :=
      (MagicFunction.a.ComplexIntegrands.Φ₃'_contDiffOn (r := r)).differentiableOn (by simp)
    exact h.mono wedgeSet_subset_upperHalfPlaneSet
  · intro z hz
    by_cases h1 : z = (1 : ℂ)
    · subst h1
      have hval : MagicFunction.a.ComplexIntegrands.Φ₃' r (1 : ℂ) = 0 := by
        simp [MagicFunction.a.ComplexIntegrands.Φ₃']
      have htend := tendsto_Φ₃'_one_within_closure_wedgeSet (r := r)
      -- `ContinuousWithinAt` is `Tendsto` to the value at the point.
      simpa [ContinuousWithinAt, hval] using htend
    · have hzU : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
        mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one hz h1
      have hcontU :
          ContinuousAt (MagicFunction.a.ComplexIntegrands.Φ₃' r) z :=
        (MagicFunction.a.ComplexIntegrands.Φ₃'_contDiffOn (r := r)).continuousOn.continuousAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzU)
      exact hcontU.continuousWithinAt

/-- The `1`-form built from `Φ₃'` is differentiable on `wedgeSet` with continuous extension. -/
lemma diffContOnCl_ω_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    DiffContOnCl ℝ (scalarOneForm (MagicFunction.a.ComplexIntegrands.Φ₃' r)) wedgeSet :=
  ForMathlib.diffContOnCl_scalarOneForm (s := wedgeSet) (diffContOnCl_Φ₃'_wedgeSet (r := r))

/-- Symmetry of the derivative of `scalarOneForm (Φ₃' r)` on `wedgeSet`.

This is the key hypothesis needed to apply the Poincare lemma. -/
lemma fderivWithin_ω_wedgeSet_symm (r : ℝ) :  -- PORT: dropped `public`
    ∀ x ∈ wedgeSet, ∀ u ∈ tangentConeAt ℝ wedgeSet x, ∀ v ∈ tangentConeAt ℝ wedgeSet x,
      fderivWithin ℝ (scalarOneForm (MagicFunction.a.ComplexIntegrands.Φ₃' r)) wedgeSet x u v =
        fderivWithin ℝ (scalarOneForm (MagicFunction.a.ComplexIntegrands.Φ₃' r))
          wedgeSet x v u := by
  intro x hx u _ v _
  let f : ℂ → ℂ := MagicFunction.a.ComplexIntegrands.Φ₃' r
  have hxU : x ∈ UpperHalfPlane.upperHalfPlaneSet := wedgeSet_subset_upperHalfPlaneSet hx
  have hfdiff :
      DifferentiableAt ℂ f x :=
    (MagicFunction.a.ComplexIntegrands.Φ₃'_holo (r := r)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hxU)
  simpa [f] using
    (SpherePacking.ForMathlib.fderivWithin_scalarOneForm_symm_of_isOpen
      (f := f) (s := wedgeSet) isOpen_wedgeSet hx (hfdiff := hfdiff))


end Integral_Permutations

end
end MagicFunction.a.Fourier

end SPPort  -- PORT: see the namespace line
