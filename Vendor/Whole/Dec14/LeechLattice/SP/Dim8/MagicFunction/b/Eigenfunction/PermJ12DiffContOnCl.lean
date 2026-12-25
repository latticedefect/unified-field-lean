-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/b/Eigenfunction/PermJ12DiffContOnCl.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12Regularity  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12Regularity`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormDiffContOnCl  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormDiffContOnCl`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormFDeriv  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormFDeriv`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.PermJ12DiffContOnCl  -- PORT: was `import SpherePacking.Contour.PermJ12DiffContOnCl`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Perm J12 Diff Cont On Cl (Dim 8)

This file proves `DiffContOnCl` for `Ψ₁'` and `scalarOneForm (Ψ₁' _)` on `wedgeSet`, together with
the `dω = 0` symmetry predicate needed for the Poincaré-lemma based contour deformation.
-/

namespace MagicFunction.b.Fourier

noncomputable section

open scoped Interval Topology RealInnerProductSpace UpperHalfPlane Manifold _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open MeasureTheory Set Complex Real Filter SpherePacking.ForMathlib _root_.Set _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SpherePacking

section Integral_Permutations

section PermJ12

/-- `Ψ₁' r` is `DiffContOnCl` on `wedgeSet`. -/
lemma diffContOnCl_Ψ₁'_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    DiffContOnCl ℝ (Ψ₁' r) wedgeSet := by
  refine SpherePacking.Contour.diffContOnCl_wedgeSet_of (f := Ψ₁' r)
    (differentiableOn_Ψ₁'_upper (r := r)) ?_ ?_
  · simpa using (tendsto_Ψ₁'_one_within_closure_wedgeSet (r := r))
  · simp [Ψ₁', ψT']

/-- The scalar one-form `scalarOneForm (Ψ₁' r)` is `DiffContOnCl` on `wedgeSet`. -/
lemma diffContOnCl_ω_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    DiffContOnCl ℝ (scalarOneForm (Ψ₁' r)) wedgeSet :=
  diffContOnCl_scalarOneForm (s := wedgeSet) (diffContOnCl_Ψ₁'_wedgeSet (r := r))

/-- Symmetry of the within-derivative of the scalar one-form on `wedgeSet`, i.e. `dω = 0`. -/
lemma fderivWithin_ω_wedgeSet_symm (r : ℝ) :  -- PORT: dropped `public`
    ∀ x ∈ wedgeSet, ∀ u ∈ tangentConeAt ℝ wedgeSet x, ∀ v ∈ tangentConeAt ℝ wedgeSet x,
      fderivWithin ℝ (scalarOneForm (Ψ₁' r)) wedgeSet x u v =
        fderivWithin ℝ (scalarOneForm (Ψ₁' r)) wedgeSet x v u := by
  simpa using (SpherePacking.Contour.fderivWithin_scalarOneForm_wedgeSet_symm_of (f := Ψ₁' r)
    (hdiffC := differentiableOn_Ψ₁'_upper (r := r)))

end PermJ12
end Integral_Permutations

end

end MagicFunction.b.Fourier

end SPPort  -- PORT: see the namespace line
