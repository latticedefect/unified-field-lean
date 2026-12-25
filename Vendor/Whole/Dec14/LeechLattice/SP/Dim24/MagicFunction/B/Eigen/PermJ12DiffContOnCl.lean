-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/B/Eigen/PermJ12DiffContOnCl.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Eigen.PermJ12Regularity  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.Eigen.PermJ12Regularity`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormDiffContOnCl  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormDiffContOnCl`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneFormFDeriv  -- PORT: was `import SpherePacking.ForMathlib.ScalarOneFormFDeriv`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.PermJ12DiffContOnCl  -- PORT: was `import SpherePacking.Contour.PermJ12DiffContOnCl`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# `DiffContOnCl` for `Ψ₁'` on `wedgeSet`

This file supplies the `DiffContOnCl` hypotheses needed for the contour deformation argument for
`perm_J₁_J₂`. We show that `Ψ₁' r` and the associated one-form `scalarOneForm (Ψ₁' r)` are
`DiffContOnCl` on `wedgeSet`, and we record a symmetry identity for the resulting
`fderivWithin`.

## Main statements
* `diffContOnCl_Ψ₁'_wedgeSet`
* `diffContOnCl_ω_wedgeSet`
* `fderivWithin_ω_wedgeSet_symm`
-/

namespace SpherePacking.Dim24.BFourier
open Filter SpherePacking.ForMathlib _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Topology

noncomputable section

open MagicFunction

section PermJ12

/-- The function `Ψ₁' r` is `DiffContOnCl` on `wedgeSet`. -/
lemma diffContOnCl_Ψ₁'_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    DiffContOnCl ℝ (Ψ₁' r) wedgeSet := by
  have hdiffC : DifferentiableOn ℂ (Ψ₁' r) UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_Ψ₁'_upper (r := r)
  have htend : Tendsto (Ψ₁' r) (𝓝[closure wedgeSet] (1 : ℂ)) (𝓝 0) := by
    simpa using (tendsto_Ψ₁'_one_within_closure_wedgeSet (r := r))
  have hval : (Ψ₁' r) (1 : ℂ) = 0 := by simp [Ψ₁', ψT']
  simpa using (SpherePacking.Contour.diffContOnCl_wedgeSet_of (f := Ψ₁' r) hdiffC htend hval)

/-- The one-form `scalarOneForm (Ψ₁' r)` is `DiffContOnCl` on `wedgeSet`. -/
lemma diffContOnCl_ω_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    DiffContOnCl ℝ (scalarOneForm (Ψ₁' r)) wedgeSet :=
  diffContOnCl_scalarOneForm (s := wedgeSet) (diffContOnCl_Ψ₁'_wedgeSet (r := r))

/-- Symmetry of `fderivWithin` for `scalarOneForm (Ψ₁' r)` on `wedgeSet`. -/
lemma fderivWithin_ω_wedgeSet_symm (r : ℝ) :  -- PORT: dropped `public`
    ∀ x ∈ wedgeSet, ∀ u ∈ tangentConeAt ℝ wedgeSet x, ∀ v ∈ tangentConeAt ℝ wedgeSet x,
      fderivWithin ℝ (scalarOneForm (Ψ₁' r)) wedgeSet x u v =
        fderivWithin ℝ (scalarOneForm (Ψ₁' r)) wedgeSet x v u := by
  simpa using
    (SpherePacking.Contour.fderivWithin_scalarOneForm_wedgeSet_symm_of
      (f := Ψ₁' r) (hdiffC := differentiableOn_Ψ₁'_upper (r := r)))

end PermJ12
end
end SpherePacking.Dim24.BFourier

end SPPort  -- PORT: see the namespace line
