-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/Eigenfunction/PermI12ContourMain.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12ContourAux  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12ContourAux`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.WedgeSetContour  -- PORT: was `import SpherePacking.Contour.MobiusInv.WedgeSetContour`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Contour permutation for `I₁` and `I₂`

We apply the general wedge-domain contour permutation lemma to the integrands defining `I₁` and
`I₂`, reducing the identity to the hypotheses verified in `PermI12ContourAux`.

## Main statements
* `perm_I12_contour`
-/

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open Filter SpherePacking _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

section Integral_Permutations

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open MeasureTheory Set Complex Real _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval

/-- The contour permutation identity underlying the Fourier invariance of the `I₁`/`I₂` part. -/
lemma perm_I12_contour (r : ℝ) :  -- PORT: dropped `public`
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
          scalarOneForm (Φ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
          scalarOneForm (Φ₁_fourier r) z =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (MagicFunction.a.ComplexIntegrands.Φ₃' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (MagicFunction.a.ComplexIntegrands.Φ₃' r) z := by
  simpa using
    (SpherePacking.perm_I12_contour_mobiusInv_wedgeSet
      (Ψ₁_fourier := Φ₁_fourier)
      (Ψ₁' := MagicFunction.a.ComplexIntegrands.Φ₃')
      (Ψ₁_fourier_eq_deriv_mul := Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃')
      (closed_ω_wedgeSet := fun r =>
        ⟨diffContOnCl_ω_wedgeSet (r := r), fderivWithin_ω_wedgeSet_symm (r := r)⟩)
      (r := r))


end Integral_Permutations

end
end MagicFunction.a.Fourier

end SPPort  -- PORT: see the namespace line
