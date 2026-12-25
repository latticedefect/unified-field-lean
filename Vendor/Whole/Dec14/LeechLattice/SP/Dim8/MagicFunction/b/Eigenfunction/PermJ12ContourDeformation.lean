-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/b/Eigenfunction/PermJ12ContourDeformation.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12Defs  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.PermJ12Contour  -- PORT: was `public import SpherePacking.Contour.PermJ12Contour`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneForm  -- PORT: was `public import SpherePacking.ForMathlib.ScalarOneForm`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12DiffContOnCl  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12DiffContOnCl`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.ContourChange  -- PORT: was `import SpherePacking.Contour.MobiusInv.ContourChange`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.LineMap  -- PORT: was `import SpherePacking.Contour.MobiusInv.LineMap`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.Segments  -- PORT: was `import SpherePacking.Contour.MobiusInv.Segments`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.WedgeSet  -- PORT: was `import SpherePacking.Contour.MobiusInv.WedgeSet`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.Segments  -- PORT: was `import SpherePacking.Contour.Segments`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.WedgeSetContour  -- PORT: was `import SpherePacking.Contour.MobiusInv.WedgeSetContour`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Perm J12 Contour Deformation

This file proves results such as `perm_J12_contour_h2`, `perm_J12_contour`.
-/

namespace MagicFunction.b.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology ModularForm MatrixGroups _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open MagicFunction.b.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open SpherePacking

section Integral_Permutations

open scoped Real

open Set Complex Real MeasureTheory MagicFunction.Parametrisations intervalIntegral _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)


section PermJ12

open MeasureTheory Set Complex Real _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open Filter _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval ModularForm _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Sum of the two `Ψ₁_fourier` curve integrals on the left boundary equals minus the corresponding
sum of `Ψ₁'` curve integrals on the right boundary. -/
lemma perm_J12_contour (r : ℝ) :  -- PORT: dropped `public`
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
          scalarOneForm (Ψ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
          scalarOneForm (Ψ₁_fourier r) z =
      -((∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (Ψ₁' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Ψ₁' r) z) := by
  simpa using
    (SpherePacking.perm_J12_contour_mobiusInv_wedgeSet
      (Ψ₁_fourier := Ψ₁_fourier)
      (Ψ₁' := Ψ₁')
      (Ψ₁_fourier_eq_neg_deriv_mul := Ψ₁_fourier_eq_neg_deriv_mul)
      (closed_ω_wedgeSet := fun r =>
        ⟨diffContOnCl_ω_wedgeSet (r := r), fderivWithin_ω_wedgeSet_symm (r := r)⟩)
      (r := r))

end Integral_Permutations.PermJ12
end

end MagicFunction.b.Fourier

end SPPort  -- PORT: see the namespace line
