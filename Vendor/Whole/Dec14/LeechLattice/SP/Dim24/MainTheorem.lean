-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MainTheorem.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Packing  -- PORT: was `public import SpherePacking.Dim24.Packing`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.SpherePacking  -- PORT: was `public import SpherePacking.Basic.SpherePacking`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.UpperBound  -- PORT: was `import SpherePacking.Dim24.MagicFunction.F.UpperBound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.CE.Rigidity  -- PORT: was `import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.Rigidity`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
Main theorem in dimension 24.

We prove that the optimal sphere packing density in `R^24` is achieved by the Leech lattice packing:
`SpherePackingConstant 24 = LeechPacking.density`.

Moreover, any periodic sphere packing of the same density is isometric to a scaled copy of the Leech
packing.

Paper reference: `dim_24.tex`, Theorem 1.1 and Section 4.
-/

namespace SpherePacking.Dim24

open scoped ENNReal _root_.ENNReal  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The optimal packing density in dimension 24 equals the density of the Leech lattice packing. -/
theorem SpherePackingConstant_eq_leech_density :  -- PORT: dropped `public`
    SpherePackingConstant 24 = LeechPacking.density := by
  refine le_antisymm ?_ LeechPacking_density_le_SpherePackingConstant
  rw [LeechPacking_density]
  exact SpherePackingConstant_le_leech_density

/--
Main theorem (dimension 24): optimality of the Leech packing,
with uniqueness among periodic packings.
-/
theorem MainTheorem :  -- PORT: dropped `public`
    SpherePackingConstant 24 = Dim24.LeechPacking.density ∧
      ∀ S : PeriodicSpherePacking 24,
        S.density = Dim24.LeechPacking.density → Dim24.IsometricToScaledLeech S := by
  refine ⟨SpherePackingConstant_eq_leech_density, fun S hS => ?_⟩
  simpa using Uniqueness.RigidityClassify.CE.leech_unique_optimal_periodic (S := S) hS

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
