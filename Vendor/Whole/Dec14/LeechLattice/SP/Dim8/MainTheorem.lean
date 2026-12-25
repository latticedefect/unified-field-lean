-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MainTheorem.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.E8.Packing  -- PORT: was `public import SpherePacking.Dim8.E8.Packing`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.UpperBound  -- PORT: was `import SpherePacking.Dim8.UpperBound`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Main theorem in dimension 8

We prove that the optimal sphere packing density in `R^8` is achieved by the `E8` lattice packing:
`SpherePackingConstant 8 = E8Packing.density`.

This file packages the final equality by combining the upper bound from
`SpherePacking.Dim8.UpperBound` with the lower bound coming from the definition of
`SpherePackingConstant`.
-/

namespace SpherePacking.Dim8

open SpherePacking E8

/-- The `E8` packing is one of the packings in the supremum defining `SpherePackingConstant 8`. -/
theorem E8Packing_density_le_SpherePackingConstant :
    E8Packing.density ≤ SpherePackingConstant 8 := by
  simpa [SpherePackingConstant] using
    le_iSup (fun S : SpherePacking 8 => S.density) E8Packing.toSpherePacking

/-- Main theorem (dimension 8): the optimal packing density equals `E8Packing.density`. -/
theorem MainTheorem : SpherePackingConstant 8 = E8Packing.density :=  -- PORT: dropped `public`
  le_antisymm SpherePackingConstant_le_E8Packing_density E8Packing_density_le_SpherePackingConstant

end SpherePacking.Dim8

end SPPort  -- PORT: see the namespace line
