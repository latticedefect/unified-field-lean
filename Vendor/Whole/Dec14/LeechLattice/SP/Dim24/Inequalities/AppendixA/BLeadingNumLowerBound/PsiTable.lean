-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiTable.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/- Explicit `ψI` numerator coefficient table (`ℤ`, length `100`). -/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingCoeffs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingCoeffs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.PsiInumCoeffsTable  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.PsiInumCoeffsTable`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
### `ψI` numerator coefficients (as integers)

The explicit coefficient table lives in `Dim24.Inequalities.AppendixA.PsiInumCoeffsTable`.
Here we provide the simp lemma connecting `BleadingCoeffs.psiInumCoeffs` to the table.
-/

namespace SpherePacking.Dim24.AppendixA

set_option maxHeartbeats 1000000 in
-- The `decide` certificate below is expensive.
set_option maxRecDepth 4000 in
-- Needed to avoid recursion-depth timeouts.
private lemma psiInumCoeffs_table_eq : BleadingCoeffs.psiInumCoeffs = psiInumCoeffs_table := by
  -- One kernel computation; kept in a dedicated file to isolate the cost.
  decide

/-- `getD` access to `BleadingCoeffs.psiInumCoeffs` agrees with the explicit table. -/
@[simp] lemma psiInumCoeffs_getD_eq (n : ℕ) :  -- PORT: dropped `public`
    BleadingCoeffs.psiInumCoeffs.getD n 0 = psiInumCoeffs_table.getD n 0 := by
  simp [psiInumCoeffs_table_eq]

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
