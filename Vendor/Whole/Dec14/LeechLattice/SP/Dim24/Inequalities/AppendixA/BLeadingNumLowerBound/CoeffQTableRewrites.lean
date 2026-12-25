-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/CoeffQTableRewrites.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.VarphiTable  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.VarphiTable`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.Phi1CoreTable  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.Phi1CoreTable`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.Phi2CoreTable  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.Phi2CoreTable`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.CoeffMatchingLemmas  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.CoeffMatchingLemmas`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
Table-based simp lemmas for `coeffQ` on the `q`-series lists used in Appendix A.

This module is intentionally lightweight (it does not import the heavy `PsiTable` certificate),
so other developments can use the table rewrites without depending on that table.
-/

namespace SpherePacking.Dim24.AppendixA.BleadingCoeffs
/-
We expose these as `simp` lemmas with an `if` guard, so that for concrete indices the guard reduces
by computation.
-/

private lemma coeffQ_eq_zero_of_QN_le {l : List ℚ} (hlen : l.length = QN) {n : ℕ} (hn : QN ≤ n) :
    coeffQ l n = 0 := by
  have : l.length ≤ n := by simpa [hlen] using hn
  simpa [coeffQ] using List.getD_eq_default (l := l) (d := (0 : ℚ)) (n := n) this

/--
Rewrite `coeffQ phinumQ n` using the precomputed `varphiNumCoeffsZ_table`.

The `if n < QN` guard ensures this reduces by computation for concrete indices.
-/
@[simp] lemma coeffQ_phinumQ_eq_table (n : ℕ) :  -- PORT: dropped `public`
    coeffQ phinumQ n =
      if n < QN then (varphiNumCoeffsZ_table.getD n 0 : ℚ) else 0 := by
  by_cases hn : n < QN
  · simpa [hn] using
      (SpherePacking.Dim24.AppendixA.coeffQ_phinumQ_eq (n := n) hn).trans
        (coeffVarphiNum_eq_table (n := n) (hn := by simpa using hn))
  · have hlen : phinumQ.length = QN := by simp [phinumQ, addQ, QN]
    simpa [hn] using
      coeffQ_eq_zero_of_QN_le (l := phinumQ) hlen (Nat.le_of_not_gt hn)

/--
Rewrite `coeffQ phi2CoreQ n` using the precomputed `phi2CoreCoeffsZ_table`.

The `if n < QN` guard ensures this reduces by computation for concrete indices.
-/
@[simp] lemma coeffQ_phi2CoreQ_eq_table (n : ℕ) :  -- PORT: dropped `public`
    coeffQ phi2CoreQ n =
      if n < QN then (phi2CoreCoeffsZ_table.getD n 0 : ℚ) else 0 := by
  by_cases hn : n < QN
  · simpa [hn] using
      (SpherePacking.Dim24.AppendixA.coeffQ_phi2CoreQ_eq (n := n) hn).trans
        (coeffPhi2Core_eq_table (n := n) (hn := by simpa using hn))
  · have hlen : phi2CoreQ.length = QN := by simp [phi2CoreQ, addQ, QN]
    simpa [hn] using
      coeffQ_eq_zero_of_QN_le (l := phi2CoreQ) hlen (Nat.le_of_not_gt hn)

/--
Rewrite `coeffQ phi1CoreQ n` using the precomputed `phi1CoreCoeffsZ_table`.

The `if n < QN` guard ensures this reduces by computation for concrete indices.
-/
@[simp] lemma coeffQ_phi1CoreQ_eq_table (n : ℕ) :  -- PORT: dropped `public`
    coeffQ phi1CoreQ n =
      if n < QN then (phi1CoreCoeffsZ_table.getD n 0 : ℚ) else 0 := by
  by_cases hn : n < QN
  · simpa [hn] using
      (SpherePacking.Dim24.AppendixA.coeffQ_phi1CoreQ_eq (n := n) hn).trans
        (coeffPhi1Core_eq_table (n := n) (hn := by simpa using hn))
  · have hlen : phi1CoreQ.length = QN := by simp [phi1CoreQ, addQ, QN]
    simpa [hn] using
      coeffQ_eq_zero_of_QN_le (l := phi1CoreQ) hlen (Nat.le_of_not_gt hn)

end SpherePacking.Dim24.AppendixA.BleadingCoeffs

end SPPort  -- PORT: see the namespace line
