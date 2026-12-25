-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/VarphiNeg/Statement.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.Defs  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Psi.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Varphi  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Varphi`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.VarphiNeg.GeOne.Negativity  -- PORT: was `import SpherePacking.Dim24.Inequalities.VarphiNeg.GeOne.Negativity`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.VarphiNeg.LeOne.Negativity  -- PORT: was `import SpherePacking.Dim24.Inequalities.VarphiNeg.LeOne.Negativity`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Negativity of `varphi(it)`

Negativity of `varphi(it)` for all `t > 0` (Appendix A, Lemma `phinonpos`).

## Main statements
* `varphi_imagAxis_neg`
-/

namespace SpherePacking.Dim24

/-- Negativity of `varphi(it)` for all `t > 0` (Lemma A.1 / `lemma:phinonpos` in `dim_24.tex`). -/
theorem varphi_imagAxis_neg (t : ℝ) (ht : 0 < t) :  -- PORT: dropped `public`
    (varphi (it t ht)).re < 0 := by
  by_cases h : 1 ≤ t
  · exact varphi_imagAxis_neg_ge_one (t := t) (ht0 := ht) h
  · exact varphi_imagAxis_neg_le_one (t := t) (ht0 := ht) (le_of_not_ge h)

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
