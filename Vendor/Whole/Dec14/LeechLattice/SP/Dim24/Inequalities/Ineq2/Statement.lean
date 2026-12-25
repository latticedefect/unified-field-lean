-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/Statement.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.Defs  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Psi.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Varphi  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Varphi`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOne.NumTruncBound  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOne.NumTruncBound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.LeOne.Positivity  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.LeOne.Positivity`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Positivity statement for Lemma `ineq2`

This file combines the `t ≥ 1` and `t ≤ 1` cases of Appendix A, Lemma `ineq2` to show that, for all
`t > 0`, the real part of
`varphi (it t) - (432 / Real.pi ^ 2) * ψS (it t)` is strictly positive.

## Main statements
* `ineq2_imagAxis`
-/

namespace SpherePacking.Dim24

/-- Positivity of `varphi (it t) - (432 / Real.pi ^ 2) * ψS (it t)` for all `t > 0`
(Appendix A, Lemma `ineq2`). -/
theorem ineq2_imagAxis (t : ℝ) (ht : 0 < t) :  -- PORT: dropped `public`
    0 < (varphi (it t ht) - (432 / (Real.pi ^ 2) : ℂ) * ψS (it t ht)).re := by
  by_cases h : 1 ≤ t
  · exact ineq2_imagAxis_ge_one (t := t) (ht0 := ht) h
  · exact ineq2_imagAxis_le_one (t := t) (ht0 := ht) (le_of_not_ge h)

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
