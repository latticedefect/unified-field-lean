-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTrunc.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.LeOne.TruncAux.CoeffModel  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Ineq2.LeOne.TruncAux.CoeffModel`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.RBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.RBounds`
import Mathlib.Analysis.Real.Pi.Bounds  -- PORT: was `public import Mathlib.Analysis.Real.Pi.Bounds`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Exact truncation for `ineq2_num` (`t ≤ 1` case)

This file defines the explicit degree-99 truncation used in the `t ≤ 1` case of Appendix A, Lemma
`ineq2`, after clearing the denominator `Δ(it)^2`.

The coefficient at degree `i` is the real number `ineq2_exact_coeff t i`, built from the rational
tables `CoeffModel.A0`, `CoeffModel.B0`, `CoeffModel.C0` by inserting the factors `t^2`, `t / pi`,
and `1 / pi^2`. The truncation sum is `ineq2_exact_trunc t`.

## Main definitions
* `ExactTrunc.ineq2_exact_coeff`
* `ExactTrunc.ineq2_exact_trunc`
-/


open scoped BigOperators

noncomputable section

namespace SpherePacking.Dim24.Ineq2LeOneTruncAux

open AppendixA
open CoeffModel

namespace ExactTrunc

/-- The exact degree-99 truncation coefficient used in Appendix A for the `ineq2` numerator
(after clearing `Δ(it)^2`). -/
  -- PORT: dropped `@[expose]`
def ineq2_exact_coeff (t : ℝ) (i : ℕ) : ℝ :=  -- PORT: dropped `public`
  (A0 i : ℝ) * t ^ (2 : ℕ)
    + (B0 i : ℝ) * t * (1 / Real.pi)
    + (C0 i : ℝ) * (1 / Real.pi) ^ (2 : ℕ)

/-- The exact degree-99 truncation sum built from `ineq2_exact_coeff` and the variable `r(t)`. -/
  -- PORT: dropped `@[expose]`
def ineq2_exact_trunc (t : ℝ) : ℝ :=  -- PORT: dropped `public`
  ∑ i ∈ Finset.range CoeffModel.N, ineq2_exact_coeff t i * (AppendixA.r t) ^ i

end SpherePacking.Dim24.Ineq2LeOneTruncAux.ExactTrunc
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
