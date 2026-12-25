-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiRSeriesSetup/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.RBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.RBounds`
import Mathlib.Topology.Algebra.InfiniteSum.Basic  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
### Basic `r`-series definitions

We use the real parameter `r(t) = exp(-π t)` and its cast `rC t : ℂ`. The `rseries` of an integer
coefficient function `a : ℕ → ℤ` is the complex series `∑' n, (a n : ℂ) * (rC t)^n`.
-/

namespace SpherePacking.Dim24.AppendixA

noncomputable section

open scoped BigOperators

/-- The complex number `r(t)` viewed in `ℂ`. -/
def rC (t : ℝ) : ℂ := (r t : ℂ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The `r`-series with integer coefficients `a`, evaluated at the parameter `t`. -/
def rseries (a : ℕ → ℤ) (t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑' n : ℕ, (a n : ℂ) * (rC t) ^ n

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
