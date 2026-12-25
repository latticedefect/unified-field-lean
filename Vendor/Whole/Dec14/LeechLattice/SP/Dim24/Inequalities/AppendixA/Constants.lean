-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/Constants.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.RBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.RBounds`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
Shared constants and basic functions used throughout the Appendix A truncation arguments.

We keep these definitions public (not `private`) so that other Appendix A files can reuse them
without carrying around hidden `_private` names in theorem statements.
-/


open scoped Real

namespace SpherePacking.Dim24.AppendixA

noncomputable section

/-- The error tolerance `10^(-50)` used in `appendix.txt`. -/
  -- PORT: dropped `@[expose]`
def eps : ℝ := (10 : ℝ) ^ (-50 : ℤ)  -- PORT: dropped `public`

/-- The `q`-parameter on the imaginary axis: `q(t) = exp(-2πt)`. -/
  -- PORT: dropped `@[expose]`
def q (t : ℝ) : ℝ := Real.exp (-2 * Real.pi * t)  -- PORT: dropped `public`

/-- Positivity of the `q`-parameter: `0 < q t`. -/
lemma q_pos (t : ℝ) : 0 < q t := by  -- PORT: dropped `public`
  simpa [q] using Real.exp_pos (-2 * Real.pi * t)

/-- Nonnegativity of the `q`-parameter: `0 ≤ q t`. -/
lemma q_nonneg (t : ℝ) : 0 ≤ q t := (q_pos t).le  -- PORT: dropped `public`

/-- Relation between `q(t) = exp(-2πt)` and `r(t) = exp(-πt)`: `q t = (r t)^2`. -/
lemma q_eq_r_sq (t : ℝ) : q t = (r t) ^ (2 : ℕ) := by  -- PORT: dropped `public`
  dsimp [q, r]
  have h : (-(2 * Real.pi * t)) = (-Real.pi * t) + (-Real.pi * t) := by ring
  simp [h, Real.exp_add, pow_two]

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
