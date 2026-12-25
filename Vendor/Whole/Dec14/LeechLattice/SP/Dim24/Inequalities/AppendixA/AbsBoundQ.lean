-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/AbsBoundQ.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas`
import Mathlib.Algebra.Algebra.Rat

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
`ℚ`-valued variant of `AppendixA.absBound`.

The real-valued bound `absBound` is used to control the absolute value of a truncated coefficient
list by a simple geometric-series estimate. In Appendix A we also need a rational version so that
we can transport explicit bounds produced by computation.

The definition `absBoundQ` follows the same recursion as `absBound`, and `absBoundQ_cast` relates
the two by coercion to `ℝ`.
-/


namespace SpherePacking.Dim24.AppendixA

noncomputable section

/--
Rational coefficient bound used in Appendix A.

For a list `a₀, a₁, ...` and a constant `cQ`, this returns the sum
`|a₀| + cQ * (|a₁| + cQ * (...))`.
-/
  -- PORT: dropped `@[expose]`
def absBoundQ : List ℚ → ℚ → ℚ  -- PORT: dropped `public`
  | [], _ => 0
  | a :: l, cQ => |a| + cQ * absBoundQ l cQ

/-- Casting `absBoundQ` to `ℝ` agrees with the real definition `absBound`. -/
lemma absBoundQ_cast (l : List ℚ) (cQ : ℚ) :  -- PORT: dropped `public`
    (absBound l (cQ : ℝ)) = (absBoundQ l cQ : ℝ) := by
  induction l <;> simp [absBound, absBoundQ, *, Rat.cast_abs]

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
