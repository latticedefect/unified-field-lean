-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Apply.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.Radial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.Radial`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Applying Laplace representations to `a`, `b`, and `f`

This file records the basic radial rewriting lemmas for `a`, `b`, and `f` in terms of the
one-variable profiles `aProfile` and `bProfile`. These rewrites are used when applying analytic
continuation formulas to prove the Cohn-Elkies sign conditions.

## Main statements
* `LaplaceTmp.LaplaceApply.a_apply`
* `LaplaceTmp.LaplaceApply.b_apply`
* `LaplaceTmp.LaplaceApply.f_apply`
-/

namespace SpherePacking.Dim24.LaplaceTmp.LaplaceApply

noncomputable section

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

-- Basic radial application lemmas for `a`, `b`, and `f`.

/-- Rewrite `a x` in terms of the one-variable profile `aProfile`. -/
lemma a_apply (x : ℝ²⁴) : a x = aProfile (‖x‖ ^ (2 : ℕ)) := by  -- PORT: dropped `public`
  simp [Dim24.a, Dim24.aAux]

/-- Rewrite `b x` in terms of the one-variable profile `bProfile`. -/
lemma b_apply (x : ℝ²⁴) : b x = bProfile (‖x‖ ^ (2 : ℕ)) := by  -- PORT: dropped `public`
  simp [Dim24.b]

/-- Rewrite `f x` as a linear combination of `aProfile (‖x‖^2)` and `bProfile (‖x‖^2)`. -/
lemma f_apply (x : ℝ²⁴) :  -- PORT: dropped `public`
    f x =
      (- (Real.pi * Complex.I) / (113218560 : ℂ)) * aProfile (‖x‖ ^ (2 : ℕ)) -
        (Complex.I / ((262080 : ℂ) * Real.pi)) * bProfile (‖x‖ ^ (2 : ℕ)) := by
  simp [Dim24.f, a_apply, b_apply]

end

end SpherePacking.Dim24.LaplaceTmp.LaplaceApply

end SPPort  -- PORT: see the namespace line
