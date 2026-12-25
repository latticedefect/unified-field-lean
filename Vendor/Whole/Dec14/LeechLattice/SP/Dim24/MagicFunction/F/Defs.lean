-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Defs.Eigenfunction  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.Defs.Eigenfunction`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.Fourier  -- PORT: was `public import SpherePacking.ForMathlib.Fourier`
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Definitions of `f` and `scaledF`

This file defines the auxiliary Schwartz function `f` and its scaled version `scaledF`, used in
the dimension-24 LP bound.

## Main definitions
* `f`
* `scaledF`

## References
`dim_24.tex`, Section 4 (`sec:proof`).
-/

open scoped FourierTransform ENNReal SchwartzMap _root_.ENNReal _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24

/-- The auxiliary function `f` (called `f` in `dim_24.tex`). -/
noncomputable def f : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  (- ((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) • a -
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) • b

/-- A scaled version of `f` satisfying the radius-1 Cohn-Elkies hypotheses.

We take `scaledF(x) = f(2 • x)`.
-/
noncomputable def scaledF : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  let c : ℝ := 2
  let A : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴ := LinearEquiv.smulOfNeZero (K := ℝ) (M := ℝ²⁴) c two_ne_zero
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
