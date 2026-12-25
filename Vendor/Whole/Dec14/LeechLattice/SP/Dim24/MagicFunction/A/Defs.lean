-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.DefsAux.Schwartz.Function  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.DefsAux.Schwartz.Function`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Magic function `a`

Definition of the `+1` Fourier eigenfunction `a` in dimension `24`.

Paper reference: `dim_24.tex`, Section 2 (`sec:a`), equation (2.7) and Lemma 2.1.

## Main definitions
* `a`
-/

section


open scoped SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24

/-- The +1 eigenfunction `a : 𝓢(ℝ²⁴,ℂ)`.

Faithfulness note:
In the paper, `a(r)` is first defined for `r>2` by a contour integral, then analytically continued
to all real `r`, and finally interpreted as a radial Schwartz function on `ℝ²⁴`.
-/
noncomputable def a : 𝓢(ℝ²⁴, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  SpherePacking.Dim24.aAux

end SpherePacking.Dim24

end

end SPPort  -- PORT: see the namespace line
