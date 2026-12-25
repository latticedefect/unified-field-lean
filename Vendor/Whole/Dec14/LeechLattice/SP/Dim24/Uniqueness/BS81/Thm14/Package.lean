-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm14/Package.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.Design.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.Design.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# BS81 Theorem 14 package

BS81 Theorem 14 asserts that if `C` is an optimal `(24, 196560, 1/2)` code, then:
* `C` is a tight spherical `11`-design in `Ω₂₄`,
* the distance distribution is given explicitly by equation (11),
* and `C` carries a `6`-class association scheme.

For the kissing-uniqueness route in this development, the association-scheme portion is not used.
Instead we derive the only required intersection number (the `44` common-neighbors count) directly
from the design and distance-distribution package, via spherical mixed moments; see
`paper/Notes/SphericalLP/bs81_common_neighbors_44.tex`.

This file packages the needed conclusions as the structure `EqCase24Pkg`.
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm14

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The full conclusion package of BS81 Theorem 14. -/
structure EqCase24Pkg (C : Set ℝ²⁴) : Prop extends Uniqueness.BS81.EqCase24 C where  -- PORT: dropped `public`
  /-- BS81 design property (equation (14)) with `t=11`, stated for the `Finset` of `C`. -/
  design11 : IsBS81SphericalDesign24 11 code.finite.toFinset

attribute [grind cases] EqCase24Pkg

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm14

end SPPort  -- PORT: see the namespace line
