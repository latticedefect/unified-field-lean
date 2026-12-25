-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Packing  -- PORT: was `public import SpherePacking.Dim24.Packing`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Definitions for the dimension-24 uniqueness statement

These are separated from `SpherePacking/Dim24/Uniqueness.lean` so that supporting modules can
`public import` them without creating import cycles.

## Main definitions
* `PeriodicSpherePacking.Isometric`
* `IsometricToScaledLeech`
* `HasLeechDistanceSpectrum`
-/


namespace SpherePacking.Dim24

open scoped ENNReal _root_.ENNReal  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Isometry equivalence for periodic packings: same sphere configuration up to an ambient isometry.

Faithfulness note:
In our `SpherePacking` structure, `separation` is part of the data (it fixes the sphere radius
`separation/2`). Equality of center sets alone would not rule out choosing a smaller separation
than the true minimal distance, so we include `separation` in the equivalence.
-/
def PeriodicSpherePacking.Isometric (S T : PeriodicSpherePacking d) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  S.separation = T.separation ∧
    ∃ e : V ≃ᵢ V, e '' S.centers = T.centers


end

/-- The "scaled-isometric to the Leech packing" conclusion appearing in Theorem 1.1. -/
def IsometricToScaledLeech (S : PeriodicSpherePacking 24) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∃ c : ℝ, ∃ hc : 0 < c,
    PeriodicSpherePacking.Isometric S (PeriodicSpherePacking.scale (S := LeechPacking) (d := 24) hc)

/-- A convenient intermediate invariant: the set of squared interpoint distances is contained in
`{2k | k ≥ 2}` (the Leech "even norm" spectrum), after suitable normalization.

This is the kind of constraint produced by the equality case analysis in Cohn-Elkies, Section 8,
combined with the root structure of the auxiliary function `f`.
-/
def HasLeechDistanceSpectrum (S : PeriodicSpherePacking 24) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∀ x y : S.centers, x ≠ y → ∃ k : ℕ, 2 ≤ k ∧ ‖(x : ℝ²⁴) - (y : ℝ²⁴)‖ ^ 2 = (2 : ℝ) * k

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
