-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Scale.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Scaling periodic packings

This file records basic lemmas about scaling a periodic packing: scaling preserves density, and
every periodic packing can be rescaled to have separation `2`.

## Main statements
* `PeriodicSpherePacking.scale_density`
* `PeriodicSpherePacking.exists_scale_separation_eq_two`
-/

namespace SpherePacking.Dim24

open scoped Real

/-- Scaling a periodic packing does not change its density. -/
@[simp] theorem PeriodicSpherePacking.scale_density {d : ℕ} (S : PeriodicSpherePacking d)  -- PORT: dropped `public`
    {c : ℝ}
    (hc : 0 < c) :
    (PeriodicSpherePacking.scale (S := S) hc).density = S.density := by
  -- `PeriodicSpherePacking.scale` is defined via `SpherePacking.scale`.
  simpa using! SpherePacking.scale_density (S := S.toSpherePacking) (hc := hc)  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)

/-- Every periodic packing can be rescaled to have separation `2`. -/
theorem PeriodicSpherePacking.exists_scale_separation_eq_two {d : ℕ}  -- PORT: dropped `public`
    (S : PeriodicSpherePacking d) :
    ∃ c : ℝ, ∃ hc : 0 < c, (PeriodicSpherePacking.scale (S := S) hc).separation = 2 := by
  refine ⟨2 / S.separation, div_pos two_pos S.separation_pos, by
    simp [PeriodicSpherePacking.scale, SpherePacking.scale, S.separation_pos.ne']⟩

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
