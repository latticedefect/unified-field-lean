-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IneqB.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.Defs  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IneqCommon  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqCommon`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.FG.Inequalities  -- PORT: was `import SpherePacking.ModularForms.FG.Inequalities`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Inequality `B`

This file proves the sign condition `B(t) > 0` for all `t > 0`, corresponding to
Proposition `prop:ineqB` in `blueprint/src/subsections/modform-ineq.tex`.

## Main statements
* `MagicFunction.g.CohnElkies.B_pos`: positivity of `B` on `(0, ∞)`.
-/

namespace MagicFunction.g.CohnElkies

open Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Positivity of the auxiliary function `B` on `(0, ∞)`. -/
theorem B_pos {t : ℝ} (ht : 0 < t) : 0 < B t := by  -- PORT: dropped `public`
  set s : ℝ := 1 / t
  have hs : 0 < s := one_div_pos.2 ht
  have hΔpos : 0 < (Δ.resToImagAxis s).re := (Delta_imag_axis_pos).2 s hs
  have hB :
      B t = (-(t ^ (2 : ℕ))) * ((FReal s - c * GReal s) / (Δ.resToImagAxis s).re) := by
    simpa [s] using (B_eq_neg_mul_FG_div_Delta (t := t) ht)
  have hFG : FReal s - c * GReal s < 0 := by
    simpa [c] using (FG_inequality_2 (t := s) hs)
  have ht2 : 0 < t ^ (2 : ℕ) := pow_pos ht _
  simpa [hB] using mul_pos_of_neg_of_neg (neg_lt_zero.2 ht2) (div_neg_of_neg_of_pos hFG hΔpos)

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
