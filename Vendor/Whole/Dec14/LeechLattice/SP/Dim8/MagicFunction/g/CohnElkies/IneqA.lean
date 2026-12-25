-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IneqA.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.Defs  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IneqCommon  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqCommon`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.FG.Inequalities  -- PORT: was `import SpherePacking.ModularForms.FG.Inequalities`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Inequality `A(t) < 0`

This file proves blueprint proposition `prop:ineqA`: `A t < 0` for all `t > 0`.

Blueprint reference: `blueprint/src/subsections/modform-ineq.tex`, Proposition `prop:ineqA`.

## Main statement
* `A_neg`
-/

namespace MagicFunction.g.CohnElkies

open Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- For all `t > 0`, the auxiliary function `A t` is negative. -/
theorem A_neg {t : ℝ} (ht : 0 < t) : A t < 0 := by  -- PORT: dropped `public`
  set s : ℝ := 1 / t
  have hs : 0 < s := one_div_pos.2 ht
  have hΔpos : 0 < (Δ.resToImagAxis s).re := (Delta_imag_axis_pos).2 s hs
  have hA :
      A t = (-(t ^ (2 : ℕ))) * ((FReal s + c * GReal s) / (Δ.resToImagAxis s).re) := by
    simpa [s] using (A_eq_neg_mul_FG_div_Delta (t := t) ht)
  have hFG : 0 < FReal s + c * GReal s := by
    simpa [c] using (FG_inequality_1 (t := s) hs)
  have ht2 : 0 < t ^ (2 : ℕ) := pow_pos ht _
  simpa [hA] using mul_neg_of_neg_of_pos (neg_lt_zero.2 ht2) (div_pos hFG hΔpos)

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
