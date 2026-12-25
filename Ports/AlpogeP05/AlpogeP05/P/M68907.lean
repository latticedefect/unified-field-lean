module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M68907.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/ConvexOnUniv.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import Mathlib
import AlpogeP05.P.M82397  -- PORT: their `P.M82397`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Set
namespace w357961

theorem w908247 {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ z h, 0 ≤ h → 2 * f z ≤ f (z - h) + f (z + h)) : ConvexOn ℝ univ f := by
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz => ?_
  have hxz : 0 ≤ z - x := by linarith
  have key := w936332 (g := fun t => (z - x) * (f t - f x) - (t - x) * (f z - f x)) (sub_nonneg.1 hxz)
    (by fun_prop) (fun t h hh _ _ => by nlinarith [mul_le_mul_of_nonneg_left (hm t h hh) hxz]) (by simp) (by simp)
    y ⟨hxy.le, hyz.le⟩
  rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
  linarith

end w357961

end AlpogeP05  -- PORT: see the namespace line
