module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M67763.lean`, readable `P/Framework/PrimePowerFiltrations/AsymptoticGeometry/DistIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M19375  -- PORT: their `P.M19375`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961

namespace w903466
variable {X Y : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y] [v767560 Y]
open v767560

theorem w322150 (z x y : X) : w530770 z (mid x y) = w530770 z (x ⊞₂ y) / 2 := by
  rw [w275544, w659468]; push_cast; ring

theorem w029274 (x y : X) : w225675 (mid x y) ^ 2 = (w225675 x ^ 2 + w225675 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [w275544, w889675, mul_pow, w909958, v758105]; push_cast; ring

theorem w867172 {z x y : X} (e : w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (w281695 x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, v758105 z, w322150, w029274, e, v758105 z x, v758105 z y]; ring
  have flat := w715077 (by norm_num) cn w755921 w755921
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [w661912 x, w661912 y, box, box, v039638, mul_pow, mid, mid, flat]
  push_cast; ring

end w903466

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
