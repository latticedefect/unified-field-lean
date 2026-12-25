module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M55099.lean`, readable `P/CellFunctionalCalculus/CellStabilisers/IsComplStep.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M50951  -- PORT: their `P.M50951`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R}

theorem w347271 {x x' : M.F} (h : w560912.w880964 x x') {a : ℝ} (ha : x.v008408 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := v420153 h a ha
  rw [← h₁, ← h₂]
  exact v747052.Sub.w551292 he

end w322504
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
