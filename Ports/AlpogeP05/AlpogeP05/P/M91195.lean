module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M91195.lean`, readable `P/Framework/TensorValuations/DyadicCycleApproximation/DyadicCycleLowerBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M22157  -- PORT: their `P.M22157`
public import AlpogeP05.P.M37296  -- PORT: their `P.M37296`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w357961.v810778

theorem w423685 : w026558 :=
  Classical.byContradiction fun h => v211985 (v816579.w091369 h) (v816579.w761452 h)

end w357961.v810778

end AlpogeP05  -- PORT: see the namespace line
