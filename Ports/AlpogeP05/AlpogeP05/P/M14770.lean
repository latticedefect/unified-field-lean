-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M14770.lean`, readable `P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M27366  -- PORT: their `P.M27366`
import AlpogeP05.P.M79333  -- PORT: their `P.M79333`
import AlpogeP05.P.M91195  -- PORT: their `P.M91195`
import AlpogeP05.P.M51285  -- PORT: their `P.M51285`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w439130.G
open w357961

theorem w148654 : w016441 :=
  let ⟨c⟩ := v810778.w423685.w549186
  v174784.v452872 c

theorem w239171 (hD : w322656 w560388.w095491) (hW : w207276 w560388.w095491)
    (hA : w097485 w560388.w095491) (hR : w300987 w560388.w095491) (hB : w915627 w560388.w095491) : v700657 :=
  w738564 (fun R _ => w375316 w148654 R) hD hW hA hR hB

end w439130.G

end AlpogeP05  -- PORT: see the namespace line
