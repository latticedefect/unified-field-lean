module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M19771.lean`, readable `P/Framework/TensorValuations/LiouvilleFlats/NonemptyLiouvilleFlatCertificate.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M59042  -- PORT: their `P.M59042`
public import AlpogeP05.P.M84683  -- PORT: their `P.M84683`
public import AlpogeP05.P.M03577  -- PORT: their `P.M03577`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology

namespace w357961

theorem w026558.w549186 (h : w026558) : Nonempty w039973 :=
  w303269.w549186 h.w481863.w284285

end w357961

end AlpogeP05  -- PORT: see the namespace line
