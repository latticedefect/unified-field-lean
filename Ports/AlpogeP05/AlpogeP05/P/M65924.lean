module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M65924.lean`, readable `P/Framework/GaussianModelRealization/TaggedFunctionalRealization/HcolsMatrix.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M84136  -- PORT: their `P.M84136`
import AlpogeP05.P.M13886  -- PORT: their `P.M13886`
import AlpogeP05.P.M02363  -- PORT: their `P.M02363`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

theorem w141786.w273739 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) : Nonempty (w256928 r) :=
  w303464.w760919 r fun _ _ => w303464.w468633 _

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
