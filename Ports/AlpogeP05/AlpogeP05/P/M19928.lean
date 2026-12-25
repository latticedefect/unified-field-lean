module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M19928.lean`, readable `P/Framework/SubmoduleSystems/MeasuredSystems/SubForallCongrGt.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M84607  -- PORT: their `P.M84607`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w708050
universe u
open v747052
variable {R : Type} [CommRing R] {I : Type} {M : I → v747052.{u} R} {ι : Type} [Fintype ι]

theorem w817572 (S : ∀ i, (M i).Sub Unit) : w816899 (fun i => (S i).pow ι) = (w816899 S).pow ι :=
  Sub.ext fun _ => w383104.trans <| (forall_congr' fun _ => Sub.v998217).trans <| forall_comm.trans <|
    (Sub.v998217.trans (forall_congr' fun _ => w383104)).symm

end w357961.w708050

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
