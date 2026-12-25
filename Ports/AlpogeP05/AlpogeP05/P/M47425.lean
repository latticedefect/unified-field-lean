module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M47425.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/LocalResolutionDataNeZero.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M55308  -- PORT: their `P.M55308`
public import AlpogeP05.P.M17746  -- PORT: their `P.M17746`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

theorem w719132 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.w186651
  let ⟨_, ⟨e⟩⟩ := P.N.w361804 P.w050328
  P.w719132 e

end w791443

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
