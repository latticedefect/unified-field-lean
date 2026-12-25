module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M80899.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/SurjectiveEqCone.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M48605  -- PORT: their `P.M48605`
import AlpogeP05.P.M50916  -- PORT: their `P.M50916`
import AlpogeP05.P.M02538  -- PORT: their `P.M02538`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem v359527.v349236.w826864 {Z : v359527} (P : Nat.Primes) (D : Z.v349236 P) :
    Nonempty (v760493 Z.w554418 D.w546284 (w637941 P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.w683437.elim fun r => r.v230108 (K' := AlgebraicClosure (ZMod P.1))

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
