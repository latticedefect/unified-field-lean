module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M17735.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/NonemptyMixedAlphabetSeedOfBinary.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M45710  -- PORT: their `P.M45710`
import AlpogeP05.P.M55900  -- PORT: their `P.M55900`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem w915910.w347637 (m : w915910 w656522) : Nonempty (w915910 v642603) :=
  ⟨⟨m.M, m.mass, w023195.w406245 m, w023195.w885701 m, w023195.w370710 m, w023195.w095549 m, w023195.w786602 m,
    fun ℓ => w023195.w018879 (m.Δ ℓ), w023195.w712619 m⟩⟩

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
