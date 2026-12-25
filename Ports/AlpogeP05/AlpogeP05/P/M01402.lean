module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M01402.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/InlMemInr.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M36796  -- PORT: their `P.M36796`
import AlpogeP05.P.M06140  -- PORT: their `P.M06140`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w915910
variable {m : w915910 v642603} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (w513829 : m.v892800 J) (h : w887255 w142571.v818032 J Δ)
  {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)
include w513829 h r
theorem v892800.v227210 : w313321 w142571.v818032 F := w513829.w903551 h r
end w915910

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
