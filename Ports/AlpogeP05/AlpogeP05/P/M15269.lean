module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M15269.lean`, readable `P/Framework/GaussianModelRealization/PlanarTensorFamilies/HFExistsFlat.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M98607  -- PORT: their `P.M98607`
public import AlpogeP05.P.M54107  -- PORT: their `P.M54107`
import AlpogeP05.P.M28794  -- PORT: their `P.M28794`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

theorem w752943 {F : Flat} (hF : F.w735106) {r : w879198 (w142571 w656522) (w142571 w656522)} (h : w375746 F r) (h0 : w333854 r)
    {I I' : Finset w656522} (hd : Disjoint I I') : Nonempty (w778730 r I I') := by
  obtain ⟨F', hF', hm⟩ := w410105 F hF
  exact v287214.v232698.w752943 ⟨hm, hF, hF', h, h0⟩ hd

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
