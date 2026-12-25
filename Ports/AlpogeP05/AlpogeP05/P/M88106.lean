module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M88106.lean`, readable `P/Framework/PrimePowerFiltrations/LiftingModels/MassSubgroupZMod.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M48707  -- PORT: their `P.M48707`
public import AlpogeP05.P.M90392  -- PORT: their `P.M90392`
import AlpogeP05.P.M64297  -- PORT: their `P.M64297`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}
theorem w783147 (h : w478944 p η l) (hG : w767388 D η l j G) : Nonempty (w787681 D η l G) := by
  obtain ⟨T⟩ := w748869 W.mass (w596133 W j) (w071100 G) fun g => (w694488 h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (w855494.w862558 T h hG).w875087 T.mass
  exact ⟨T, Z, hF, hH⟩

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
