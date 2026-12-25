module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M16751.lean`, readable `P/Framework/PrimePowerFiltrations/GoodRuleTowers/AddMem.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M26719  -- PORT: their `P.M26719`
import AlpogeP05.P.M38668  -- PORT: their `P.M38668`
import AlpogeP05.P.M01696  -- PORT: their `P.M01696`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)
open MeasureTheory
open scoped NNReal
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l η' l' : ℝ} [W.IsDense]

theorem v707039 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (sub : w247121 η' l' ⊆ w247121 η l) (L : w057328 D η l)
    (L' : w057328 D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact v362312.w817567 h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
