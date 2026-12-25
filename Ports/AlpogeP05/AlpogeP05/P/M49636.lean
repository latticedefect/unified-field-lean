module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M49636.lean`, readable `P/Framework/SubmoduleSystems/L2Filtrations/JointRankMeasure.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M59505  -- PORT: their `P.M59505`
import AlpogeP05.P.M74361  -- PORT: their `P.M74361`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
theorem w254733 (x y : w560912 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := w371586.w254733 x y
def w663959 (x y : w560912 L) : Measure (ℝ × ℝ) := (w254733 x y).choose
def v008408 (x : w560912 L) : Measure ℝ := (w663959 x x).map Prod.fst
def v463997 (x : w560912 L) : ℝ := ∫ a, a ∂x.v008408
def w615686 (deg : L → ℝ) (x : w560912 L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end w560912
def w560912.w219048 {L : Type*} [w694147 L] (y : w560912 L) : w560912 L := y.v933416 (-y.v463997)

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
