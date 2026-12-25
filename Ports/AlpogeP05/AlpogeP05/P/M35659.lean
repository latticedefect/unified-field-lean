module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M35659.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/NonemptyPowerInvariantGaussianModel.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M30154  -- PORT: their `P.M30154`
public import AlpogeP05.P.M81179  -- PORT: their `P.M81179`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem w722610.w912216 (P : w722610) : Nonempty v359527 := by
  obtain ⟨W, hW, pow⟩ := w211254
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.w706105 W (hyperfilter ℕ)
  have h := hl.w218559 h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.v153612 w982588
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.v227210 h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.w453896 h𝒰 hW r⟩,
    hl.v666667 h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
