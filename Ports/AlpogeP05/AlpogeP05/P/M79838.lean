module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M79838.lean`, readable `P/Framework/PointHyperplaneModels/ModelConstruction/MeasurableSetEqIoc.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M15467  -- PORT: their `P.M15467`
public import AlpogeP05.P.M93305  -- PORT: their `P.M93305`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
theorem w875087 [IsAlgClosed K] (hM : M.v296260 = 1) (X : v287062 a) : Nonempty (w882689 X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := w037334 ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := w342987.w635851 ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.w748276 T.src.one
  exact B'.v478784 hM E.i X

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
