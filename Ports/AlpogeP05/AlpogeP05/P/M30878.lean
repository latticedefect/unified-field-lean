module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M30878.lean`, readable `P/Framework/PointHyperplaneModels/ModelConstruction/ExistsNullCondition2.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M48901  -- PORT: their `P.M48901`
import AlpogeP05.P.M45690  -- PORT: their `P.M45690`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open v287062
theorem w960669.w893617 (O : v011500 K (w921064 p)) (Q : w960669 O.a) (hQ : Q.w518530) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (P : v287062 O'.a), (∀ v ≠ 0, P.F v = d.w392085 (Q.F v)) ∧
      ∀ G : v287062 O.a, Q.w743117 G → ∃ G' : v287062 O'.a, d.w891620 G G' ∧ v874542 G' P :=
  Top.w893617 O Q hQ

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
