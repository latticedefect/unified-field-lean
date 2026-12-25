module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M90152.lean`, readable `P/Framework/PointHyperplaneModels/SL2Representations/OnePointCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M34333  -- PORT: their `P.M34333`
public import AlpogeP05.P.M23016  -- PORT: their `P.M23016`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure w182691 (L : OnePoint K → w559729 M) : Prop where
  w224517 : ∀ s s', s ≠ s' → w560912.w880964 (L (v343061 p s)) (L (v343061 p s'))
  w368210 : ∀ s, w926984 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L (v343061 p s) = L (v343061 p s)
def w105516 (L : OnePoint K → w559729 M) (y : w559729 M) : Prop :=
  w560912.w746031 (L (0 : K)) (L (1 : K)) y ∧ w560912.w746031 (L (0 : K)) (L OnePoint.infty) y ∧
    w560912.w746031 (L (1 : K)) (L OnePoint.infty) y
def w471880 (L : OnePoint K → w559729 M) : Prop := ∀ s a, (L (v343061 p s)).v008408 {a} = 0
end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
