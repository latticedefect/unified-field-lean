module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M60011.lean`, readable `P/Framework/PointHyperplaneModels/ModelConstruction/DownActSmul.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M66966  -- PORT: their `P.M66966`
import AlpogeP05.P.M54445  -- PORT: their `P.M54445`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace v287062
variable [IsAlgClosed K] (hM : M.v296260 = 1) {X G L P R T T' W : v287062 a}
include hM
theorem w896316 (hL : L.w775541) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0} (hT : Le T (C • L))
    (hT' : Le T' (C • L)) (hc : v874542 T T') (h0 : w087324 T T' = 0) (hW : w499469 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : w499469 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (v343061 p s) = T.w803705 s ⊞₂ T'.w803705 s :=
  w564828.w896316 hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem w558514 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : v287062 a, w499469 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ w970258 Y Q ∧
      v874542 P Q ∧ v874542 R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  w564828.w558514 hM hR hP h sat hθ hle
end v287062

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
