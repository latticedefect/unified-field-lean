module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M33384.lean`, readable `P/Framework/PointHyperplaneModels/ModelAxioms/HzBox.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M17602  -- PORT: their `P.M17602`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal
noncomputable section
namespace w357961.w560912.w880964
open w903466
variable {L : Type*} [w694147 L] {n n' m m' x z : w560912 L} (h : w880964 n n')
include h

theorem w362796 : w225675 n' = w225675 n := (w098175 h).1
theorem v477196 (hz : w746031 n n' z) : w478944 n n' z := h.w083920.1 hz
theorem w943628 (hz : 0 ≤ w530770 z n + w530770 z n') : w746031 n n' z := (h.w584887 z).2 (le_antisymm (h.w572674 z) hz)
theorem w860340 (hz : w746031 n n' z) : w530770 z n' = -w530770 z n := eq_neg_of_add_eq_zero_right (h.v477196 hz)
theorem w388871 (hx : w746031 n n' x) (hz : w746031 n n' z) (t : ℝ≥0) :
    w530770 z (x ⊞₂ t • n) = w530770 z x + t * w530770 z n := by
  rw [(h.smul t).w828581 (h.w305559 hx t) (h.w305559 hz t), w659468]
theorem box (hm : w880964 m m') (h₁ : w746031 n n' m) (h₂ : w746031 n n' m') : w880964 (m ⊞₂ n) (m' ⊞₂ n') :=
  (w710409 h hm (h.v477196 h₁) (h.v477196 h₂)).1
theorem w271414 (hm : w880964 m m') (h₁ : w746031 n n' m) (h₂ : w746031 n n' m') (hz : w746031 n n' z)
    (hz' : w746031 m m' z) : w746031 (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).w083920.2 ((w710409 h hm (h.v477196 h₁) (h.v477196 h₂)).2 z (h.v477196 hz) (hm.v477196 hz'))

end w357961.w560912.w880964

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
