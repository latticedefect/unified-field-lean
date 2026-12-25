module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M16380.lean`, readable `P/Framework/DyadicCycleBound/EqualityGadgets/NormLeSingle.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M50631  -- PORT: their `P.M50631`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section

lemma w618889 {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : w654877) : w225675 D' w ≤ w225675 D w := by
  unfold w225675 Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma w279396.v034485 {D D' i : ℕ} {p : w049791} {I : Prop} {g : w599270 → w654877} (H : w279396 D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    w279396 D' i p I g := ⟨H.f670928, H.sum, H.small, H.pole, H.div, fun s => (w618889 h0 h _).trans (H.norm s)⟩

end
end w357961.v810778

end AlpogeP05  -- PORT: see the namespace line
