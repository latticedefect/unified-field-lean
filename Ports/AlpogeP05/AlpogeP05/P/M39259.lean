module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M39259.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/FinrankBoundEqMatrix.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M66584  -- PORT: their `P.M66584`
public import AlpogeP05.P.M20991  -- PORT: their `P.M20991`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem w406785 (T : Icc b a) (U : L) : val (T ⊓ w255355 b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := w919496.w391512 b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem w519634 (T : Icc b a) (x : w560912 L) : w530770 (v777704 T) (v163401 b a x) = w530770 (v777704 T.1) x - w530770 (v777704 b) x := by
  simp only [w881173]
  rw [← integral_sub (w164374 _ x) (w164374 _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := w406785 T (x.step c)
  have h' := w694147.w044361 T
  dsimp only
  rw [show (v163401 b a x).step c = w255355 b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem w382896 (x : w560912 L) : (v163401 b a x).v463997 = w530770 (v777704 a) x - w530770 (v777704 b) x := by
  rw [← w259590, w519634]
  rfl

variable {x x' : w560912 L}

end Icc

end w357961.w560912.w047084

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
