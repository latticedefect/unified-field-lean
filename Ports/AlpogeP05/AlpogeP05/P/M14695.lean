module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M14695.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/LeOfTendstoOfTendstoConstMul.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M98918  -- PORT: their `P.M98918`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace w357961
namespace v767560
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [v767560 X]

theorem w498186 (γ : ℝ≥0 → X) (s : ℝ≥0) : w496661 fun n => w333742 γ n s := by
  intro x y t ht
  have cn := w773463 x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [w333742, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem w375085.w472059 (h : w375085 γ c) : w496661 (w427330 γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.w071807 x).const_mul _).add ((h.w071807 y).const_mul _))
    (h.w071807 _) fun s => w498186 γ s x y t ht

end v767560
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
