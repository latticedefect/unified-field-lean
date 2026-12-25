module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M51274.lean`, readable `Q/WittVectorsAndTensors/TensorValuationMetrics/AddCommMonoidEquivFinOfCardEq.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.Q.M29380  -- PORT: their `Q.M29380`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w552359
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma w557501.v376620 {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : w557501 P r F :=
  ⟨fun i => t ((Fintype.equivFinOfCardEq hr).symm i), fun _ => h _, by
    rw [hF, Equiv.sum_comp]⟩
lemma w557501.add {r s F G} (h : w557501 P r F) (h' : w557501 P s G) : w557501 P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h; obtain ⟨u, hu, rfl⟩ := h'
  exact w557501.v376620 (Sum.elim t u) (by rintro (i | i); exacts [ht i, hu i]) (by simp) (by simp)
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : w662671 K V → ℝ}

end w552359

end AlpogeP05  -- PORT: see the namespace line
