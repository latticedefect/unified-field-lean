module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M86212.lean`, readable `P/Framework/TensorValuations/DyadicCycleApproximation/FinCases.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M95262  -- PORT: their `P.M95262`
public import AlpogeP05.P.M13128  -- PORT: their `P.M13128`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset

namespace w357961.v816579.v179275
open v810778

private theorem w734935 {β : Fin 4 → Type} [∀ e, Fintype (β e)] (f : β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y : ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ e, β e) ≃ β 0 × β 1 × β 2 × β 3 :=
    { toFun := fun y => (y 0, y 1, y 2, y 3)
      invFun := fun w => Fin.cons w.1 (Fin.cons w.2.1 (Fin.cons w.2.2.1 (Fin.cons w.2.2.2 finZeroElim)))
      left_inv := fun y => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem w518273 {X : Type} {p q : ℕ} (T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ q) → SignType) :
    w262327 (w651222 := fun _ => X) v992182 ![p, p, q, q] (v606587 T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v), fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp only [Fin.prod_univ_four]
    exact (w734935 (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun i i' k k' =>
      (T 0 (x 0) i k : ℤ) * T 1 (x 1) i k' * T 2 (x 2) i' k' * T 3 (x 3) i' k).symm

end w357961.v816579.v179275

end AlpogeP05  -- PORT: see the namespace line
