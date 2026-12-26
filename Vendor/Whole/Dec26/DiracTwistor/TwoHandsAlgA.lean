import Vendor.Whole.Dec26.DiracTwistor.TwoHandsTable

/-!
# The frame of the hole with two hands: inverse, torsion, metric, and two planes

Identities between the tables of `TwoHandsTable.lean`, entry by entry.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

variable {M N α r x S D v p : ℝ}

theorem tE_inv (R : TRel M N α r x S D v p) : tE M N α r x S D v p * tEi M N α r x S D v p = 1 := by
  ext a b
  revert a b
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> rw [Matrix.mul_apply] <;> simp only [tE, tEi] <;> entries <;>
    simp only [Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne] <;> tfin R

/-- The connection has no torsion. -/
theorem t_torsion (R : TRel M N α r x S D v p) : ∀ a i j : Fin 4, (tdE M N α r x S D v p i + tw M N α r x S D v p i * tE M N α r x S D v p) a j = (tdE M N α r x S D v p j + tw M N α r x S D v p j * tE M N α r x S D v p) a i := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> first
    | rfl
    | (simp only [tE, tdE, tw, tw0, tw1, tw2, tw3, Matrix.add_apply, Matrix.mul_apply] <;> entries <;> tfin R)

/-- The connection keeps the metric of the frame. -/
theorem t_keeps (R : TRel M N α r x S D v p) : ∀ i : Fin 4, tdD M N α r x S D v p i = (tw M N α r x S D v p i)ᵀ * tD M N α r x S D v p + tD M N α r x S D v p * tw M N α r x S D v p i := by
  intro i
  ext a b
  revert i a b
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [tD, tdD, tw, tw0, tw1, tw2, tw3, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] <;> entries <;> tfin R

end RH.DiracTwistor
