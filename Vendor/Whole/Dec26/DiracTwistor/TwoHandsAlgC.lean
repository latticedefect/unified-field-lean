import Vendor.Whole.Dec26.DiracTwistor.TwoHandsTable

/-!
# The curvature of the hole with two hands, the other three planes

Identities between the tables of `TwoHandsTable.lean`, entry by entry.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

variable {M N α r x S D v p : ℝ}

/-- The curvature in the plane `(0, 3)` of the coordinates. -/
theorem plane03 (R : TRel M N α r x S D v p) : tdw M N α r x S D v p 0 3 - tdw M N α r x S D v p 3 0 + (tw M N α r x S D v p 0 * tw M N α r x S D v p 3 - tw M N α r x S D v p 3 * tw M N α r x S D v p 0) =
    (-S) • handF (S / D) (S / v) (v / S) (D / S) (tU M N r p / S ^ 3) (tT M N r p / S ^ 3) 2 3 := by
  ext a b
  revert a b
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [tw, tw0, tw1, tw2, tw3, tdw, tw0r, tw0x, tw1r, tw1x, tw2r, tw2x, tw3r, tw3x, handF, tU, tT, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] <;> entries <;> tfin R

/-- The curvature in the plane `(1, 3)` of the coordinates. -/
theorem plane13 (R : TRel M N α r x S D v p) : tdw M N α r x S D v p 1 3 - tdw M N α r x S D v p 3 1 + (tw M N α r x S D v p 1 * tw M N α r x S D v p 3 - tw M N α r x S D v p 3 * tw M N α r x S D v p 1) =
    (r ^ 2 - α ^ 2 - N ^ 2) • handF (S / D) (S / v) (v / S) (D / S) (tU M N r p / S ^ 3) (tT M N r p / S ^ 3) 0 2 + (2 * N * x - α * v) • handF (S / D) (S / v) (v / S) (D / S) (tU M N r p / S ^ 3) (tT M N r p / S ^ 3) 0 3 := by
  ext a b
  revert a b
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [tw, tw0, tw1, tw2, tw3, tdw, tw0r, tw0x, tw1r, tw1x, tw2r, tw2x, tw3r, tw3x, handF, tU, tT, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] <;> entries <;> tfin R

/-- The curvature in the plane `(2, 3)` of the coordinates. -/
theorem plane23 (R : TRel M N α r x S D v p) : tdw M N α r x S D v p 2 3 - tdw M N α r x S D v p 3 2 + (tw M N α r x S D v p 2 * tw M N α r x S D v p 3 - tw M N α r x S D v p 3 * tw M N α r x S D v p 2) =
    (r ^ 2 - α ^ 2 - N ^ 2) • handF (S / D) (S / v) (v / S) (D / S) (tU M N r p / S ^ 3) (tT M N r p / S ^ 3) 1 2 + (2 * N * x - α * v) • handF (S / D) (S / v) (v / S) (D / S) (tU M N r p / S ^ 3) (tT M N r p / S ^ 3) 1 3 := by
  ext a b
  revert a b
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [tw, tw0, tw1, tw2, tw3, tdw, tw0r, tw0x, tw1r, tw1x, tw2r, tw2x, tw3r, tw3x, handF, tU, tT, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] <;> entries <;> tfin R

end RH.DiracTwistor
