import Vendor.Whole.Jan01.Pauli.Vacuum

/-!
# Can the action give the vacuum's shift? Two ways it could, and what each costs

**In plain words.** `Vacuum.lean` puts a shift `s` into the vacuum's network at 167, and `s = α²` fits. Here is what chapter 10's action has to say about it. In that action light is one field with the kernel `1 − u B`, each hop costs `u = α`, and the sign of its loop is fixed because its saddle is a minimum. Gravity's factor `1/|det B|` is a field with the kernel `B`. For the light sheet to give gravity's field a shift, the two have to meet, and there are two simple ways.

* **They meet in two sheets.** Gravity's field steps over to the light sheet, which is one hop, and steps back, which is another. **`two_sheets`**: then the shift is `u² (1 − u B)⁻¹`, so `α²` to first order, with the factor `1`. The sign is that of a step with a turn, which done twice is `−1` (the flip of `RH.FlipIsJ`, `RH.HoleComplexTime.flip_swaps_horizons`); **`two_sheets_plain`**: without the turn it is the other sign.
* **Gravity's field is a change of the network's own loops.** Then light's loop gives it a shift of order `α²` and of the right sign, but it weighs each place by the inverse of its weight, and the vacuum answers with **`local_answer`** `= −53/3` and not with `−12`.

**The verdict** (numbers, 2027-01-01, not theorems). Newton's constant against the measured `6.67430(15)`: two sheets with the turn `6.67445`, `+1.0` errors; without the turn `6.66600`, `−55`; the loops `6.67651`, `+15`; one light wave exchanged with the kernel `z − B`, off by a tenth. So only the two sheets fit. But if gravity's determinant stands in the same action, it stands in the equation for `α` too, and moves `1/α` from `137.035999` to `137.034737`, which is excluded many thousand times over. It fits only if that determinant is kept out of `α`'s equation. `Twin.lean` has a way to do that exactly: a second field with the opposite sign, stepping to light in the same way.
**So `α²` is not derived.** The order and the sign have a reason in the picture of two sheets. That the picture holds, and that a step costs `α`, are put in. And since light here anticommutes while gravity's field commutes, the sheet it steps to has to be a commuting copy of light; what that costs is counted in `Twin.lean`. `Moving.lean` needs none of this: there gravity's field is a change of the network light walks on, and the shift follows.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Matrix RH.Thesis.Framework.Brandt

section sheets
variable {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) (u : ℝ)

theorem sheets_gen {u : ℝ} (h : IsUnit (1 - u • B).det) (p q : ℝ) :
    (fromBlocks B (p • 1) (q • 1) (1 - u • B)).det = (1 - u • B).det * (B - (p * q) • (1 - u • B)⁻¹).det := by
  have := invertibleOfIsUnitDet _ h
  rw [det_fromBlocks₂₂, ← invOf_eq_nonsing_inv]
  congr 2
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm q p]

variable {u}

/-- **Two sheets, a step between them with a turn.** The field with the kernel `B` steps to the light sheet, with the kernel `1 − uB`, at the cost `u` of one hop, and back. For the first sheet this is a shift by `u² (1 − uB)⁻¹`. -/
theorem two_sheets (h : IsUnit (1 - u • B).det) : (fromBlocks B (-u • 1) (u • 1) (1 - u • B)).det = (1 - u • B).det * (B + u ^ 2 • (1 - u • B)⁻¹).det := by
  rw [sheets_gen B h, show -u * u = -(u ^ 2) by ring, neg_smul, sub_neg_eq_add]

/-- Without the turn the shift has the other sign. -/
theorem two_sheets_plain (h : IsUnit (1 - u • B).det) : (fromBlocks B (u • 1) (u • 1) (1 - u • B)).det = (1 - u • B).det * (B - u ^ 2 • (1 - u • B)⁻¹).det := by
  rw [sheets_gen B h, ← pow_two]

end sheets

/-- The weights of the fifteen places at 167: one half, one third, and thirteen ones. -/
def place : Fin 15 → ℚ := ![1 / 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 / 3, 1, 1, 1]

theorem place_balance : ∀ i j, place i * (B167 i j : ℚ) = place j * (B167 j i : ℚ) := by decide +kernel

/-- **What the vacuum answers if gravity's field is a change of the loops**: each place is weighed by the inverse of its weight, and the sum is `−53/3`, not `−12`. -/
theorem local_answer : ∑ i, (vacInv i i : ℚ) / 3 / place i = -(53 / 3) ∧ ∑ i, (vacInv i i : ℚ) / 3 = -12 := by
  constructor <;> decide +kernel

end RH.Pauli

#print axioms RH.Pauli.two_sheets
#print axioms RH.Pauli.two_sheets_plain
#print axioms RH.Pauli.local_answer
