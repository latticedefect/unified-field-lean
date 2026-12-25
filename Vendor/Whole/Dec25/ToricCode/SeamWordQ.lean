import Vendor.Whole.Dec25.ToricCode.SeamWord

/-!
# Words on the faces modulo a prime, and link fields that undo them

`SeamWord.lean` has the seam of a twist by `-1` as a word modulo 2. A centre element of order `q` twists by a word with
values in `ℤ/q`, and a field of centre elements on the links changes the word on a face by the signed sum over the links
of the face, with the signs of `RH.ColourGlue.turn` (the rule of `RH.CubeGlue.faceCode`). These are the shared definitions
for `OddSheetsQ.lean` and `CentreBridge.lean`.

* `UndoesQ w z S`: on every face of `S` the signed sum of `z` over the links of the face is `w`.
* `planeSeamQ r a b u`: the value `u` on the faces of the pair `r` at the place `(a, b)` of its two directions, `0`
  elsewhere. `planeSeamQ_one_two`: for `q = 2` and `u = 1` it is `planeSeam`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue

variable {L : ℕ} [NeZero L] {q : ℕ}

/-- The field `z` on the links undoes the word `w` modulo `q` on the set `S`. -/
def UndoesQ (w : Face L → ZMod q) (z : Link L → ZMod q) (S : Finset (Face L)) : Prop :=
  ∀ p ∈ S, ∑ l, ((RH.ColourGlue.turn p l : ℤ) : ZMod q) * z l = w p

/-- The word with the value `u` on the seam of the pair `r` at the place `(a, b)`. -/
def planeSeamQ (r : Pair) (a b : ZMod L) (u : ZMod q) : Face L → ZMod q := fun p =>
  if p.2 = r ∧ p.1 r.1.1 = a ∧ p.1 r.1.2 = b then u else 0

/-- Modulo 2 with the value `1` it is the seam of `SeamWord.lean`. -/
theorem planeSeamQ_one_two (r : Pair) (a b : ZMod L) : planeSeamQ (q := 2) r a b 1 = planeSeam r a b := rfl

/-- Modulo 2 the signed sum is the sum over the links the face meets. -/
theorem undoesQ_two_iff (w : Face L → ZMod 2) (z : Link L → ZMod 2) (S : Finset (Face L)) :
    UndoesQ w z S ↔ UndoesW w z S := by
  simp only [UndoesQ, UndoesW, turn_cast_eq_meets]

end RH.ToricCode
