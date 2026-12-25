import Vendor.Whole.Dec24.CentreFlux.FluxDuality
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.SignFlip

/-!
# The seam of the twist as a word of the lattice code

`RH.CentreFlux.seamZ` is the partition function of the 4D Wilson lattice with the faces of one seam multiplied by a
central element. Modulo 2 the seam is a word on the faces, `seamWord`, and link signs can undo it on a set of faces
(`Undoes`). These are the shared definitions for the bound on the twist in `Vendor.Whole.Dec25.ToricCode.TwistDeletion`,
`OddSheets` and `TwistArea`.

* `seamWord L`: `1` on the faces in the directions `0, 1` at the sites with `x 0 + 1 = 0` and `x 1 = 0`, the faces
  that `RH.CentreFlux.seamSig` multiplies. `seamQ_eq_sum`: the seam flux `RH.CentreFlux.seamQ` of a word is its sum
  against `seamWord`.
* `Undoes z S`: for every face of `S` the signs `z` on its four links add up to the seam's value there.
* `LinkAdj`: two faces share a link. `ind A`: the word that is `1` on the faces of `A`.
* `mem_faceCode_two_iff`: modulo 2 the rule of `RH.CubeGlue.faceCode` at a link is that the word sums to zero over the
  faces that meet the link (`turn_cast_eq_meets`, the step inside `RH.CubeGlue.flux_codeword`).
* For every plane and place: `planeSeam q a b` is the seam of the pair `q` at the place `(a, b)` of its two directions
  (`seamWord_eq_planeSeam`: the seam above is the one of the pair `(0, 1)` at `(-1, 0)`), `UndoesW w` is `Undoes` for a
  word `w`, and `wordZ w β` is the partition function with the faces of `w` multiplied by `-1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue

variable {L : ℕ} [NeZero L]

/-- The seam modulo 2: `1` on the faces in the directions `0, 1` at the sites with `x 0 + 1 = 0` and `x 1 = 0`. -/
def seamWord (L : ℕ) [NeZero L] : Face L → ZMod 2 := fun p =>
  if p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 + 1 = 0 ∧ p.1 1 = 0 then 1 else 0

/-- The signs `z` on the links undo the seam on the set `S`: on every face of `S` the signs of its links add up to the
seam's value. -/
def Undoes (z : Link L → ZMod 2) (S : Finset (Face L)) : Prop :=
  ∀ p ∈ S, ∑ l, (meets p l : ZMod 2) * z l = seamWord L p

/-- Two faces share a link. -/
def LinkAdj (p p' : Face L) : Prop := ∃ l : Link L, meets p l ≠ 0 ∧ meets p' l ≠ 0

/-- The word that is `1` on the faces of `A` and `0` elsewhere. -/
def ind (A : Finset (Face L)) : Face L → ZMod 2 := fun p => if p ∈ A then 1 else 0

/-- The seam flux of a word is its sum against the seam. -/
theorem seamQ_eq_sum (c : Face L → ZMod 2) :
    RH.CentreFlux.seamQ (⟨(0, 1), by decide⟩ : Pair) c = ∑ p, seamWord L p * c p := by
  rw [RH.CentreFlux.seamQ_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (⟨(0, 1), by decide⟩ : Pair)]
  · simp [seamWord]
  · intro r _ hr
    have : ¬(r.1.1 = 0 ∧ r.1.2 = 1 ∧ x 0 + 1 = 0 ∧ x 1 = 0) := fun h => hr (Subtype.ext (Prod.ext h.1 h.2.1))
    simp [seamWord, this]
  · simp

omit [NeZero L] in
/-- Modulo 2 the way a face turns round a link is whether it meets it. -/
theorem turn_cast_eq_meets (p : Face L) (l : Link L) :
    ((RH.ColourGlue.turn p l : ℤ) : ZMod 2) = (meets p l : ZMod 2) := by
  simp only [RH.ColourGlue.turn, meets]
  push_cast
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- Modulo 2 a word is a codeword exactly when it sums to zero over the faces that meet each link. -/
theorem mem_faceCode_two_iff (c : Face L → ZMod 2) :
    c ∈ faceCode (ZMod 2) L ↔ ∀ l : Link L, ∑ p, (meets p l : ZMod 2) * c p = 0 := by
  rw [mem_faceCode]
  simp only [turn_cast_eq_meets]

/-! ## Every plane and place -/

/-- The seam of the pair `q` at the place `(a, b)` of its two directions, modulo 2: `1` on the faces of the pair `q` at
the sites with `x q.1 = a` and `x q.2 = b`. -/
def planeSeam (q : Pair) (a b : ZMod L) : Face L → ZMod 2 := fun p =>
  if p.2 = q ∧ p.1 q.1.1 = a ∧ p.1 q.1.2 = b then 1 else 0

/-- The signs `z` on the links undo the word `w` on the set `S`. -/
def UndoesW (w : Face L → ZMod 2) (z : Link L → ZMod 2) (S : Finset (Face L)) : Prop :=
  ∀ p ∈ S, ∑ l, (meets p l : ZMod 2) * z l = w p

theorem undoes_iff_undoesW (z : Link L → ZMod 2) (S : Finset (Face L)) :
    Undoes z S ↔ UndoesW (seamWord L) z S := Iff.rfl

/-- The seam of the twist is the seam of the pair `(0, 1)` at the place `(-1, 0)`. -/
theorem seamWord_eq_planeSeam : seamWord L = planeSeam (⟨(0, 1), by decide⟩ : Pair) (-1) 0 := by
  funext p
  have h1 : p.2 = (⟨(0, 1), by decide⟩ : Pair) ↔ p.2.1.1 = 0 ∧ p.2.1.2 = 1 := by
    rw [Subtype.ext_iff, Prod.ext_iff]
  simp only [seamWord, planeSeam, h1, add_eq_zero_iff_eq_neg, and_assoc]

section

open MeasureTheory YMCentre.Toy2D YMCentre.Twist.ElectricRP

/-- The partition function of the 4D `SU(2)` Wilson lattice with the faces of the word `w` multiplied by `-1`. -/
def wordZ (w : Face L → ZMod 2) (β : ℝ) : ℝ :=
  Real.exp (-β) ^ Fintype.card (Face L) * ∫ U, ∏ p, plaqWeight β (cs (w p) * hol U p) ∂latticeHaar 2 L

end

end RH.ToricCode
