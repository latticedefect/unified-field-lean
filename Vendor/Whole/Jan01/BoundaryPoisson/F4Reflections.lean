import Vendor.Whole.Dec30.ThesisCh8.F4
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic

/-!
# The Weyl group of `F₄` permutes `8_v`, `8_s`, `8_c`: long reflections fix them, short ones swap two

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XXVI.A ("Multiplicity weights for
exceptional groups and transfer to split `F₄`"), Theorem 1.1 and its proof, and the guide, §5.4. There the ordinary weight
`h` of a regular root-integral elliptic Weil action of type `F₄` is one. The proof: the image normalises a maximal torus.
In the `26` the weights are the 24 short roots and `0` twice, so the torus-fixed space is a plane. The normaliser acts on
that plane through the finite Weyl group, and a nondegenerate invariant plane with finite action forces the coefficient
to be one. The guide's formula `n = N − R + Rh` then gives `h = 1 ⇔ n = N` when `R > 0`.

**Used by name.** The tree's `F₄` in doubled quaternion coordinates (`Vendor/Whole/Dec30/ThesisCh8/F4.lean`):
`RH.ThesisCh8.hurw` (24 short roots, the Hurwitz units), `d4` (24 long roots), `q8`, `spinE`, `spinO` (the short roots as
the three `Q₈`-cosets `8_v`, `8_s`, `8_c` of `2T`, `short_triplet`), `dot4`, `nrm`, `f4_triality`.

**What is proved here** (kernel-checked finite statements on the 48 roots):
* **`long_fix`**: the reflection in every long root maps each of `8_v`, `8_s`, `8_c` onto itself.
* **`short_swap`**: the reflection in a short root in one coset fixes that coset and exchanges the other two. So the
  reflections generate the map `W(F₄) → S₃` onto the permutations of `{8_v, 8_s, 8_c}`, with `W(D₄)` in the kernel. With
  `f4_triality` (a 3-cycle by `ω`), the whole `S₃` occurs.
* **`weight_one_iff`**: `N − R + Rh = N ↔ h = 1` for `R ≠ 0`, in any field (the guide's pinned multiplicity).

**What it teaches.** The finite group through which XXVI.A's normaliser acts on the zero-weight plane of the `26` is
`S₃ = W(F₄)/W(D₄)`: the permutations of the three eights. In the Albert algebra's `26 = 2 + 8 + 8 + 8` it permutes the
three octonion entries and acts on the two trace-free diagonal entries, the plane, as the reflection representation of
`S₃`. The tree reads the three eights as colour and triality (`f4_triality`). So XXVI.A's finite action is the tree's
triality, with reflections added.

**What is not proved here.** The `26` itself as a representation, the action on its zero-weight plane, `|W(F₄)| = 1152`,
and XXVI.A's theorem. Only the action of reflections on the three cosets of short roots is checked.
-/

set_option autoImplicit false

namespace RH.BoundaryPoisson

open Finset RH.ThesisCh8

/-- The reflection in `b`, in the tree's doubled coordinates (as in `f4_root_system`). -/
def refl (b a : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => a i - (2 * dot4 a b / nrm b) * b i

/-- **Long reflections fix each of `8_v`, `8_s`, `8_c`.** -/
theorem long_fix : ∀ b ∈ d4, q8.image (refl b) = q8 ∧ spinE.image (refl b) = spinE ∧ spinO.image (refl b) = spinO := by
  decide +kernel

/-- **A short reflection fixes its own coset and exchanges the other two.** -/
theorem short_swap :
    (∀ b ∈ q8, q8.image (refl b) = q8 ∧ spinE.image (refl b) = spinO ∧ spinO.image (refl b) = spinE) ∧
    (∀ b ∈ spinE, spinE.image (refl b) = spinE ∧ q8.image (refl b) = spinO ∧ spinO.image (refl b) = q8) ∧
    (∀ b ∈ spinO, spinO.image (refl b) = spinO ∧ q8.image (refl b) = spinE ∧ spinE.image (refl b) = q8) := by
  decide +kernel

/-- **The pinned multiplicity `n = N − R + Rh` equals `N` exactly when the weight is one** (`R ≠ 0`). -/
theorem weight_one_iff {K : Type*} [Field K] {N R h : K} (hR : R ≠ 0) : N - R + R * h = N ↔ h = 1 := by
  constructor
  · intro e
    have : R * (h - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hR
    · exact sub_eq_zero.1 h1
  · rintro rfl; rw [mul_one, sub_add_cancel]

end RH.BoundaryPoisson

#print axioms RH.BoundaryPoisson.long_fix
#print axioms RH.BoundaryPoisson.short_swap
#print axioms RH.BoundaryPoisson.weight_one_iff
