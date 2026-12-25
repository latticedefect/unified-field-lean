import Mathlib

/-!
# Witt's classification in rank 16: the statement where the theta side and the root side meet

`RH.D16Rung.WittRank16` (`Vendor/Whole/Dec24/D16Rung/Reciprocity.lean`): every even unimodular lattice of `ℚ¹⁶` (form
`½ x · y`, so `x · y ∈ 2ℤ`, `x · x ∈ 4ℤ`) is isometric to `E8 ⊕ E8` or to `D16⁺`. The proof has two halves, written by two
jobs, and this file is the one statement both import, so neither writes in the other's files:

* the theta side (`Vendor/Whole/Dec24/WittSixteen/`): the theta series of such a lattice is a modular form of weight 8,
  hence `E₄²`, so the lattice has 480 roots; and the theta series with a harmonic quadratic coefficient is a cusp form of
  weight 10, hence zero, which is the identity `design` below. It ends in `GoodLat A → RootData A`.
* the root side (`Vendor/Whole/Dec24/WittRoots/`): from `RootData A` the roots are those of `E8 + E8` or of `D16`, and the
  lattice is `E8 ⊕ E8` or `D16⁺`. It ends in `GoodLat A → RootData A → IsIsom A (latA H2) ∨ IsIsom A (latA d16Gen)`.

The file needs Mathlib only, so it does not move when the lattice files do.
-/

namespace RH.WittSixteen

open Matrix

/-- The roots of a lattice of `ℚ¹⁶` for the form `½ x · y`: its vectors with `x · x = 4`. -/
def rootsOf (A : AddSubgroup (Fin 16 → ℚ)) : Set (Fin 16 → ℚ) := {r | r ∈ A ∧ r ⬝ᵥ r = 4}

/-- **What the theta series says about the roots of an even unimodular lattice of rank 16.** There are 480 of them, and
they satisfy `Σ_r (r · x)² = 120 (x · x)` for every `x` (in the form `½ x · y`: `Σ_r ⟨r, x⟩² = 60 ⟨x, x⟩`, the number
`2 · 480 / 16`). -/
structure RootData (A : AddSubgroup (Fin 16 → ℚ)) : Prop where
  finite : (rootsOf A).Finite
  card : (rootsOf A).ncard = 480
  design : ∀ x : Fin 16 → ℚ, ∑ᶠ r ∈ rootsOf A, (r ⬝ᵥ x) ^ 2 = 120 * (x ⬝ᵥ x)

theorem mem_rootsOf {A : AddSubgroup (Fin 16 → ℚ)} {r : Fin 16 → ℚ} : r ∈ rootsOf A ↔ r ∈ A ∧ r ⬝ᵥ r = 4 := Iff.rfl

/-- The roots come in pairs `± r`. -/
theorem neg_mem_rootsOf {A : AddSubgroup (Fin 16 → ℚ)} {r : Fin 16 → ℚ} (h : r ∈ rootsOf A) : -r ∈ rootsOf A :=
  ⟨A.neg_mem h.1, by rw [neg_dotProduct_neg]; exact h.2⟩

end RH.WittSixteen

#print axioms RH.WittSixteen.neg_mem_rootsOf
