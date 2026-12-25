import Mathlib

/-!
# Rank 8: the statement where the theta side and the root side meet

"`E8` is the only even unimodular lattice of rank 8" (Mordell) is used as data in the tree (`RH.GluedGenus.rank8`,
`Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean`, `Vendor/Whole/Dec15/GlobalShtuka/GlobalShtuka.lean`: "here it is
data"), and `IsGenusOfLattices` is marked open at rank 8 for that reason. The proof has the two halves of Witt's
classification at rank 16 (`Vendor/Whole/Dec24/WittSixteen/RootData.lean`), and this file is the one statement both
import:

* the theta side: the theta series of an even unimodular lattice of rank 8 (form `½ x · y`) is a modular form of weight 4,
  hence `E₄`, so the lattice has 240 roots; its theta series with a harmonic quadratic coefficient is a cusp form of weight
  6, hence zero, which is `design` below. It ends in `RootData8 A` (rational lattices) and `RootDataR8 L` (real ones).
* the root side: a root system of rank at most 8 with 240 roots is `E8`, and the lattice is `E8`.

Plain dot product throughout: a root has `r · r = 4`, and `120 = 240 · 4 / 8`. Mathlib only.
-/

namespace RH.WittSixteen

open Matrix

/-- The roots of a lattice of `ℚ⁸` for the form `½ x · y`: its vectors with `x · x = 4`. -/
def rootsOf8 (A : AddSubgroup (Fin 8 → ℚ)) : Set (Fin 8 → ℚ) := {r | r ∈ A ∧ r ⬝ᵥ r = 4}

/-- **What the theta series says about the roots of an even unimodular lattice of rank 8**: 240 of them, with
`Σ_r (r · x)² = 120 (x · x)` for every `x`. -/
structure RootData8 (A : AddSubgroup (Fin 8 → ℚ)) : Prop where
  finite : (rootsOf8 A).Finite
  card : (rootsOf8 A).ncard = 240
  design : ∀ x : Fin 8 → ℚ, ∑ᶠ r ∈ rootsOf8 A, (r ⬝ᵥ x) ^ 2 = 120 * (x ⬝ᵥ x)

/-- The roots of a lattice of `ℝ⁸`. -/
def rootsOfR8 (L : AddSubgroup (Fin 8 → ℝ)) : Set (Fin 8 → ℝ) := {r | r ∈ L ∧ r ⬝ᵥ r = 4}

/-- The same for a lattice of `ℝ⁸`. -/
structure RootDataR8 (L : AddSubgroup (Fin 8 → ℝ)) : Prop where
  finite : (rootsOfR8 L).Finite
  card : (rootsOfR8 L).ncard = 240
  design : ∀ x : Fin 8 → ℝ, ∑ᶠ r ∈ rootsOfR8 L, (r ⬝ᵥ x) ^ 2 = 120 * (x ⬝ᵥ x)

theorem mem_rootsOf8 {A : AddSubgroup (Fin 8 → ℚ)} {r : Fin 8 → ℚ} : r ∈ rootsOf8 A ↔ r ∈ A ∧ r ⬝ᵥ r = 4 := Iff.rfl

theorem mem_rootsOfR8 {L : AddSubgroup (Fin 8 → ℝ)} {r : Fin 8 → ℝ} : r ∈ rootsOfR8 L ↔ r ∈ L ∧ r ⬝ᵥ r = 4 := Iff.rfl

end RH.WittSixteen

#print axioms RH.WittSixteen.mem_rootsOf8
#print axioms RH.WittSixteen.mem_rootsOfR8
