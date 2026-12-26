import Vendor.Whole.Dec26.TwinNode.TwoSigns

/-!
# At the square corner the turn keeps the spin; at the round corner it twists the colour

Tom, 2026-12-26: "Push, keep chasing".

`CornerWave.lean`: the mass of the holes is the heat of the square lattice, the lattice at the corner `i` of the billiard table, and the colour of the crystal that of the hexagonal one,
at the corner `ρ`. `SpinPrime.lean`: the spin is the charge of the prime two, the colour that of three. `TwoSigns.lean`: the turn of the hexagonal layer is `ST`, which fixes `ρ`, and it
takes each colour to its anticolour. Here is the other corner.

* `sturn_is_S`: the quarter turn of the square lattice, `(m, n) ↦ (−n, m)`, is `S`, the element of the modular group that fixes `i`; `sturn_four`: it has order four; `sturn_length`:
  it keeps `m² + n²`.
* **`spin_sturn`**, `spin_turns`: it keeps the class of a point modulo `1 + i`, `m + n` mod two, the charge of the prime two: at every number of quarter turns.
* **`two_corners`**: so no node of the square lattice twists the spin, while every node of the hexagonal layer with an odd number of sectors twists the colour. The reason is one line:
  `−1 = 1` modulo two and not modulo three. The prime two has no anticharge; the prime three has colour and anticolour (`RH.SpinPrime.one_kind_iff`).

**Triviality check.** Elementary. The content is the contrast: of the two primes with one kind of charge, the one at the round corner can be twisted by a defect and the one at the square
corner cannot.

What is not here: the faces round a vertex. A checkerboard of squares round a vertex, like the three colours of triangles, needs an even number of them (`node_colours_iff`,
`edge_colours_iff` are the same parity at both corners); the contrast is in the points, not the faces.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.ColourStack RH.EisensteinCount RH.TwistedNode ModularGroup Matrix
open scoped MatrixGroups

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq

/-- The quarter turn of the square lattice. -/
def sturn (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

/-- **The quarter turn is `S`**, the element of the modular group that fixes the corner `i`. -/
theorem sturn_is_S (v : ℤ × ℤ) : sturn v = (((S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![v.1, v.2] 0,
    ((S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![v.1, v.2] 1) := by
  rw [coe_S]
  simp [sturn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The class of a point of the square lattice modulo `1 + i`: its spin, the charge of the prime two. -/
def spinClass (v : ℤ × ℤ) : ZMod 2 := ((v.1 + v.2 : ℤ) : ZMod 2)

/-- **The quarter turn keeps the spin.** -/
theorem spin_sturn (v : ℤ × ℤ) : spinClass (sturn v) = spinClass v := by
  unfold spinClass sturn
  push_cast
  have h : (2 : ZMod 2) = 0 := by decide
  linear_combination (-(v.2 : ZMod 2)) * h

theorem spin_turns (k : ℕ) (v : ℤ × ℤ) : spinClass (sturn^[k] v) = spinClass v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', spin_sturn, ih]

theorem sturn_four (v : ℤ × ℤ) : sturn^[4] v = v := by
  simp [Function.iterate_succ_apply', sturn]

/-- It keeps the length `m² + n²`, the form of the mass (`RH.CornerWave.mass_at_flat`). -/
theorem sturn_length (v : ℤ × ℤ) : (sturn v).1 ^ 2 + (sturn v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [sturn]
  ring

/-- **The two corners.** At the square corner `i` the turn `S` keeps the spin at every number of quarter turns, so no node of the square lattice twists it; at the
round corner `ρ` the turn `ST` takes each colour to its anticolour, so every odd node twists it (`tint_turns`). The prime two has no anticharge: `−1 = 1` modulo two. -/
theorem two_corners : (∀ (k : ℕ) (v : ℤ × ℤ), spinClass (sturn^[k] v) = spinClass v) ∧
    (∀ (k : ℕ) (v : ℤ × ℤ), tint (rot^[k] v) = (-1) ^ k * tint v) ∧ (∀ a : ZMod 2, -a = a) ∧ ∃ a : ZMod 3, -a ≠ a :=
  ⟨spin_turns, tint_turns, by decide, ⟨1, by decide⟩⟩

end RH.TwinNode

#print axioms RH.TwinNode.sturn_is_S
#print axioms RH.TwinNode.spin_sturn
#print axioms RH.TwinNode.spin_turns
#print axioms RH.TwinNode.sturn_four
#print axioms RH.TwinNode.sturn_length
#print axioms RH.TwinNode.two_corners
