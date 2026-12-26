import Vendor.Whole.Dec26.TwinNode.SpinCorner

/-!
# Both signs are signs of permutations of three, and the same turn is even on one three and odd on the other

Tom, 2026-12-26: "we have sign flips", "Push, keep chasing".

`TwoSigns.lean`: the handedness of the universe is a sign of the whole modular group (`−1` at `S` and `T`, `1` at `ST`) and the colour's sign at `ST` is not. Here is why. A closed universe has three
faces (`ColourHole.lean`, the layers `ABC` of its stacking), and a close-packed crystal three layers, the three colours. Both signs are signs of permutations of three.

* **`hand_perm`**: permuting the three faces by `σ` multiplies the handedness `(p − q)(q − r)(r − p)` by the sign of `σ`.
* `moves_swap`, **`face_moves`**: the modular group moves the faces of the universe of the theta functions, whose differences are `H₂, H₄, H₃` over eight: `S` swaps the first and last face, `T`
  the first two. The minus signs in `H₂ ∣ S = −H₄` and the rest are the signs those swaps put on the differences.
* **`same_turn_two_perms`**: so `ST` is a three-cycle of the faces, of sign `1`, and the handedness is kept; while on the three colours of the crystal's layers the same turn `ST` is
  `c ↦ −c`, which fixes the colourless layer and exchanges the other two, a transposition of sign `−1`, and the colour and the crystal's time are reversed.

So the two signs are one kind of sign, the sign of a permutation of three, taken of two different actions of the modular group: on the universe's faces through the half-periods, where `ST`
is even, and on the crystal's colours through the turn about `ρ`, where `ST` is odd. That is why no sign of the whole group gives the second (`no_sign_on_ST`).

**Triviality check.** `hand_perm` is the alternating property of a Vandermonde product; the action of `SL(2, ℤ)` on the three half-periods through `SL(2, ℤ/2) ≅ S₃` is classical. New is putting
the two actions of one turn side by side in the tree's terms.

What is not here: a map from the universe's faces to the crystal's layers under which the two actions would be one, which the naming `ABC` suggests and no theorem gives.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.AbcStacking SPPort Equiv
open scoped MatrixGroups ModularForm

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq

/-- The handedness of three faces given as a function. -/
def handF (c : Fin 3 → ℝ) : ℝ := hand (c 0) (c 1) (c 2)

theorem handF_swap (c : Fin 3 → ℝ) {x y : Fin 3} (h : x ≠ y) : handF (c ∘ swap x y) = -handF c := by
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl h | (simp [handF, hand, swap_apply_def]; ring)

/-- **The handedness is the sign of the permutation of the faces**: permuting the three faces of a universe by `σ` multiplies its handedness by the sign of `σ`. -/
theorem hand_perm (σ : Perm (Fin 3)) (c : Fin 3 → ℝ) : handF (c ∘ σ) = (Perm.sign σ : ℤ) * handF c := by
  induction σ using Perm.swap_induction_on generalizing c with
  | one => simp
  | swap_mul f x y hxy ih =>
    have e : c ∘ ⇑(swap x y * f) = (c ∘ swap x y) ∘ f := rfl
    rw [e, ih, handF_swap c hxy, Perm.sign_mul, Perm.sign_swap hxy]
    push_cast
    ring

/-- **How `S` and `T` move the three theta functions**, the differences of the faces (`th0 − th1 = H₂/8`, `th1 − th2 = H₄/8`, `th0 − th2 = H₃/8`,
`RH.HalphenFlow.theta_invariants`). -/
theorem moves_swap : (H₂ ∣[(2 : ℤ)] ModularGroup.S) = -H₄ ∧ (H₃ ∣[(2 : ℤ)] ModularGroup.S) = -H₃ ∧ (H₄ ∣[(2 : ℤ)] ModularGroup.S) = -H₂ ∧
    (H₂ ∣[(2 : ℤ)] ModularGroup.T) = -H₂ ∧ (H₃ ∣[(2 : ℤ)] ModularGroup.T) = H₄ ∧ (H₄ ∣[(2 : ℤ)] ModularGroup.T) = H₃ :=
  ⟨H₂_S_action, H₃_S_action, H₄_S_action, H₂_T_action, H₃_T_action, H₄_T_action⟩

/-- **They are the swaps of two faces.** Swapping the first and last face sends the differences `(c₀ − c₁, c₁ − c₂, c₀ − c₂)` to `(−(c₁ − c₂), −(c₀ − c₁), −(c₀ − c₂))`,
as `S` sends `(H₂, H₄, H₃)` to `(−H₄, −H₂, −H₃)`; swapping the first two sends them to `(−(c₀ − c₁), c₀ − c₂, c₁ − c₂)`, as `T` sends them to `(−H₂, H₃, H₄)`. -/
theorem face_moves (c : Fin 3 → ℝ) :
    ((c ∘ swap 0 2) 0 - (c ∘ swap 0 2) 1 = -(c 1 - c 2) ∧ (c ∘ swap 0 2) 1 - (c ∘ swap 0 2) 2 = -(c 0 - c 1) ∧
      (c ∘ swap 0 2) 0 - (c ∘ swap 0 2) 2 = -(c 0 - c 2)) ∧
    ((c ∘ swap 0 1) 0 - (c ∘ swap 0 1) 1 = -(c 0 - c 1) ∧ (c ∘ swap 0 1) 1 - (c ∘ swap 0 1) 2 = c 0 - c 2 ∧
      (c ∘ swap 0 1) 0 - (c ∘ swap 0 1) 2 = c 1 - c 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [swap_apply_def]

/-- **The same turn, two permutations.** On the three faces `S` and `T` are the swaps `(0 2)` and `(0 1)`, so `ST` is a three-cycle, of sign `1`: the handedness is kept.
On the three colours of the crystal's layers the turn `ST` is `c ↦ −c`, a transposition, of sign `−1`: colour and time are reversed. -/
theorem same_turn_two_perms :
    Perm.sign (swap (0 : Fin 3) 2) = -1 ∧ Perm.sign (swap (0 : Fin 3) 1) = -1 ∧ Perm.sign (swap (0 : Fin 3) 2 * swap 0 1) = 1 ∧
      (swap (0 : Fin 3) 2 * swap 0 1) ^ 3 = 1 ∧ Perm.sign (Equiv.neg (ZMod 3)) = -1 ∧ (Equiv.neg (ZMod 3)) ^ 2 = 1 := by
  decide

end RH.TwinNode

#print axioms RH.TwinNode.handF_swap
#print axioms RH.TwinNode.hand_perm
#print axioms RH.TwinNode.moves_swap
#print axioms RH.TwinNode.face_moves
#print axioms RH.TwinNode.same_turn_two_perms
