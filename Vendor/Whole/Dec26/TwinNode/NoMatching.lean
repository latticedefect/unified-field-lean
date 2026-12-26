import Vendor.Whole.Dec26.TwinNode.ThreePerms

/-!
# No matching of the universe's faces with the crystal's colours makes the turn one

Tom, 2026-12-26: "related", "we have sign flips", "Push, keep chasing".

`ThreePerms.lean` left one thing open: a map from the three faces of the universe to the three colours of the crystal's layers under which the two actions of the turn `ST` would be one,
as the shared name `ABC` suggests. There is none.

* **`no_matching`**: for every bijection `f` of the faces with the colours there is a face `i` with `f (ST · i) ≠ −f i`. A matching would make the three-cycle `ST` of the faces conjugate to the
  transposition `c ↦ −c` of the colours, and conjugate permutations have one sign.
* **`no_matching_powers`**: the same for every power of `ST`: on the faces they are three-cycles or the identity, never the transposition the odd powers are on the colours.

So the universe's `ABC` and the crystal's `ABC` share a name and a number (`ColourHole.lean`: the stacking peak of the universe is the sum over four coloured crystals) but not this turn: the
handedness of the faces and the colours of the layers are moved by the modular group in two ways that no relabelling makes one.

**Triviality check.** One line of permutation theory. The content is that it decides the question the earlier files left.

What is not here: other actions of the modular group on the colours, or other sets of three on the side of the universe, under which a matching might exist.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open Equiv (Perm)

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq

/-- **No matching of the universe's three faces with the crystal's three colours carries the one action of `ST` to the other**: a three-cycle is not
conjugate to a transposition. -/
theorem no_matching (f : Fin 3 ≃ ZMod 3) : ¬∀ i, f ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Perm (Fin 3)) i) = -f i := by
  intro h
  have e : (f.trans (Equiv.neg (ZMod 3))).trans f.symm = (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Perm (Fin 3)) := by
    ext i
    simp only [Equiv.trans_apply, Equiv.neg_apply]
    rw [← h i, Equiv.symm_apply_apply]
  have k := Perm.sign_trans_trans_symm (Equiv.neg (ZMod 3)) f
  rw [e] at k
  have k1 := same_turn_two_perms.2.2.1
  have k2 := same_turn_two_perms.2.2.2.2.1
  rw [k1, k2] at k
  exact absurd k (by decide)

/-- **Nor any power of the turn**: every power of `ST` is a three-cycle or the identity on the faces, never a transposition, so none of them is carried to
`c ↦ −c` on the colours, which is what the odd powers of `ST` are there. -/
theorem no_matching_powers (f : Fin 3 ≃ ZMod 3) (k : ℕ) : ¬∀ i, f (((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Perm (Fin 3)) ^ k) i) = -f i := by
  intro h
  have e : (f.trans (Equiv.neg (ZMod 3))).trans f.symm = (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Perm (Fin 3)) ^ k := by
    ext i
    simp only [Equiv.trans_apply, Equiv.neg_apply]
    rw [← h i, Equiv.symm_apply_apply]
  have s := Perm.sign_trans_trans_symm (Equiv.neg (ZMod 3)) f
  rw [e, map_pow, same_turn_two_perms.2.2.1, one_pow, same_turn_two_perms.2.2.2.2.1] at s
  exact absurd s (by decide)

end RH.TwinNode

#print axioms RH.TwinNode.no_matching
#print axioms RH.TwinNode.no_matching_powers
