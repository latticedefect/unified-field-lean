import Mathlib

/-!
# Shadows of the cubic lattices along their diagonal: colour, Penrose's index, and the sign flip

Tom, 2026-12-26: "all of them but Pascal's, shadows", "yeah reflection a lot of penrose stuff is related to this", "we have sign flips".

The hexagonal layer is the shadow of the cubic crystal along `(111)`, its time axis (`ColourStack.lean`); Penrose's tilings are the shadow of the cubic lattice of five dimensions along
`(1, 1, 1, 1, 1)` (N. G. de Bruijn, 1981). Here is the rule for every dimension. A point `x` of `ℤⁿ⁺¹` has the shadow `shadow x`, its differences, and the time `time x = Σ xᵢ`.

* **`same_shadow_iff`**: two points cast the same shadow exactly when one is the other moved along the diagonal.
* **`times_over_shadow`**: over each shadow the times are one class modulo `n + 1`, and every time of that class is there. At three coordinates the class is the crystal's colour (read
  through `height = time/2`, `RH.TwinNode.over_iff_tint`); at five it is de Bruijn's index of the pentagrid.
* **`mirror_shadow`**: the mirror `x ↦ −x` reverses the shadow and the time, so it takes the class `c` to `−c`: the twin. `turn_time`: a turn of the coordinates, the five-fold turn of the
  pentagrid or the three-fold turn of the crystal, keeps the time.
* `five_classes`, `three_classes`: the mirror keeps only the class `0`. At five coordinates it exchanges the classes `1, 4` and `2, 3`; at three, colour and anticolour.

**The sign flips.** One sign runs through this thread, each proved where it is named: a sector of the layer takes a colour to its anticolour (`RH.TwistedNode.tint_rot`); a five-fold node
takes the crystal to its time reversal (`five_is_twin`) and light to light going back in time (`light_into_mass`); the mirror here takes the class `c` to `−c`; Penrose's spin network
at `d = φ` changes sign after five steps (`RH.PenroseTiles.loop_golden_period`) and at his `d = −2` at every step (`loop_penrose`); the handedness of the universe changes sign under `S`
and under `T` and is kept by `ST` (`RH.AbcStacking.hand_flips_S`, `hand_flips_T`, `hand_kept_ST`). That they are one sign is a reading; no theorem here maps one to another.

**Triviality check.** All of it is elementary: the differences fix a point up to the diagonal, and the diagonal adds `n + 1` to the time. De Bruijn's index is classical. New in the tree are the
statement for every dimension and its reading beside the crystal's colours.

What is not here: a Penrose tiling as a set of tiles, its window, or its vertices' indices `1` to `4`; and the face-centred parity of `ColourStack.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

variable {n : ℕ}

/-- The shadow of a point of `ℤⁿ⁺¹` along the diagonal: its differences. -/
def shadow (x : Fin (n + 1) → ℤ) : Fin n → ℤ := fun i => x i.castSucc - x i.succ

/-- Its time along the diagonal. -/
def time (x : Fin (n + 1) → ℤ) : ℤ := ∑ i, x i

/-- **Two points cast the same shadow exactly when one is the other moved along the diagonal.** -/
theorem same_shadow_iff {x y : Fin (n + 1) → ℤ} : shadow x = shadow y ↔ ∃ t : ℤ, y = x + fun _ => t := by
  constructor
  · intro h
    refine ⟨y 0 - x 0, funext fun i => ?_⟩
    have k : ∀ i : Fin (n + 1), y i - x i = y 0 - x 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have e := congrFun h i
        unfold shadow at e
        rw [← ih]
        linarith
    simp only [Pi.add_apply]
    linarith [k i]
  · rintro ⟨t, rfl⟩
    funext i
    simp [shadow]

theorem time_shift (x : Fin (n + 1) → ℤ) (t : ℤ) : time (x + fun _ => t) = time x + (n + 1) * t := by
  simp [time, Finset.sum_add_distrib]

/-- **Over each shadow the times are one class modulo `n + 1`**, and every time of that class is there. -/
theorem times_over_shadow (x : Fin (n + 1) → ℤ) (T : ℤ) :
    (∃ y, shadow y = shadow x ∧ time y = T) ↔ (T : ZMod (n + 1)) = time x := by
  constructor
  · rintro ⟨y, hs, rfl⟩
    obtain ⟨t, rfl⟩ := same_shadow_iff.1 hs.symm
    rw [time_shift]
    push_cast
    rw [show ((n : ZMod (n + 1)) + 1) = 0 by exact_mod_cast ZMod.natCast_self (n + 1), zero_mul, add_zero]
  · intro h
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (time x) T (n + 1)).1 h.symm
    refine ⟨x + fun _ => t, same_shadow_iff.2 ⟨t, rfl⟩ |>.symm, ?_⟩
    rw [time_shift]
    push_cast at ht
    linarith

/-- **The mirror `x ↦ −x` is the twin**: it reverses the shadow and the time, so it takes the class `c` to `−c`. -/
theorem mirror_shadow (x : Fin (n + 1) → ℤ) : shadow (-x) = -shadow x ∧ time (-x) = -time x := by
  constructor
  · funext i
    simp [shadow]
    ring
  · simp [time]

/-- **A turn of the coordinates keeps the time**: the five-fold turn of Penrose's pentagrid and the three-fold turn of the crystal. -/
theorem turn_time (x : Fin (n + 1) → ℤ) : time (x ∘ finRotate (n + 1)) = time x := by
  unfold time
  exact Equiv.sum_comp (finRotate (n + 1)) x

/-- **The classes the mirror keeps**: for five coordinates only the class `0`; the classes `1, 4` and `2, 3` are exchanged. -/
theorem five_classes : ∀ c : ZMod 5, (-c = c ↔ c = 0) ∧ (c = 1 → -c = 4) ∧ (c = 2 → -c = 3) := by decide

/-- For three coordinates the mirror keeps the class `0` and exchanges `1` and `2`: colour and anticolour. -/
theorem three_classes : ∀ c : ZMod 3, (-c = c ↔ c = 0) ∧ (c = 1 → -c = 2) := by decide

end RH.TwinNode

#print axioms RH.TwinNode.same_shadow_iff
#print axioms RH.TwinNode.times_over_shadow
#print axioms RH.TwinNode.mirror_shadow
#print axioms RH.TwinNode.turn_time
#print axioms RH.TwinNode.five_classes
#print axioms RH.TwinNode.three_classes
