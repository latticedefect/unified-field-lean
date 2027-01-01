import Vendor.Whole.Jan01.PlaneSeven.Loop
import Vendor.Whole.Jan01.PlaneSeven.CubeShadow
import Vendor.Whole.Dec25.PenroseFigures.ImpossibleStaircase

/-!
# Penrose's staircase at a corner of the seven-colouring

Tom, 2027-01-01: "we have a staircase penrose".

The tree has Penrose's figures (`RH.PenroseFigures.Possible`): pieces round a loop with a ratio at each joint fit together exactly when the product of the ratios is one (`possible_iff`). Here every joint
doubles.

* **`doubling_impossible`**: in the real numbers a closed flight that doubles at every step is impossible, whatever the number of steps: Penrose's staircase, with the class `2ⁿ`.
* **`doubling_closes_iff`**: in the numbers modulo an odd `m` it closes after `n` steps exactly when `m ∣ 2ⁿ − 1`. **`three_steps_iff`**: three steps close for `m = 7` and for no other `m > 1`.
* **`corner_stairs`**: its three heights modulo 7 are `1, 2, 4`, the colours at a corner of the seven-colouring, and the fourth step is back at `1`.
* `four_steps`: four steps close modulo 15, the number of the 4-cube's shadow (`each_colour_once`), and not modulo 7.
* **`loop_goes_down`**: the loop `−λ` of cell 12 halves: it walks the same stairs downwards, `1 → 4 → 2 → 1`.

So seven is the number for which three doublings come round. The staircase of `χ` in `N`, for the numbers `A_N`, is not one of these: it rises and stops, and does not come round.

**Triviality.** `8 = 1` modulo 7. What is used is that the tree's class of an impossible figure may take its values in any commutative group.
-/

set_option autoImplicit false

namespace RH.PlaneSeven

open RH.PenroseFigures

/-- **Doubling at every step never closes in the real numbers.** -/
theorem doubling_impossible (n : ℕ) : ¬ Possible (fun _ : Fin (n + 1) => Units.mk0 (2 : ℝ) two_ne_zero) := by
  rw [possible_iff]
  intro h
  have h' := congrArg Units.val h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h'
  exact absurd h' (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)).ne'

/-- **Modulo `m` it closes after `n + 1` steps exactly when `m ∣ 2ⁿ⁺¹ − 1`.** -/
theorem doubling_closes_iff (n m : ℕ) (h : Nat.Coprime 2 m) : Possible (fun _ : Fin (n + 1) => ZMod.unitOfCoprime 2 h) ↔ m ∣ 2 ^ (n + 1) - 1 := by
  rw [possible_iff, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero]
  push_cast
  rfl

/-- **Three doublings come round for seven, and for no other number.** -/
theorem three_steps_iff (m : ℕ) (h : Nat.Coprime 2 m) (h1 : m ≠ 1) : Possible (fun _ : Fin 3 => ZMod.unitOfCoprime 2 h) ↔ m = 7 := by
  rw [doubling_closes_iff 2 m h]
  constructor
  · intro hd
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 (by simpa using hd)).resolve_left h1
  · rintro rfl; norm_num

/-- Four doublings come round modulo 15, and not modulo 7. -/
theorem four_steps : Possible (fun _ : Fin 4 => ZMod.unitOfCoprime 2 (show Nat.Coprime 2 15 by norm_num)) ∧
    ¬ Possible (fun _ : Fin 4 => ZMod.unitOfCoprime 2 (show Nat.Coprime 2 7 by norm_num)) := by
  rw [doubling_closes_iff 3, doubling_closes_iff 3]
  norm_num

/-- **The stairs are a corner**: the heights `1, 2, 4` are its three colours, each is twice the one before, and after the last comes the first. -/
theorem corner_stairs : (∀ i : Fin 3, (![1, 2, 4] : Fin 3 → ZMod 7) (i + 1) = ![1, 2, 4] i * 2) ∧ Finset.univ.image (![1, 2, 4] : Fin 3 → ZMod 7) = squares 0 := by decide

/-- **The golden loop walks them down**: `−λ` halves each colour, `1 → 4 → 2 → 1`. -/
theorem loop_goes_down : loopColour (-⟨0, 1⟩) * 2 = 1 ∧ loopColour (-⟨0, 1⟩) * 1 = 4 ∧ loopColour (-⟨0, 1⟩) * 4 = 2 ∧ loopColour (-⟨0, 1⟩) * 2 = 1 := by decide

end RH.PlaneSeven
