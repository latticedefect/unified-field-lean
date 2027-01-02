import Vendor.Whole.Jan02.FourRungs.Law
import Vendor.Whole.Jan02.FourRungs.Steps
import Vendor.Whole.Jan02.FourRungs.Heat
import Vendor.Whole.Jan02.FourRungs.Units

/-!
# The pattern in one theorem

Tom, 2027-01-02: "integers, gaussian integers, quaternions, octavians seems to be the pattern here".

`Pattern` puts the folder's theorems side by side: where ways add and steps multiply there are four rungs; on each of the first three the tree has a physics whose energy is what is left of staying against a step, `‖1 − u‖²`:

* on the first, `u` is the sign of an exchange (`sign_left`): 0 for the kind that is in step, 4 for the kind that excludes;
* on the second, `u` is a phase: hopping, and the round of light and of the electron;
* on the third, `u` is a link of `SU(2)` (`link_left`), and Wilson's action.

The fourth has its lattice, `E₈`, and no physics of this kind in the tree. `frobenius_step`: on the network and the curves the step has the size `√q`, and there the energy has a floor.

**What it is not.** One dynamics for the four. They share the law of the third term, and each has its own space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open scoped Quaternion

/-- **The first rung**: what is left of staying against a sign. -/
theorem sign_left (ε : ℤˣ) : left ((ε : ℤ) : ℂ) = if ε = 1 then 0 else 4 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [left]
  · rw [if_neg (by decide), left]; norm_num

/-- **The third rung**: what is left of staying against a link of `SU(2)`, a unit quaternion. -/
theorem link_left {g : ℍ} (hg : ‖g‖ = 1) : ‖1 - g‖ ^ 2 = 2 * (1 - g.re) := by
  have h : Quaternion.normSq g = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hg, mul_one]
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  rw [Quaternion.normSq_def'] at h ⊢
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  linear_combination h

/-- **The pattern**, each line a theorem of this folder. -/
structure Pattern : Prop where
  rungs : ∀ {n : ℕ}, 0 < n → (Nonempty (Steps (EuclideanSpace ℝ (Fin n))) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
  pairs_only : type_of% @three_ways.{0, 0}
  causal : type_of% @ways_causal.{0}
  light_has_mass : type_of% mass_is_fringes
  sign : type_of% sign_left
  phase : type_of% hop_is_left
  round : type_of% mass_is_left
  link : type_of% @link_left
  wilson : type_of% @wilson_is_left
  network : type_of% @wave_is_left.{0}
  frobenius_step : type_of% @gap_is_unequal.{0}
  curve : type_of% @points_are_left
  heat : type_of% @hole_bright_and_dark
  prime : type_of% @hole_reads_prime
  count : type_of% fringes_count_dimension

theorem pattern : Pattern where
  rungs := steps_iff
  pairs_only := @three_ways
  causal := @ways_causal
  light_has_mass := mass_is_fringes
  sign := sign_left
  phase := hop_is_left
  round := mass_is_left
  link := link_left
  wilson := @wilson_is_left
  network := @wave_is_left
  frobenius_step := @gap_is_unequal
  curve := @points_are_left
  heat := @hole_bright_and_dark
  prime := @hole_reads_prime
  count := fringes_count_dimension

end RH.FourRungs

/-- info: 'RH.FourRungs.pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.FourRungs.pattern
