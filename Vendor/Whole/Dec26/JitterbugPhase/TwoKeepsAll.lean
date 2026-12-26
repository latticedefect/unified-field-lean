import Vendor.Whole.Dec26.JitterbugPhase.PrimeTwo
import Vendor.Whole.Dec26.JitterbugPhase.WalkOnRung
import Vendor.Whole.Dec26.EichlerW2.RootNumber

/-!
# At the prime two the walk keeps all, and its sign is the shape's

Tom, 2026-12-26: "Push and chase", on the prime two.

`PrimeTwo.lean` has the prime two as a quarter turn of the cell. Here is the same for the walk of `RH.HurwitzWalk`, by the tree's `S_two_mul` (`RH.EichlerW2`): the quaternions of norm two are `1 + i` times the units.

* **`hecke_two`**: on the waves with the cell's symmetry the Hecke operator at two is one step, `1 + i`. **`two_keeps_all`**: so the walk at two keeps the whole of every such wave, at every spin. Two has no edge on light's rung.
* **`two_signs`**: the sign is the shape's. At the spins `3`, `4`, `7` the walk's share is `−1`, `+1`, `−1`, as for `shape3`, `shape4`, `shape7` (`two_is_a_sign`), and at spin `6` the two signs add up to nothing, as `−1` for `shape6` and `+1` for `shape6'` do (`heckeTr_twelve_two`).

**What it teaches.** At three a wave with the cell's symmetry keeps at most `cos 30°`; at two it keeps everything and only learns whether the jitterbug's mirror turns it over. In `RH.EichlerW2` that sign is the sign of the functional equation (`eichler_link_fricke`, `functional_equation_sign`). So the sign with which
the `L`-function of a wave is its own mirror image is the sign the shape gets when the jitterbug goes from `t` to `1/t`.

**Triviality check.** `hecke_two` is `S_two_mul` read on a wave that the units leave alone. `two_signs` compares numbers; the shapes and the walk's waves are not proved here to be one space.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.JitterbugPhase

open Matrix RH.DLadder.Four RH.HurwitzWalk RH.EichlerLink RH.EichlerHurwitz RH.EichlerW2

/-- **On waves with the cell's symmetry the Hecke operator at two is one step.** -/
theorem hecke_two (n : ℕ) {v : V n} (hv : heckeOp n 1 v = v) : heckeOp n 2 v = step n piH v := by
  have h1 : ∑ c ∈ S 1, step n c v = (24 : ℂ) • v := by
    have h := heckeOp_apply n 1 v
    rw [hv] at h
    nth_rewrite 2 [h]
    rw [smul_smul]; norm_num
  have h2 : S 2 = (S 1).image (piH * ·) := by simpa using S_two_mul 1
  rw [heckeOp_apply, h2, Finset.sum_image fun x _ y _ h => piH_mul_injective h]
  simp only [step_mul]
  rw [← map_sum, h1, map_smul, smul_smul]; norm_num

/-- **The walk at two keeps the whole of every wave with the cell's symmetry.** -/
theorem two_keeps_all (n : ℕ) {v : V n} (hv : heckeOp n 1 v = v) : ‖walk n 2 v‖ = ‖v‖ := by
  have hs : 0 < Real.sqrt ((2 : ℕ) : ℝ) ^ n := pow_pos (Real.sqrt_pos.2 (by norm_num)) n
  have e : ∑ x ∈ S 2, step n x v = (24 : ℂ) • step n piH v := by
    have h := heckeOp_apply n 2 v
    rw [hecke_two n hv] at h
    rw [h, smul_smul]; norm_num
  rw [walk_apply, e, smul_smul, norm_smul, norm_step, nrm_piH, card_S_two, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_natCast,
    show ‖(24 : ℂ)‖ = 24 by norm_num]
  push_cast at hs ⊢
  field_simp

theorem heckeTr_eight_two : heckeTr 8 2 = 24 * 16 := by
  rw [heckeTr_eq_box 8 2 2 (by norm_num) (by norm_num)]
  decide +kernel

theorem heckeTr_fourteen_two : heckeTr 14 2 = 24 * (-128) := by
  rw [heckeTr_eq_box 14 2 2 (by norm_num) (by norm_num)]
  decide +kernel

/-- **The walk's signs at two are the shapes' signs in the mirror.** -/
theorem two_signs : (heckeTr 6 2 : ℝ) / 24 / √2 ^ 6 = -1 ∧ (heckeTr 8 2 : ℝ) / 24 / √2 ^ 8 = 1 ∧ (heckeTr 12 2 : ℝ) / 24 / √2 ^ 12 = -1 + 1 ∧ (heckeTr 14 2 : ℝ) / 24 / √2 ^ 14 = -1 := by
  have h : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : √(2 : ℝ) ^ 6 = 8 := by
    calc √(2 : ℝ) ^ 6 = (√(2 : ℝ) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [h]; norm_num
  have h8 : √(2 : ℝ) ^ 8 = 16 := by
    calc √(2 : ℝ) ^ 8 = (√(2 : ℝ) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [h]; norm_num
  have h14 : √(2 : ℝ) ^ 14 = 128 := by
    calc √(2 : ℝ) ^ 14 = (√(2 : ℝ) ^ 2) ^ 7 := by ring
      _ = 128 := by rw [h]; norm_num
  rw [heckeTr_six_two, heckeTr_eight_two, heckeTr_twelve_two, heckeTr_fourteen_two, h6, h8, h14]
  norm_num

end RH.JitterbugPhase
