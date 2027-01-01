import Vendor.Whole.Jan01.TorsionForms.Bounce

/-!
# The spin of the dust turns the universe round: the whole of the torsion bounce, from the spin

**In plain words.** `Bounce.lean` shows that plain dust whose spin makes the torsion solves the two equations of Einstein and Cartan on the universe of `RH.TorsionBounce`. Here everything that folder proves of its universe is said of the spin. The universe turns at a finite size. Its curvature is never more than `12 M²/|w|²`, with `M` the mass and `w` the spin in the volume 1,
and Newton's constant is not in it: how hard gravity pulls sets how fast the universe turns, and the spin for each mass how small it gets.

* `cell_of_spin`: the cell is `3|w|²/(4M²)`.
* **`spin_turns`**: one connection with the torsion of the spin, Einstein's tensor is that of plain dust, the volume is never less than `2πG|w|²/M`, the curvature has the ceiling `12 M²/|w|²`, reached at the turn, and the turn is free in the sense of Turok (`bounce_free`).
* **`aligned_floor`**: for dust of spin `½` and mass `m`, all one way, the ceiling is `48 m²`. Chapter 12 has `96 m²` with Popławski's coefficient (`RH.ThesisCh12` `floor_from_spin`): the square of his spin is half as large.

**What it teaches.** Nothing negative is put in. The fluid `−S/a⁶` of the bounce is what Einstein's tensor leaves over when the connection carries the spin of the dust.

**What it is not.** The spin is that of a classical fluid at rest. That it can be the spin of Dirac's electrons is `Electron.lean` (`electron_turns`); Dirac's field as one wave does not turn (`Field.lean`, `field_no_turn`). No shear.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionForms

open Real RH.TorsionBounce RH.GravityLaw

variable {G M : ℝ} {w : Fin 3 → ℝ}

theorem sq3_pos (hw : w ≠ 0) : 0 < sq3 w := by
  unfold sq3
  by_contra h
  have h0 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
  have a0 := sq_nonneg (w 0); have a1 := sq_nonneg (w 1); have a2 := sq_nonneg (w 2)
  have k0 : w 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : w 0 ^ 2 = 0)
  have k1 : w 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : w 1 ^ 2 = 0)
  have k2 : w 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : w 2 ^ 2 = 0)
  refine hw (funext fun i => ?_)
  fin_cases i
  · exact k0
  · exact k1
  · exact k2

/-- **The size of the cell is the spin for each mass**: Newton's constant is not in it. -/
theorem cell_of_spin (hG : 0 < G) (hM : 0 < M) : cell G M (2 * π * G * sq3 w) = 3 * sq3 w / (4 * M ^ 2) := by
  have := pi_pos
  unfold cell; field_simp; ring

/-- **The spin of the dust turns the universe round.** -/
theorem spin_turns (hG : 0 < G) (hM : 0 < M) (hw : w ≠ 0) :
    (∃! A : Conn 4, (∀ p, Keeps (sheared G M (2 * π * G * sq3 w) fun _ _ => 0) A p ∧ cartanL (tors A p) = (8 * π * G) • spinDensity w (scale G M (2 * π * G * sq3 w)) p) ∧
      ∀ p, einA (sheared G M (2 * π * G * sq3 w) fun _ _ => 0) A p = (8 * π * G * (M / vol G M (2 * π * G * sq3 w) (p 0))) • uu) ∧
    (∀ t, 0 < 2 * π * G * sq3 w / M ∧ 2 * π * G * sq3 w / M ≤ vol G M (2 * π * G * sq3 w) t) ∧
    (∀ p : Coord 4, |scalarCurvature (sheared G M (2 * π * G * sq3 w) fun _ _ => 0) p| ≤ 12 * M ^ 2 / sq3 w) ∧
    (∀ p : Coord 4, p 0 = 0 → scalarCurvature (sheared G M (2 * π * G * sq3 w) fun _ _ => 0) p = 12 * M ^ 2 / sq3 w) ∧
    RH.FreeBoundary.SatisfiesFreeBoundary (sheared G M (2 * π * G * sq3 w) fun _ _ => 0) := by
  have q := sq3_pos hw
  have hS : 0 < 2 * π * G * sq3 w := by have := pi_pos; positivity
  have e : 9 / cell G M (2 * π * G * sq3 w) = 12 * M ^ 2 / sq3 w := by rw [cell_of_spin hG hM]; field_simp; norm_num
  have v : ∀ t, 0 < 2 * π * G * sq3 w / M ∧ 2 * π * G * sq3 w / M ≤ vol G M (2 * π * G * sq3 w) t := fun t => by
    have := pi_pos
    exact ⟨by positivity, by unfold vol; have : 0 ≤ 6 * π * G * M * t ^ 2 := by positivity
                             linarith⟩
  refine ⟨spin_bounce hG hM hw rfl, v, fun p => ?_, fun p hp => ?_, bounce_free hG hM hS⟩
  · rw [metric_scalar hG hM hS, ← e]; exact abs_scalar_le hG hM hS _
  · rw [metric_scalar hG hM hS, hp, scalar_zero hG hM hS, e]

/-- **Dust of spin `½`, all one way**: the curvature at the turn is `48 m²`, whatever the number of particles and Newton's constant. -/
theorem aligned_floor {m n : ℝ} (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) : scalar G (m * n) (2 * π * G * sq3 ![0, 0, n / 2]) 0 = 48 * m ^ 2 := by
  have hw : (![0, 0, n / 2] : Fin 3 → ℝ) ≠ 0 := fun h => by have := congrFun h 2; simp at this; exact hn.ne' this
  have hS : 0 < 2 * π * G * sq3 ![0, 0, n / 2] := by have := pi_pos; have := sq3_pos hw; positivity
  rw [scalar_zero hG (mul_pos hm hn) hS, (aligned_half hG hm hn).2]; field_simp; norm_num

end RH.TorsionForms

#print axioms RH.TorsionForms.spin_turns
#print axioms RH.TorsionForms.aligned_floor
