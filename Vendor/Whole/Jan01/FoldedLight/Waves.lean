import Vendor.Whole.Jan01.CrystalStep.Flux
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The nine waves of a folded light, and how they multiply

`RH.CrystalStep.gl c = C^a S^b`, `c = (a, b)` in `F₉`, `C` the clock and `S` the shift of `SU(3)`: eight gluons and, at `c = 0`, the one without colour.

* **`gl_mul`**: `gl c · gl d = ph c d · gl (c + d)`. They multiply as waves of light do, but for a third of a turn `ph c d`.
* **`gl_comm`**: `gl c · gl d = ω^(c ∧ d) · gl d · gl c`. **`meet_iff`**: two of them commute exactly if `c ∧ d = 0`. **`meet_count`**: of the 64 pairs of gluons 48 do not.
* `E9`: every matrix is a sum of the nine, in one way. `gl_orth`: they are at right angles.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FoldedLight

open Finset Matrix RH.CrystalStep RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

theorem clock_cube : clock ^ 3 = 1 := by
  have h3 := om_cube
  ext i j
  rw [RH.ColourLattice.clock_eq_diagonal, diagonal_pow, diagonal_apply, one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    fin_cases i
    · simp
    · exact h3
    · show (om ^ 2) ^ 3 = 1; rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  · rw [if_neg h, if_neg h]

theorem shift_cube : shift ^ 3 = 1 := by
  ext i j
  rw [pow_succ, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [shift]

theorem pow_val {A : M3} (h : A ^ 3 = 1) (x y : ZMod 3) : A ^ (x + y).val = A ^ x.val * A ^ y.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h]

theorem om_val (x y : ZMod 3) : om ^ (x + y).val = om ^ x.val * om ^ y.val := by rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ om_cube]

/-- The shift `b` times past the clock `n` times. -/
theorem shift_pass (b n : ℕ) : shift ^ b * clock ^ n = om ^ (2 * n * b) • (clock ^ n * shift ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, shift_clock_pow, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← pow_succ', ← pow_add]
    congr 2

/-- The phase that two waves pick up when they meet. -/
def ph (c d : F9) : ℂ := om ^ (2 * d.re.val * c.im.val)

/-- **The waves multiply as light does, but for a third of a turn.** -/
theorem gl_mul (c d : F9) : gl c * gl d = ph c d • gl (c + d) := by
  unfold gl ph
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, pow_val clock_cube, pow_val shift_cube]
  calc clock ^ c.re.val * shift ^ c.im.val * (clock ^ d.re.val * shift ^ d.im.val) = clock ^ c.re.val * (shift ^ c.im.val * clock ^ d.re.val) * shift ^ d.im.val := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [shift_pass, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

theorem ph_swap : ∀ c d : F9, (2 * d.re.val * c.im.val) % 3 = ((wedge c d).val + 2 * c.re.val * d.im.val) % 3 := by decide

/-- **Two waves pass each other with the third of a turn `c ∧ d`.** -/
theorem gl_comm (c d : F9) : gl c * gl d = om ^ (wedge c d).val • (gl d * gl c) := by
  rw [gl_mul, gl_mul, smul_smul, add_comm d c]
  congr 1
  unfold ph
  rw [← pow_add, pow_eq_pow_mod _ om_cube, ph_swap, ← pow_eq_pow_mod _ om_cube]

theorem gl_zero : gl 0 = 1 := by unfold gl; simp

theorem gl_star_mul (c : F9) : (gl c)ᴴ * gl c = 1 := by
  have h1 : clockᴴ * clock = 1 := star_Wm 0
  have h2 : shiftᴴ * shift = 1 := star_Wm 2
  have p : ∀ {A : M3}, Aᴴ * A = 1 → ∀ n : ℕ, (A ^ n)ᴴ * A ^ n = 1 := fun {A} h n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, conjTranspose_mul]
      calc Aᴴ * (A ^ n)ᴴ * (A ^ n * A) = Aᴴ * ((A ^ n)ᴴ * A ^ n) * A := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih, Matrix.mul_one, h]
  unfold gl
  rw [conjTranspose_mul]
  calc (shift ^ c.im.val)ᴴ * (clock ^ c.re.val)ᴴ * (clock ^ c.re.val * shift ^ c.im.val) = (shift ^ c.im.val)ᴴ * ((clock ^ c.re.val)ᴴ * clock ^ c.re.val) * shift ^ c.im.val := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [p h1, Matrix.mul_one, p h2]

theorem gl_ne (c : F9) : gl c ≠ 0 := fun h => by
  have h1 := gl_star_mul c
  rw [h, Matrix.mul_zero] at h1
  exact zero_ne_one h1

/-- **Two waves do not act on each other exactly if their wedge is zero.** -/
theorem meet_iff (c d : F9) : gl c * gl d = gl d * gl c ↔ wedge c d = 0 := by
  constructor
  · intro h
    have h1 := gl_comm c d
    rw [h, gl_mul, smul_smul] at h1
    have hp : ph d c ≠ 0 := pow_ne_zero _ centreSU3_ne_zero
    have h2 : ph d c = om ^ (wedge c d).val * ph d c := smul_left_injective ℂ (gl_ne (d + c)) h1
    have h3 : om ^ (wedge c d).val = 1 := (mul_eq_right₀ hp).1 h2.symm
    have h4 := (centreSU3_pow_eq_one_iff _).1 h3
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h4 (ZMod.val_lt _))
  · intro h
    rw [gl_comm, h]; simp

/-- **Of the 64 pairs of gluons 48 act on each other.** -/
theorem meet_count : ((univ : Finset (F9 × F9)).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0).card = 64 ∧ ((univ : Finset (F9 × F9)).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ wedge p.1 p.2 ≠ 0).card = 48 := by decide

/-! ## The nine make every matrix -/

theorem wave_neg (c y : F9) : wave c (-y) = conj (wave c y) := by
  have h1 : wave c y * wave c (-y) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : wave c y * conj (wave c y) = 1 := by
    rw [wave_apply, map_pow, ← mul_pow, show conj om = star om from rfl, show om * star om = 1 from RH.ColourLattice.centreSU3_mul_star, one_pow]
  have h0 : wave c y ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

/-- Different waves differ on one of the two walls. -/
theorem wall_tells : ∀ c d : F9, c ≠ d → wedge (mv 0) c ≠ wedge (mv 0) d ∨ wedge (mv 2) c ≠ wedge (mv 2) d := by decide

theorem wave_ne {c d x : F9} (h : wedge x c ≠ wedge x d) : conj (wave c x) * wave d x ≠ 1 := fun h1 => h (by
  have h2 : wave c x * conj (wave c x) = 1 := by rw [← wave_neg, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h3 : wave d x = wave c x := by
    calc wave d x = wave c x * conj (wave c x) * wave d x := by rw [h2, one_mul]
      _ = wave c x := by rw [mul_assoc, h1, mul_one]
  rw [wave_apply, wave_apply] at h3
  have h4 := om_prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h3
  exact (ZMod.val_injective 3 h4).symm)

/-- **The nine are at right angles.** -/
theorem gl_orth (c d : F9) : Matrix.trace ((gl c)ᴴ * gl d) = if c = d then 3 else 0 := by
  by_cases h : c = d
  · rw [if_pos h, h, gl_star_mul, trace_one, Fintype.card_fin]; norm_num
  · rw [if_neg h]
    have key : ∀ i, Matrix.trace ((gl c)ᴴ * gl d) = conj (wave c (mv i)) * wave d (mv i) * Matrix.trace ((gl c)ᴴ * gl d) := fun i => by
      have h1 := link_gl i c
      have h2 := link_gl i d
      have h3 : (Wm i * gl c * (Wm i)ᴴ)ᴴ * (Wm i * gl d * (Wm i)ᴴ) = Wm i * ((gl c)ᴴ * gl d) * (Wm i)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        calc Wm i * ((gl c)ᴴ * (Wm i)ᴴ) * (Wm i * gl d * (Wm i)ᴴ) = Wm i * ((gl c)ᴴ * ((Wm i)ᴴ * Wm i) * gl d) * (Wm i)ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [star_Wm, Matrix.mul_one]
      have h4 : Matrix.trace (Wm i * ((gl c)ᴴ * gl d) * (Wm i)ᴴ) = Matrix.trace ((gl c)ᴴ * gl d) := by rw [trace_mul_comm, ← Matrix.mul_assoc, star_Wm, Matrix.one_mul]
      have h5 : Matrix.trace ((Wm i * gl c * (Wm i)ᴴ)ᴴ * (Wm i * gl d * (Wm i)ᴴ)) = conj (wave c (mv i)) * wave d (mv i) * Matrix.trace ((gl c)ᴴ * gl d) := by
        rw [h1, h2, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]; rfl
      rw [← h5, h3, h4]
    have fin : ∀ i, wedge (mv i) c ≠ wedge (mv i) d → Matrix.trace ((gl c)ᴴ * gl d) = 0 := fun i hi => by
      have h1 := key i
      have h2 : (conj (wave c (mv i)) * wave d (mv i) - 1) * Matrix.trace ((gl c)ᴴ * gl d) = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (wave_ne hi))
    rcases wall_tells c d h with h1 | h1
    · exact fin 0 h1
    · exact fin 2 h1

/-- A sum of the nine waves. -/
def su9 : (F9 → ℂ) →ₗ[ℂ] M3 where
  toFun k := ∑ c, k c • gl c
  map_add' k l := by rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by rw [Pi.add_apply, add_smul]
  map_smul' z k := by rw [smul_sum]; exact sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rfl

theorem co_su9 (k : F9 → ℂ) (c : F9) : Matrix.trace ((gl c)ᴴ * su9 k) = 3 * k c := by
  show Matrix.trace ((gl c)ᴴ * ∑ d, k d • gl d) = _
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, gl_orth, smul_eq_mul, mul_ite, mul_zero]
  rw [sum_ite_eq univ c, if_pos (mem_univ c), mul_comm]

theorem su9_inj : Function.Injective su9 := (injective_iff_map_eq_zero _).2 fun k h => funext fun c => by
  have h1 := co_su9 k c
  rw [h, Matrix.mul_zero, trace_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (by norm_num)

/-- **Every matrix is a sum of the nine, in one way.** -/
def E9 : (F9 → ℂ) ≃ₗ[ℂ] M3 := LinearEquiv.ofInjectiveOfFinrankEq su9 su9_inj (by
  rw [Module.finrank_fintype_fun_eq_card, card_F9, Module.finrank_matrix]; simp)

theorem E9_apply (k : F9 → ℂ) : E9 k = ∑ c, k c • gl c := rfl

/-- The size of a matrix from its nine parts. -/
theorem E9_size (k : F9 → ℂ) : Matrix.trace ((E9 k)ᴴ * E9 k) = 3 * ∑ c, conj (k c) * k c := by
  have h : (E9 k)ᴴ = ∑ c, conj (k c) • (gl c)ᴴ := by rw [E9_apply, conjTranspose_sum]; exact sum_congr rfl fun c _ => by rw [conjTranspose_smul]; rfl
  rw [h, Matrix.sum_mul, trace_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, trace_smul, show E9 k = su9 k from rfl, co_su9, smul_eq_mul]; ring

end RH.FoldedLight
