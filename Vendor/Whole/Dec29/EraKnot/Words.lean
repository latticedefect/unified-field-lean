import Vendor.Whole.Dec29.EraKnot.LogDelta
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.GaussReduction

/-!
# The turns of a word in the two shears: the Rademacher function

Tom, 2026-12-29: "the whole point is the physics=number theory".

* `Turns M k`: `M` has no negative entry, and `logD (M τ) = logD τ + 12 log (cτ + d) + 2πi k` for all `τ`. For such matrices the whole number `k` is Rademacher's function.
* **`Turns.mul`**: it is additive on matrices without negative entries, because the angles of the factors `cτ + d` stay below half a turn. (For all of `SL₂(ℤ)` it is not.)
* `turns_T`, `turns_R`: `(1 a; 0 1)` has `a`, `(1 0; b 1)` has `−b`.
* **`turns_Pm`**: the billiard's matrix of `2n` eras, `Pm α (2n) = ∏ (a 1; 1 0)` of `RH.GravityLaw.ClassicalLimit`, has the alternating sum of the era lengths.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EraKnot

open Complex RH.GravityLaw.ClassicalLimit

/-- The denominator. -/
def jC (M : M2) (τ : ℂ) : ℂ := (M 1 0 : ℂ) * τ + M 1 1
/-- The action on the upper half plane. -/
def mobC (M : M2) (τ : ℂ) : ℂ := ((M 0 0 : ℂ) * τ + M 0 1) / jC M τ

/-- No entry is negative, and the determinant is one. -/
structure Pos (M : M2) : Prop where
  a : 0 ≤ M 0 0
  b : 0 ≤ M 0 1
  c : 0 ≤ M 1 0
  d : 0 ≤ M 1 1
  det : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1

theorem Pos.mul {M N : M2} (hM : Pos M) (hN : Pos N) : Pos (M * N) := by
  obtain ⟨a, b, c, d, e⟩ := hM
  obtain ⟨a', b', c', d', e'⟩ := hN
  constructor <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · positivity
  · positivity
  · positivity
  · positivity
  · linear_combination (N 0 0 * N 1 1 - N 0 1 * N 1 0) * e + e'

theorem Pos.row {M : M2} (h : Pos M) : 0 < M 1 0 ∨ 0 < M 1 1 := by
  by_contra k
  push Not at k
  have c := le_antisymm k.1 h.c
  have d := le_antisymm k.2 h.d
  have := h.det
  rw [c, d] at this; simp at this

section
variable {M : M2} (h : Pos M) {τ : ℂ} (hτ : 0 < τ.im)
include h hτ

theorem jC_ne : jC M τ ≠ 0 := fun e => by
  have i : (jC M τ).im = M 1 0 * τ.im := by simp [jC]
  rw [e, zero_im] at i
  have c0 : (M 1 0 : ℝ) = 0 := by rcases mul_eq_zero.1 i.symm with k | k; exacts [k, absurd k hτ.ne']
  have c0' : M 1 0 = 0 := by exact_mod_cast c0
  have r : (jC M τ).re = M 1 1 := by simp [jC, c0]
  rw [e, zero_re] at r
  have d0 : M 1 1 = 0 := by exact_mod_cast r.symm
  rcases h.row with k | k
  · exact absurd c0' k.ne'
  · exact absurd d0 k.ne'

/-- The angle of the denominator is less than half a turn. -/
theorem jC_arg : 0 ≤ arg (jC M τ) ∧ arg (jC M τ) < Real.pi := by
  have i : (jC M τ).im = M 1 0 * τ.im := by simp [jC]
  have c0 : (0 : ℝ) ≤ M 1 0 := by exact_mod_cast h.c
  refine ⟨arg_nonneg_iff.2 (by rw [i]; positivity), lt_of_le_of_ne (arg_le_pi _) fun e => ?_⟩
  obtain ⟨r, k⟩ := arg_eq_pi_iff.1 e
  rw [i] at k
  have c1 : (M 1 0 : ℝ) = 0 := by rcases mul_eq_zero.1 k with k | k; exacts [k, absurd k hτ.ne']
  have : (jC M τ).re = M 1 1 := by simp [jC, c1]
  rw [this] at r
  have : (0 : ℝ) ≤ M 1 1 := by exact_mod_cast h.d
  linarith

theorem mobC_im : 0 < (mobC M τ).im := by
  have n := normSq_pos.2 (jC_ne h hτ)
  have e : (mobC M τ).im = τ.im / normSq (jC M τ) := by
    have dt : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast h.det
    rw [mobC, div_im]
    have r1 : (jC M τ).re = M 1 0 * τ.re + M 1 1 := by simp [jC]
    have r2 : (jC M τ).im = M 1 0 * τ.im := by simp [jC]
    rw [r1, r2]
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, add_re, mul_re, sub_zero]
    rw [← sub_div]; congr 1
    linear_combination τ.im * dt
  rw [e]; positivity
end

/-- The number of turns of `log Δ` under `M`. -/
def Turns (M : M2) (k : ℤ) : Prop := Pos M ∧ ∀ τ : ℂ, 0 < τ.im → logD (mobC M τ) = logD τ + 12 * log (jC M τ) + 2 * Real.pi * I * k

theorem jC_mul {M N : M2} (hN : Pos N) {τ : ℂ} (hτ : 0 < τ.im) : jC (M * N) τ = jC M (mobC N τ) * jC N τ := by
  have n := jC_ne hN hτ
  have e : mobC N τ * jC N τ = (N 0 0 : ℂ) * τ + N 0 1 := by rw [mobC, div_mul_cancel₀ _ n]
  have f : jC M (mobC N τ) * jC N τ = (M 1 0 : ℂ) * (mobC N τ * jC N τ) + M 1 1 * jC N τ := by simp only [jC]; ring
  rw [f, e]
  simp only [jC, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring

theorem mobC_mul {M N : M2} (hM : Pos M) (hN : Pos N) {τ : ℂ} (hτ : 0 < τ.im) : mobC (M * N) τ = mobC M (mobC N τ) := by
  have n := jC_ne hN hτ
  have m := jC_ne hM (mobC_im hN hτ)
  have e : mobC N τ * jC N τ = (N 0 0 : ℂ) * τ + N 0 1 := by rw [mobC, div_mul_cancel₀ _ n]
  rw [mobC, jC_mul hN hτ, show mobC M (mobC N τ) = ((M 0 0 : ℂ) * mobC N τ + M 0 1) / jC M (mobC N τ) from rfl, div_eq_div_iff (mul_ne_zero m n) m]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  have j : jC N τ = (N 1 0 : ℂ) * τ + N 1 1 := rfl
  linear_combination -(jC M (mobC N τ)) * (M 0 0 : ℂ) * e - (M 0 1 : ℂ) * jC M (mobC N τ) * j

/-- **Without negative entries the turns add up.** -/
theorem Turns.mul {M N : M2} {k l : ℤ} (hM : Turns M k) (hN : Turns N l) : Turns (M * N) (k + l) := by
  refine ⟨hM.1.mul hN.1, fun τ hτ => ?_⟩
  have i := mobC_im hN.1 hτ
  have a := hM.2 _ i
  have b := hN.2 τ hτ
  have n := jC_ne hN.1 hτ
  have m := jC_ne hM.1 i
  have L : log (jC (M * N) τ) = log (jC M (mobC N τ)) + log (jC N τ) := by
    refine eq_of_exp ?_ ?_
    · rw [Complex.exp_add, exp_log m, exp_log n, exp_log (jC_ne (hM.1.mul hN.1) hτ), jC_mul hN.1 hτ]
    · have p := jC_arg (hM.1.mul hN.1) hτ
      have q := jC_arg hM.1 i
      have r := jC_arg hN.1 hτ
      simp only [add_im, log_im]
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  rw [mobC_mul hM.1 hN.1 hτ, a, b, L]; push_cast; ring

theorem turns_one : Turns 1 0 := by
  refine ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, fun τ _ => ?_⟩
  have j : jC 1 τ = 1 := by simp [jC]
  rw [mobC, j]; simp

/-- The shear `T`, `a` times: `a` turns. -/
theorem turns_T (a : ℕ) : Turns !![1, (a : ℤ); 0, 1] a := by
  refine ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, fun τ _ => ?_⟩
  have j : jC !![1, (a : ℤ); 0, 1] τ = 1 := by simp [jC]
  have e : mobC !![1, (a : ℤ); 0, 1] τ = τ + a := by rw [mobC, j]; simp
  rw [e, j, logD_T_nat, log_one]; push_cast; ring

theorem turns_R₁ : Turns !![1, 0; 1, 1] (-1) := by
  refine ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, fun τ hτ => ?_⟩
  have j : jC !![1, 0; 1, 1] τ = τ + 1 := by simp [jC]
  have e : mobC !![1, 0; 1, 1] τ = τ / (τ + 1) := by rw [mobC, j]; simp
  rw [e, j, logD_R hτ]; push_cast; ring

/-- The other shear, `b` times: `−b` turns. -/
theorem turns_R (b : ℕ) : Turns !![1, 0; (b : ℤ), 1] (-b) := by
  induction b with
  | zero => have := turns_one; rw [Matrix.one_fin_two] at this; simpa using this
  | succ b ih =>
    have := ih.mul turns_R₁
    have e : !![1, 0; (b : ℤ), 1] * !![1, 0; 1, 1] = (!![1, 0; ((b + 1 : ℕ) : ℤ), 1] : M2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e] at this
    convert this using 1
    push_cast; ring

/-- Two eras, of lengths `a` and `b`: `a − b` turns. -/
theorem turns_pair {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Turns (Am a * Am b) (a - b) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have := (turns_T a).mul (turns_R b)
  have e : (!![1, (a : ℤ); 0, 1] * !![1, 0; (b : ℤ), 1] : M2) = Am a * Am b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [e] at this
  convert this using 1; ring

theorem cq_floor {α : ℝ} (h : 0 < α) (n : ℕ) : 0 ≤ ⌊cq α n⌋ := by
  cases n with
  | zero => exact Int.floor_nonneg.2 h.le
  | succ n => exact Int.floor_nonneg.2 (inv_nonneg.2 (Int.fract_nonneg _))

/-- **The billiard's matrix of `2n` eras has the alternating sum of the era lengths.** -/
theorem turns_Pm {α : ℝ} (h : 0 < α) (n : ℕ) : Turns (Pm α (2 * n)) (∑ i ∈ Finset.range n, (⌊cq α (2 * i)⌋ - ⌊cq α (2 * i + 1)⌋)) := by
  induction n with
  | zero => simpa [Pm] using turns_one
  | succ n ih =>
    have := ih.mul (turns_pair (cq_floor h (2 * n)) (cq_floor h (2 * n + 1)))
    rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Pm, Pm, mul_assoc]
    exact this

/-- The number of turns is determined by the matrix. -/
theorem Turns.unique {M : M2} {k l : ℤ} (h : Turns M k) (h' : Turns M l) : k = l := by
  have a := h.2 I (by simp)
  rw [h'.2 I (by simp)] at a
  have b : (2 * Real.pi * I : ℂ) * ((k : ℂ) - l) = 0 := by linear_combination -a
  rcases mul_eq_zero.1 b with c | c
  · exact absurd c (by simp [Real.pi_ne_zero])
  · exact_mod_cast sub_eq_zero.1 c

end RH.EraKnot
