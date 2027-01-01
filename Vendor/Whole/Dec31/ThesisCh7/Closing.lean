import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh7.Spectral
import Vendor.Whole.Dec31.ThesisCh7.Remaining
import Vendor.Whole.Dec31.ThesisCh7.Kohnen

/-!
# Chapter 7: item 139 (the Ihara determinant), the corrections 203, 246, 264, and the Heegner rows of receipt 359

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`.

* **139** (`ihara_det`, `ihara_167`): for any `n × n` matrix `B` and `t ≠ 0`, with `u = t/(1 + 2t²)`,
  `det(I − uB) = (1 + 2t²)^{−n} · tⁿ · χ_B((1 + 2t²)/t)`. At `B₂(167)` (`charpoly_real`: `χ = (X − 3)(X² + X − 1)q_b`) the
  photon gives `(1 − t)(1 − 2t)` and the rest `t¹⁴ ((x² + x − 1) q_b)(x)`, `x = (1 + 2t²)/t`, which is
  `∏_f (1 − a_f(2) t + 2t²)` over the 14 cusp eigenvalues: `det(I − uB₂) = (1 + 2t²)^{−15}/Z₂^{(167)}`, the chapter's formula
  with `H = 15`. `one_sub_three_u`: the photon's factor.
* **203** (`poles_outside`): the poles `11, −4, −6` of the plane matrix (`Spectral.plane_spectrum`) all lie **outside**
  `[−2√2, 2√2]`; the chapter says inside.
* **246** (`tW_every_level`): `t·W(t) = −1/N` for every `N > 0` and `t ≠ 0` (`Remaining.atkin_lehner`), so it says nothing
  about 167 or about `t_d`.
* **264** (`sixteen`): the 16 of `SO(10)` is the 16 half-integer sign vectors `(±½)⁵` with an even number of minus signs.
  By where the minus signs sit (colour: the first three places; weak: the last two) it is
  `Q_L (6) + u_R^c (3) + e_R^c (1) + d_R^c (3) + L (2) + ν_R^c (1)`. The chapter's list `Q_L + u_R^c + L + e_R^c = 12` leaves out
  `d_R^c` and `ν_R^c`.
* **Receipt 359** (`heegner_rows`): the Heegner forms `[1, b, 167c]` of discriminant `D = b² − 668c` for
  `(D, b, c) = (−15, 73, 8), (−20, 100, 15), (−40, 36, 2), (−104, 118, 21)`, with `b² ≡ D (mod 668)`; their Kohnen coefficients
  from Tom's table are `−φ, 1, φ, −1` (`heegner_values`) and the signed cross product `c(15)c(20) = −φ`.
-/

namespace RH.ThesisCh7.Closing

open Matrix Polynomial

/-! ## 139 -/

/-- **The Ihara determinant.** `det(I − uB) = (1 + 2t²)^{−n} tⁿ χ_B((1 + 2t²)/t)` for `u = t/(1 + 2t²)`, `t ≠ 0`. -/
theorem ihara_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : t ≠ 0) :
    (1 - (t / (1 + 2 * t ^ 2)) • B).det =
      ((1 + 2 * t ^ 2) ^ n)⁻¹ * t ^ n * B.charpoly.eval ((1 + 2 * t ^ 2) / t) := by
  have hc : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have hM : (1 - (t / (1 + 2 * t ^ 2)) • B) =
      ((1 + 2 * t ^ 2)⁻¹ * t) • (scalar (Fin n) ((1 + 2 * t ^ 2) / t) - B) := by
    ext i j
    simp only [Matrix.sub_apply, one_apply, Matrix.smul_apply, smul_eq_mul, scalar_apply, diagonal_apply]
    split_ifs <;> field_simp <;> ring
  rw [hM, det_smul, Matrix.eval_charpoly, mul_pow, inv_pow, Fintype.card_fin]

/-- The photon's factor: `1 − 3u = (1 − t)(1 − 2t)/(1 + 2t²)`. -/
theorem one_sub_three_u (t : ℝ) : 1 - 3 * (t / (1 + 2 * t ^ 2)) = (1 - t) * (1 - 2 * t) / (1 + 2 * t ^ 2) := by
  have hc : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  field_simp; ring

/-- **Item 139 at 167.** `det(I − uB₂(167)) = (1 + 2t²)^{−15} (1 − t)(1 − 2t) · t¹⁴ ((x² + x − 1) q_b)(x)`, `x = (1 + 2t²)/t`. -/
theorem ihara_167 {t : ℝ} (ht : t ≠ 0) :
    (1 - (t / (1 + 2 * t ^ 2)) • RH.ThesisCh4.BR).det =
      ((1 + 2 * t ^ 2) ^ 15)⁻¹ * ((1 - t) * (1 - 2 * t)) *
        (t ^ 14 * ((X ^ 2 + X - 1) * RH.ThesisCh4.qb).eval ((1 + 2 * t ^ 2) / t)) := by
  rw [ihara_det _ ht, RH.ThesisCh4.charpoly_real, mul_assoc (X - C 3), eval_mul, eval_sub, eval_X, eval_C]
  field_simp
  ring

/-! ## 203 -/

/-- **Correction 203.** The plane matrix's eigenvalues `11, −4, −6` all lie outside the band `[−2√2, 2√2]`. -/
theorem poles_outside :
    (let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 6, 5; 6, 0, 5; 5, 5, 1]; (M - 11) * (M + 4) * (M + 6) = 0) ∧
      ∀ x ∈ ({11, -4, -6} : Finset ℝ), 2 * Real.sqrt 2 < |x| := by
  refine ⟨RH.ThesisCh7.Spectral.plane_spectrum.1, ?_⟩
  have h2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith

/-! ## 246 -/

/-- **Correction 246.** `t·W(t) = −1/N` at every level `N > 0` and every `t ≠ 0`, with `W(t) = −1/(Nt)`. -/
theorem tW_every_level : ∀ N : ℝ, 0 < N → ∀ t : ℂ, t ≠ 0 → t * (-1 / (N * t)) = -1 / N :=
  fun N hN t ht => (RH.ThesisCh7.Remaining.atkin_lehner N hN t ht).1

/-! ## 264 -/

/-- The weights of the 16: sign vectors on five places (`true` = minus), colour the first three, weak the last two. -/
def weights16 : List (Fin 5 → Bool) :=
  ((List.finRange 32).map fun m => fun i : Fin 5 => Nat.testBit m.val i.val).filter
    fun v => ((List.finRange 5).countP fun i => v i) % 2 == 0

/-- Minus signs among the colour places and among the weak places. -/
def split (v : Fin 5 → Bool) : ℕ × ℕ :=
  (([0, 1, 2] : List (Fin 5)).countP fun i => v i, ([3, 4] : List (Fin 5)).countP fun i => v i)

/-- **Correction 264.** The 16 of `SO(10)` is `Q_L (6) + u_R^c (3) + e_R^c (1) + d_R^c (3) + L (2) + ν_R^c (1)`:
by `(colour minus signs, weak minus signs)`, `(1, 1)` 6 times, `(2, 0)` 3, `(0, 2)` 1, `(2, 2)` 3, `(3, 1)` 2, `(0, 0)` 1.
The chapter's `Q_L + u_R^c + L + e_R^c` is `12`, four short. -/
theorem sixteen :
    weights16.length = 16 ∧
      (weights16.map split).count (1, 1) = 6 ∧ (weights16.map split).count (2, 0) = 3 ∧
      (weights16.map split).count (0, 2) = 1 ∧ (weights16.map split).count (2, 2) = 3 ∧
      (weights16.map split).count (3, 1) = 2 ∧ (weights16.map split).count (0, 0) = 1 ∧
      6 + 3 + 2 + 1 = 12 ∧ 16 - 12 = 3 + 1 := by
  decide +kernel

/-! ## Receipt 359 -/

/-- **The Heegner rows of receipt 359.** `D = b² − 4·167·c`, `b² ≡ D (mod 668)`. -/
theorem heegner_rows :
    ((73 : ℤ) ^ 2 - 668 * 8 = -15 ∧ (100 : ℤ) ^ 2 - 668 * 15 = -20 ∧ (36 : ℤ) ^ 2 - 668 * 2 = -40 ∧
      (118 : ℤ) ^ 2 - 668 * 21 = -104) ∧
    ((73 : ℤ) ^ 2 % 668 = (-15) % 668 ∧ (100 : ℤ) ^ 2 % 668 = (-20) % 668 ∧ (36 : ℤ) ^ 2 % 668 = (-40) % 668 ∧
      (118 : ℤ) ^ 2 % 668 = (-104) % 668) := by
  decide

open RH.ThesisCh7.Kohnen in
/-- **Their Kohnen coefficients** (Tom's `g₆`): `c(15) = −φ`, `c(20) = 1`, `c(40) = φ`, `c(104) = −1` as pairs `(A, B)`,
`c = A + Bφ`; the signed cross product `c(15)·c(20) = −φ`. -/
theorem heegner_values :
    cP 15 = (0, -1) ∧ cP 20 = (1, 0) ∧ cP 40 = (0, 1) ∧ cP 104 = (-1, 0) ∧ mulP (cP 15) (cP 20) = (0, -1) := by
  decide +kernel

end RH.ThesisCh7.Closing
