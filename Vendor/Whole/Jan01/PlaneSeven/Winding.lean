import Vendor.Whole.Jan01.PlaneSeven.WilsonValues
import Vendor.Whole.Jan01.PlaneSeven.Stairs

/-!
# Round and round a loop of the `−7` curve: the colours come back, the Wilson loop never does

Tom, 2027-01-01: "it doesn't stop", "okay what about the wilson loops".

Go `n` times round a loop of cell 12. As a turn in `SU(2)` (`toTurn`) it is `Uⁿ`, and the value of its Wilson loop is half the trace, `W(Uⁿ)`.

* `wind_value`: `W(Uⁿ) = Vₙ / (2 · √2ⁿ)` with the whole numbers `V₀ = 2`, `V₁ = t`, `Vₙ₊₂ = t Vₙ₊₁ − 2 Vₙ`, `t = ±1` the trace of the loop.
* **`wind_defect`**: `1 − W(Uⁿ)² = 7 uₙ² / (4 · 2ⁿ)`, where `uₙ` is a whole number, odd for every `n ≥ 1` (`odd_u`).
* **`never_round`**: so `W(Uⁿ)² < 1` for every `n ≥ 1`, and `Uⁿ` is never `1`: the turn does not come round, however often one goes.
* **`colours_round`**: the seven colours do: three times `−λ`, or six times `λ`, is the identity on them.

So it is Penrose's staircase again (`Stairs.lean`): seen in the colours it closes, in the group of the turns it does not, and what is missing is 7 times an odd square over a power of two.

**Triviality.** `Vₙ² + 7uₙ² = 4 · 2ⁿ` is the norm of `2λⁿ` in `ℤ[λ]`, and `uₙ` is odd because its recursion is `uₙ₊₂ ≡ uₙ₊₁` modulo 2. The numbers with `uₙ = ±1` are those of
Ramanujan's equation `x² + 7 = 2ᵐ`; that there are only five is Nagell's theorem and is not used or proved here.

**Not here.** Wilson loops of the lattice theory in four dimensions, or the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta StatementsV3 Matrix
open scoped Quaternion

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-- `V₀ = 2`, `V₁ = t`, `Vₙ₊₂ = t Vₙ₊₁ − 2 Vₙ`. -/
def V (t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | n + 2 => t * V t (n + 1) - 2 * V t n

/-- `u₀ = 0`, `u₁ = 1`, `uₙ₊₂ = t uₙ₊₁ − 2 uₙ`. -/
def u (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * u t (n + 1) - 2 * u t n

/-- **`Vₙ² + 7 uₙ² = 4 · 2ⁿ`.** -/
theorem norm_Vu {t : ℤ} (ht : t ^ 2 = 1) : ∀ n, V t n ^ 2 + 7 * u t n ^ 2 = 4 * 2 ^ n ∧ V t (n + 1) * V t n + 7 * (u t (n + 1) * u t n) = 2 * t * 2 ^ n
  | 0 => by constructor <;> simp [V, u]; ring
  | n + 1 => by
    obtain ⟨h1, h2⟩ := norm_Vu ht n
    have h3 : V t (n + 1) ^ 2 + 7 * u t (n + 1) ^ 2 = 4 * 2 ^ (n + 1) := by
      cases n with
      | zero =>
        show t ^ 2 + 7 * 1 ^ 2 = 4 * 2 ^ (0 + 1)
        rw [ht]; norm_num
      | succ m =>
        obtain ⟨g1, g2⟩ := norm_Vu ht m
        show (t * V t (m + 1) - 2 * V t m) ^ 2 + 7 * (t * u t (m + 1) - 2 * u t m) ^ 2 = _
        have h1' : V t (m + 1) ^ 2 + 7 * u t (m + 1) ^ 2 = 4 * 2 ^ (m + 1) := h1
        rw [pow_succ] at h1' ⊢
        rw [pow_succ]
        linear_combination (V t (m + 1) ^ 2 + 7 * u t (m + 1) ^ 2 - 8 * 2 ^ m) * ht + h1' - 4 * t * g2 + 4 * g1
    refine ⟨h3, ?_⟩
    show (t * V t (n + 1) - 2 * V t n) * V t (n + 1) + 7 * ((t * u t (n + 1) - 2 * u t n) * u t (n + 1)) = _
    rw [pow_succ] at h3 ⊢
    linear_combination t * h3 - 2 * h2

/-- **`uₙ` is odd for every `n ≥ 1`.** -/
theorem odd_u {t : ℤ} (ht : t ^ 2 = 1) : ∀ n, Odd (u t (n + 1))
  | 0 => by simp [u]
  | n + 1 => by
    have hodd : Odd t := by
      rcases mul_self_eq_one_iff.1 ((sq t).symm.trans ht) with h | h <;> rw [h] <;> decide
    show Odd (t * u t (n + 1) - 2 * u t n)
    exact (hodd.mul (odd_u ht n)).sub_even (even_two_mul _)

/-- A `2 × 2` matrix solves its own quadratic equation. -/
theorem cayley (A : Matrix (Fin 2) (Fin 2) ℂ) : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hd : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  rw [hd, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The traces of the powers of an element of `SU(2)`: `tr Uⁿ⁺² = tr U · tr Uⁿ⁺¹ − tr Uⁿ`. -/
theorem trace_pow_step (U : SUN 2) (n : ℕ) : ((U : Matrix (Fin 2) (Fin 2) ℂ) ^ (n + 2)).trace =
    (U : Matrix (Fin 2) (Fin 2) ℂ).trace * ((U : Matrix (Fin 2) (Fin 2) ℂ) ^ (n + 1)).trace - ((U : Matrix (Fin 2) (Fin 2) ℂ) ^ n).trace := by
  have hd : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2
  have h := cayley (U : Matrix (Fin 2) (Fin 2) ℂ)
  rw [hd, one_smul] at h
  rw [show n + 2 = n + (1 + 1) from rfl, pow_add, pow_add, pow_one, h, mul_sub, mul_one, Matrix.mul_smul, ← pow_succ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

section cell

variable {x : Fin 4 → ℤ}

theorem loop_norm (hx : x ∈ shell 12 2) : nrd (emb x) = 2 := (nrd_emb12 x).trans (shell_norm hx)

/-- The turn of a loop of cell 12. -/
def loopTurn (hx : x ∈ shell 12 2) : SUN 2 := toTurn (a := 7) (b := 167) (by norm_num) (by norm_num) (emb x) (loop_norm hx)

theorem loop_trace (hx : x ∈ shell 12 2) : (loopTurn hx : Matrix (Fin 2) (Fin 2) ℂ).trace = (((trv 12 ⬝ᵥ x : ℤ) : ℝ) / √2 : ℝ) := by
  rw [loopTurn, turn_mat]
  have hr : ((emb x).re : ℝ) = ((trv 12 ⬝ᵥ x : ℤ) : ℝ) / 2 := by rw [re_emb12]; push_cast; rfl
  generalize √(2 : ℝ) = r
  apply Complex.ext
  · simp [Matrix.trace_fin_two, qmat, YMCentre.StrongCoupling.quatMat, hr]; ring
  · simp [Matrix.trace_fin_two, qmat, YMCentre.StrongCoupling.quatMat]

theorem trace_wind (hx : x ∈ shell 12 2) : ∀ n, ((loopTurn hx : Matrix (Fin 2) (Fin 2) ℂ) ^ n).trace = ((V (trv 12 ⬝ᵥ x) n : ℝ) / √2 ^ n : ℝ)
  | 0 => by simp [V]
  | 1 => by rw [pow_one, loop_trace]; simp [V]
  | n + 2 => by
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : √(2 : ℝ) ≠ 0 := by positivity
    rw [trace_pow_step, trace_wind hx (n + 1), trace_wind hx n, loop_trace, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    show _ = ((trv 12 ⬝ᵥ x * V (trv 12 ⬝ᵥ x) (n + 1) - 2 * V (trv 12 ⬝ᵥ x) n : ℤ) : ℝ) / √2 ^ (n + 2)
    push_cast
    rw [pow_add _ n 2, h2, pow_succ]
    field_simp
    rw [h2]
    ring

/-- **The Wilson value after `n` rounds.** -/
theorem wind_value (hx : x ∈ shell 12 2) (n : ℕ) : W (loopTurn hx ^ n) = V (trv 12 ⬝ᵥ x) n / (2 * √2 ^ n) := by
  rw [W, SubmonoidClass.coe_pow, trace_wind hx n, Complex.ofReal_re, div_div, mul_comm]

theorem trace_sq (hx : x ∈ shell 12 2) : (trv 12 ⬝ᵥ x) ^ 2 = 1 := by
  rcases loop_traces x hx with h | h <;> rw [h] <;> norm_num

/-- **What is missing after `n` rounds is 7 times a square**: `1 − W² = 7 uₙ² / (4 · 2ⁿ)`. -/
theorem wind_defect (hx : x ∈ shell 12 2) (n : ℕ) : 1 - W (loopTurn hx ^ n) ^ 2 = 7 * (u (trv 12 ⬝ᵥ x) n : ℝ) ^ 2 / (4 * 2 ^ n) := by
  have h2 : (√(2 : ℝ) ^ n) ^ 2 = 2 ^ n := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h := (norm_Vu (trace_sq hx) n).1
  have h' : (V (trv 12 ⬝ᵥ x) n : ℝ) ^ 2 + 7 * (u (trv 12 ⬝ᵥ x) n : ℝ) ^ 2 = 4 * 2 ^ n := by exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [wind_value, div_pow, mul_pow, h2]
  field_simp
  linarith

/-- **The Wilson loop never comes round**: after any number of rounds its value is strictly between `−1` and `1`, and the turn is not `1`. -/
theorem never_round (hx : x ∈ shell 12 2) (n : ℕ) : W (loopTurn hx ^ (n + 1)) ^ 2 < 1 ∧ loopTurn hx ^ (n + 1) ≠ 1 := by
  have h1 : W (loopTurn hx ^ (n + 1)) ^ 2 < 1 := by
    have h := wind_defect hx (n + 1)
    have hu : (u (trv 12 ⬝ᵥ x) (n + 1) : ℝ) ≠ 0 := by
      have := odd_u (trace_sq hx) n
      intro e
      rw [Int.cast_eq_zero.1 e] at this
      exact absurd this (by decide)
    have : 0 < 7 * (u (trv 12 ⬝ᵥ x) (n + 1) : ℝ) ^ 2 / (4 * 2 ^ (n + 1)) := by positivity
    linarith
  refine ⟨h1, fun e => ?_⟩
  rw [e] at h1
  have : W (1 : SUN 2) = 1 := by simp [W]
  rw [this] at h1
  norm_num at h1

end cell

/-- **The colours do come round**: three rounds of `−λ`, or six of `λ`, and not before. -/
theorem colours_round : loopColour (-⟨0, 1⟩) ^ 3 = 1 ∧ loopColour (-⟨0, 1⟩) ≠ 1 ∧ loopColour (-⟨0, 1⟩) ^ 2 ≠ 1 ∧
    loopColour ⟨0, 1⟩ ^ 6 = 1 ∧ ∀ k, 1 ≤ k → k < 6 → loopColour ⟨0, 1⟩ ^ k ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, fun k h1 h6 => ?_⟩
  interval_cases k <;> decide

end RH.PlaneSeven
