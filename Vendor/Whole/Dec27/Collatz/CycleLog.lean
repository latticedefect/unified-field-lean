import Vendor.Whole.Dec27.Collatz.CycleGap

/-!
# The linear form `K log 2 − m log 3` of a Collatz cycle

A closed orbit of the Collatz map with `K` steps, `m` of them odd, has `3^m < 2^K`
(`RH.Collatz.three_pow_lt_two_pow`), so its linear form in two logarithms `Λ = K log 2 − m log 3` is positive
(`logForm_pos`). The gap of the cycle (`RH.Collatz.cycle_gap`) reads, in `Λ`,

  `(3n₀ + 1) · Λ ≤ m · (1 + Λ)`                                              (`cycle_least_logForm`),

from `2^K − 3^m = 2^K (1 − e^{−Λ})` and `1 − e^{−Λ} ≥ Λ / (1 + Λ)`. So every lower bound `ε ≤ Λ` gives
`(3n₀ + 1) ε ≤ m (1 + ε)` (`cycle_least_of_logForm_ge`): a lower bound for the linear form in `log 2` and `log 3`
is a bound on the least element of a cycle. A bound `Λ ≥ C K^{−μ}` makes the least element at most polynomial in `K`.
-/

set_option autoImplicit false

namespace RH.Collatz

open Finset Real

/-- The linear form in two logarithms of `K` steps with `m` odd ones. -/
noncomputable def logForm (K m : ℕ) : ℝ := K * log 2 - m * log 3

theorem exp_logForm (K m : ℕ) : exp (logForm K m) = (2 : ℝ) ^ K / 3 ^ m := by
  rw [logForm, exp_sub, ← log_pow, ← log_pow, exp_log (by positivity), exp_log (by positivity)]

/-- `Λ > 0` exactly when `3^m < 2^K`. -/
theorem logForm_pos_iff (K m : ℕ) : 0 < logForm K m ↔ 3 ^ m < 2 ^ K := by
  rw [← exp_lt_exp, exp_zero, exp_logForm, one_lt_div (by positivity)]
  exact_mod_cast Iff.rfl

/-- **The linear form of a cycle is positive.** -/
theorem logForm_pos {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    0 < logForm K (oddSteps n K).card :=
  (logForm_pos_iff _ _).2 (three_pow_lt_two_pow hn hK0 hK).2

/-- `Λ · 3^m ≤ 2^K − 3^m`, from `1 + Λ ≤ e^Λ = 2^K/3^m`. -/
theorem logForm_mul_le (K m : ℕ) :
    logForm K m * (3 : ℝ) ^ m ≤ (2 ^ K - 3 ^ m : ℝ) := by
  have he := exp_logForm K m
  have h1 : 1 + logForm K m ≤ exp (logForm K m) := by linarith [add_one_le_exp (logForm K m)]
  rw [he, le_div_iff₀ (by positivity)] at h1
  linarith

/-- **The gap of a cycle in its linear form**: `(3n₀ + 1) Λ ≤ m (1 + Λ)`, `Λ = K log 2 − m log 3`, for every lower
bound `n₀` of a closed orbit with `K ≥ 1` steps, `m` of them odd. -/
theorem cycle_least_logForm {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    ((3 * n₀ + 1 : ℕ) : ℝ) * logForm K (oddSteps n K).card ≤
      (oddSteps n K).card * (1 + logForm K (oddSteps n K).card) := by
  have hpos := logForm_pos hn hK0 hK
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have hgap := cycle_gap hn hK h₀
  generalize (oddSteps n K).card = m at hpos hlt hgap ⊢
  set L := logForm K m with hL
  have hmul := logForm_mul_le K m
  rw [← hL] at hmul
  -- the gap in ℝ: (3n₀ + 1)(2^K − 3^m) ≤ m 2^K
  have hgapR : ((3 * n₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K - 3 ^ m) ≤ m * (2 : ℝ) ^ K := by
    have hle : 3 ^ m ≤ 2 ^ K := hlt.le
    have := (Nat.cast_le (α := ℝ)).2 hgap
    push_cast [Nat.cast_sub hle] at this ⊢
    linarith
  -- from L 3^m ≤ 2^K − 3^m: L 2^K ≤ (1 + L)(2^K − 3^m)
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have hkey : L * (2 : ℝ) ^ K ≤ (1 + L) * ((2 : ℝ) ^ K - 3 ^ m) := by nlinarith
  have hA : (0 : ℝ) ≤ ((3 * n₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  -- (3n₀+1) L 2^K ≤ (1+L)(3n₀+1)(2^K − 3^m) ≤ (1+L) m 2^K
  have h4 : ((3 * n₀ + 1 : ℕ) : ℝ) * L * (2 : ℝ) ^ K ≤ m * (1 + L) * (2 : ℝ) ^ K := by
    calc ((3 * n₀ + 1 : ℕ) : ℝ) * L * (2 : ℝ) ^ K = ((3 * n₀ + 1 : ℕ) : ℝ) * (L * (2 : ℝ) ^ K) := by ring
      _ ≤ ((3 * n₀ + 1 : ℕ) : ℝ) * ((1 + L) * ((2 : ℝ) ^ K - 3 ^ m)) :=
          mul_le_mul_of_nonneg_left hkey hA
      _ = (1 + L) * (((3 * n₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K - 3 ^ m)) := by ring
      _ ≤ (1 + L) * (m * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hgapR (by linarith)
      _ = m * (1 + L) * (2 : ℝ) ^ K := by ring
  exact le_of_mul_le_mul_right h4 h2

/-- **A lower bound for the linear form bounds the cycle.** If `0 < ε ≤ K log 2 − m log 3` for a closed orbit with `K ≥ 1`
steps, `m` of them odd, then every lower bound `n₀` of the orbit has `(3n₀ + 1) ε ≤ m (1 + ε)`. -/
theorem cycle_least_of_logForm_ge {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) {ε : ℝ} (hε : 0 < ε)
    (hεL : ε ≤ logForm K (oddSteps n K).card) :
    ((3 * n₀ + 1 : ℕ) : ℝ) * ε ≤ (oddSteps n K).card * (1 + ε) := by
  have h := cycle_least_logForm hn hK0 hK h₀
  generalize (oddSteps n K).card = m at h hεL ⊢
  set L := logForm K m
  have hA : (0 : ℝ) ≤ ((3 * n₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- t ↦ t/(1+t) is increasing: A ε (1 + L) ≤ A L (1 + ε) ≤ m (1 + L)(1 + ε)
  have h1 : ((3 * n₀ + 1 : ℕ) : ℝ) * ε * (1 + L) ≤ ((3 * n₀ + 1 : ℕ) : ℝ) * L * (1 + ε) := by
    nlinarith
  have h2 : ((3 * n₀ + 1 : ℕ) : ℝ) * L * (1 + ε) ≤ m * (1 + L) * (1 + ε) := by
    nlinarith
  have hL1 : 0 < 1 + L := by linarith
  nlinarith

end RH.Collatz
