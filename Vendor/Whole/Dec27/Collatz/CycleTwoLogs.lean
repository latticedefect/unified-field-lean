import Vendor.Whole.Dec27.Collatz.CycleLog
import Vendor.Whole.Dec27.TwoLogs.Bound

/-!
# A Collatz cycle under the two-log bound

Tom, 2026-12-27: "build the two-log bound on the clock determinants". `RH.TwoLogs.twoLog_lower`: for all `b₁, b₂ ≥ 1`,
`|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`, `L = max(41, ⌈log max(b₁, b₂)⌉)`. On a cycle of `K` steps, `m` of them odd, the linear
form `Λ = K log 2 − m log 3` is positive (`RH.Collatz.logForm_pos`) and is that form (`logForm_eq_twoLog`), so
(`RH.Collatz.cycle_least_of_logForm_ge`) every lower bound `n₀` of the cycle has

  `3n₀ + 1 ≤ 2m · exp(3·10⁶ L⁴)`,   `L = max(41, ⌈log K⌉)`   (`cycle_least_twoLogs`).

The least element of a cycle is at most `m e^{C (log K)⁴}`: quasi-polynomial in `K`, against `m 2^{o(K)}` from abc
(`RH.Collatz.cycle_least_le_abc`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.TwoLogs

theorem logForm_eq_twoLog (K m : ℕ) : logForm K m = twoLog K m := rfl

/-- On a cycle `m ≤ K`, so `max(K, m) = K`. -/
theorem oddSteps_card_le (n K : ℕ) : (oddSteps n K).card ≤ K := by
  unfold oddSteps
  exact (card_filter_le _ _).trans (by simp)

/-- **The least element of a Collatz cycle under the two-log bound.** For a closed orbit of a positive `n` with `K ≥ 1`
steps, `m` of them odd, every lower bound `n₀` of the orbit has `3n₀ + 1 ≤ 2m · exp(3·10⁶ L⁴)`,
`L = max(41, ⌈log max(K, m)⌉) = max(41, ⌈log K⌉)`. -/
theorem cycle_least_twoLogs {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    ((3 * n₀ + 1 : ℕ) : ℝ) ≤
      2 * (oddSteps n K).card * exp (3000000 * (twoLogL K (oddSteps n K).card : ℝ) ^ 4) := by
  have hm := (three_pow_lt_two_pow hn hK0 hK).1.card_pos
  have hpos := logForm_pos hn hK0 hK
  have hb := twoLog_lower K (oddSteps n K).card hK0 hm
  set ε := exp (-(3000000 * (twoLogL K (oddSteps n K).card : ℝ) ^ 4)) with hεdef
  have hε0 : 0 < ε := exp_pos _
  have hε : ε ≤ logForm K (oddSteps n K).card := by
    have hpos' : 0 < twoLog K (oddSteps n K).card := hpos
    rw [abs_of_pos hpos'] at hb
    exact hb
  have h := cycle_least_of_logForm_ge hn hK0 hK h₀ hε0 hε
  -- (3n₀ + 1) ε ≤ m (1 + ε) ≤ 2m, and 1/ε = exp(3·10⁶ L⁴)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact exp_le_one_iff.2 (by nlinarith [sq_nonneg ((twoLogL K (oddSteps n K).card : ℝ) ^ 2)])
  have hm0 : (0 : ℝ) ≤ (oddSteps n K).card := Nat.cast_nonneg _
  have h2 : ((3 * n₀ + 1 : ℕ) : ℝ) * ε ≤ 2 * (oddSteps n K).card := by nlinarith
  have hinv : exp (3000000 * (twoLogL K (oddSteps n K).card : ℝ) ^ 4) * ε = 1 := by
    rw [hεdef, ← exp_add]
    simp
  calc ((3 * n₀ + 1 : ℕ) : ℝ) = ((3 * n₀ + 1 : ℕ) : ℝ) * ε * exp (3000000 * (twoLogL K (oddSteps n K).card : ℝ) ^ 4) := by
        rw [mul_assoc, mul_comm ε, hinv, mul_one]
    _ ≤ 2 * (oddSteps n K).card * exp (3000000 * (twoLogL K (oddSteps n K).card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le

end RH.Collatz
