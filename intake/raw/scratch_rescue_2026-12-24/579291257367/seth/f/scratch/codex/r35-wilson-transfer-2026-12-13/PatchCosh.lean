import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace R35.Cross.Patch

/-- The twelve temporal face scores can have total absolute value up to
12 times 3/50. Averaging over a simultaneous sign reversal yields cosh. -/
def coshError : Prop := ∀ {t : ℝ}, |t| ≤ 18/25 → Real.cosh t - 1 ≤ (2/3) * t^2

theorem cosh_error : coshError := by
  intro t ht
  have he (x : ℝ) (hx : |x| ≤ 18/25) :
      Real.exp x ≤ 1 + x + (2/3) * x^2 := by
    have h := (le_abs_self _).trans
      (Real.exp_bound (hx.trans (by norm_num)) (show 0 < 3 by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ] at h
    have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    linarith only [h, hh, sq_nonneg x]
  rw [Real.cosh_eq]
  linarith only [he t ht, he (-t) (by rwa [abs_neg])]

end R35.Cross.Patch
