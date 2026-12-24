import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace R35.Cross.Patch

/-- The twelve temporal face scores can have total absolute value up to
12 times 3/50. Averaging over a simultaneous sign reversal yields cosh. -/
def coshErrorSharp : Prop := ∀ {t : ℝ}, |t| ≤ 18/25 → Real.cosh t - 1 ≤ (53/100) * t^2

theorem cosh_error_sharp : coshErrorSharp := by
  intro t ht
  have he (x : ℝ) (hx : |x| ≤ 18/25) :
      Real.exp x ≤ 1 + x + (53/100) * x^2 + x^3/6 := by
    have h := (le_abs_self _).trans
      (Real.exp_bound (hx.trans (by norm_num)) (show 0 < 4 by decide))
    rw [show |x|^4 = (x^2)^2 by rw [← sq_abs x]; ring] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have hh0 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh0
    have hh := mul_le_mul_of_nonneg_right hh0 (sq_nonneg x)
    linarith only [h, hh, sq_nonneg x]
  rw [Real.cosh_eq]
  linarith only [he t ht, he (-t) (by rwa [abs_neg])]

end R35.Cross.Patch
