import Vendor.Whole.Dec27.TwoLogs.Clock

/-!
# The two-log bound: the elementary cases

`twoLog_liouville`: Liouville's floor `|b₁ log 2 − b₂ log 3| ≥ 1/max(2^{b₁}, 3^{b₂})`. `twoLog_abs_of_le`, `twoLog_abs_of_gt`: if
`b₁ ≤ b₂` or `b₁ > 2 b₂` then `|Λ| ≥ 1/3`. `twoLog_abs_of_small`: if `b₂ < b₁ < 72 L`, Liouville beats `exp(−3·10⁶ L⁴)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoLogs

open Real

/-! ## 1. Liouville's floor and the easy cases -/

theorem exp_twoLog (b₁ b₂ : ℕ) : exp (twoLog b₁ b₂) = (2 : ℝ) ^ b₁ / 3 ^ b₂ := by
  rw [twoLog, exp_sub, ← log_pow, ← log_pow, exp_log (by positivity), exp_log (by positivity)]

theorem two_pow_ne_three_pow' {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) : 2 ^ b₁ ≠ 3 ^ b₂ := by
  intro e
  have h2 : 2 ∣ 3 ^ b₂ := e ▸ dvd_pow_self 2 hb₁.ne'
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  omega

/-- **Liouville's floor**: `|b₁ log 2 − b₂ log 3| ≥ 1/max(2^{b₁}, 3^{b₂})` for `b₁ ≥ 1`. -/
theorem twoLog_liouville {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) :
    1 / max ((2 : ℝ) ^ b₁) ((3 : ℝ) ^ b₂) ≤ |twoLog b₁ b₂| := by
  have hne := two_pow_ne_three_pow' (b₂ := b₂) hb₁
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmax : max ((2 : ℝ) ^ b₁) ((3 : ℝ) ^ b₂) = 3 ^ b₂ := max_eq_right (by exact_mod_cast hlt.le)
    have h1 : (2 : ℝ) ^ b₁ + 1 ≤ 3 ^ b₂ := by exact_mod_cast hlt
    have hl : 1 + twoLog b₁ b₂ ≤ exp (twoLog b₁ b₂) := by linarith [add_one_le_exp (twoLog b₁ b₂)]
    rw [exp_twoLog, le_div_iff₀ (by positivity)] at hl
    rw [hmax, div_le_iff₀ (by positivity)]
    have : -twoLog b₁ b₂ ≤ |twoLog b₁ b₂| := neg_le_abs _
    nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) b₂]
  · have hmax : max ((2 : ℝ) ^ b₁) ((3 : ℝ) ^ b₂) = 2 ^ b₁ := max_eq_left (by exact_mod_cast hgt.le)
    have h1 : (3 : ℝ) ^ b₂ + 1 ≤ 2 ^ b₁ := by exact_mod_cast hgt
    have hl : 1 + -twoLog b₁ b₂ ≤ exp (-twoLog b₁ b₂) := by linarith [add_one_le_exp (-twoLog b₁ b₂)]
    rw [exp_neg, exp_twoLog, inv_div, le_div_iff₀ (by positivity)] at hl
    rw [hmax, div_le_iff₀ (by positivity)]
    have : twoLog b₁ b₂ ≤ |twoLog b₁ b₂| := le_abs_self _
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) b₁]

theorem log_three_half : (1 : ℝ) / 3 ≤ log 3 - log 2 := by
  rw [← log_div (by norm_num) (by norm_num)]
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  norm_num at h ⊢
  linarith

/-- `exp(−3·10⁶ L⁴) ≤ e^{−x}` whenever `x ≤ 3·10⁶ L⁴`. -/
theorem target_le_exp {L x : ℝ} (hx : x ≤ 3000000 * L ^ 4) : exp (-(3000000 * L ^ 4)) ≤ exp (-x) :=
  exp_le_exp.2 (by linarith)

/-- If `b₁ ≤ b₂` then `|Λ| ≥ 1/3`. -/
theorem twoLog_abs_of_le {b₁ b₂ : ℕ} (hb₂ : 0 < b₂) (h : b₁ ≤ b₂) : (1 : ℝ) / 3 ≤ |twoLog b₁ b₂| := by
  have h1 : (b₁ : ℝ) ≤ b₂ := by exact_mod_cast h
  have h2 : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  have hl2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have h3 := log_three_half
  have : twoLog b₁ b₂ ≤ -(1 / 3) := by
    unfold twoLog
    nlinarith
  rw [abs_of_neg (by linarith)]
  linarith

/-- If `2 b₂ < b₁` then `|Λ| ≥ 1/3`. -/
theorem twoLog_abs_of_gt {b₁ b₂ : ℕ} (h : 2 * b₂ < b₁) : (1 : ℝ) / 3 ≤ |twoLog b₁ b₂| := by
  have h1 : 2 * (b₂ : ℝ) + 1 ≤ b₁ := by exact_mod_cast h
  have hl2 : (0.69 : ℝ) ≤ log 2 := by have := Real.log_two_gt_d9; linarith
  have hl3 : log (3 : ℝ) ≤ 2 * log 2 := by
    rw [← log_rpow (by norm_num)]
    exact log_le_log (by norm_num) (by norm_num)
  have hb2 : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg _
  have : (1 : ℝ) / 3 ≤ twoLog b₁ b₂ := by
    unfold twoLog
    nlinarith
  rw [abs_of_pos (by linarith)]
  exact this

/-- If `b₂ < b₁ < 72 L` then Liouville's floor beats the target. -/
theorem twoLog_abs_of_small {b₁ b₂ L : ℕ} (hL : 41 ≤ L) (h21 : b₂ < b₁) (hsmall : b₁ < 72 * L) :
    exp (-(3000000 * (L : ℝ) ^ 4)) ≤ |twoLog b₁ b₂| := by
  have hb₁ : 0 < b₁ := by omega
  have hliou := twoLog_liouville (b₂ := b₂) hb₁
  have hmax : max ((2 : ℝ) ^ b₁) ((3 : ℝ) ^ b₂) ≤ (3 : ℝ) ^ b₁ := by
    apply max_le
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) b₁
    · exact pow_le_pow_right₀ (by norm_num) h21.le
  have h1 : 1 / (3 : ℝ) ^ b₁ ≤ |twoLog b₁ b₂| :=
    le_trans (one_div_le_one_div_of_le (by positivity) hmax) hliou
  have h2 : 1 / (3 : ℝ) ^ b₁ = exp (-(b₁ * log 3)) := by
    rw [exp_neg, ← log_pow, exp_log (by positivity), one_div]
  rw [h2] at h1
  refine le_trans (target_le_exp ?_) h1
  have hl3 : log (3 : ℝ) ≤ 1.1 := by have := Real.log_three_lt_d9; linarith
  have hb : (b₁ : ℝ) ≤ 72 * L := by exact_mod_cast hsmall.le
  have hL' : (41 : ℝ) ≤ L := by exact_mod_cast hL
  have hl30 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  have : (b₁ : ℝ) * log 3 ≤ 72 * L * 1.1 := mul_le_mul hb hl3 hl30 (by positivity)
  have hL4 : (L : ℝ) ^ 1 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [pow_one] at hL4
  linarith

end RH.TwoLogs
