import Mathlib

/-!
# The two-log bound: the clock matrix and its factorisation

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §1, §4. For `b₁, b₂ ≥ 1` and `Λ = b₁ log 2 − b₂ log 3`, the clock
entry `(r b₂ + s b₁)^k 2^{lr} 3^{ls}` is an integer, and it is `b₂^k` times the interpolation entry `w^k e^{l log 2 · w}` at
the point `w = r + s b₁/b₂`, times the factor `e^{−lsΛ/b₂}`, which is near 1 when `Λ` is small (`clock_entry_eq`).

* `clockEntry`: the integer entry.
* `clockPoint`: the point `w = r + s b₁/b₂`.
* `clockFun`: the function `z ↦ z^k e^{l log 2 · z}`.
* `clock_entry_eq`: the factorisation.
* `clock_factor_sub_one_le`: `|e^{−lsΛ/b₂} − 1| ≤ e^{ls|Λ|/b₂} − 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoLogs

open Complex

/-- The integer clock entry `(r b₂ + s b₁)^k 2^{lr} 3^{ls}`. -/
def clockEntry (b₁ b₂ k l r s : ℕ) : ℤ := ((r * b₂ + s * b₁ : ℕ) : ℤ) ^ k * (2 : ℤ) ^ (l * r) * (3 : ℤ) ^ (l * s)

/-- The interpolation point `w = r + s b₁/b₂`. -/
def clockPoint (b₁ b₂ r s : ℕ) : ℝ := r + s * ((b₁ : ℝ) / b₂)

/-- The clock function `z ↦ z^k e^{l log 2 · z}`. -/
def clockFun (k l : ℕ) (z : ℂ) : ℂ := z ^ k * Complex.exp (l * (Real.log 2 : ℂ) * z)

/-- The linear form `Λ = b₁ log 2 − b₂ log 3`. -/
def twoLog (b₁ b₂ : ℕ) : ℝ := b₁ * Real.log 2 - b₂ * Real.log 3

theorem clockFun_differentiable (k l : ℕ) : Differentiable ℂ (clockFun k l) := by
  unfold clockFun
  fun_prop

/-- `a^n = e^{n log a}` in `ℂ` for a positive integer `a`. -/
theorem cexp_nat_mul_log (a n : ℕ) (ha : 0 < a) :
    Complex.exp ((n : ℂ) * (Real.log a : ℂ)) = (a : ℂ) ^ n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast ha)]
  push_cast
  rfl

/-- **The factorisation of the clock entry**: `(r b₂ + s b₁)^k 2^{lr} 3^{ls} = b₂^k · w^k e^{l log 2 · w} · e^{−lsΛ/b₂}` with
`w = r + s b₁/b₂`. -/
theorem clock_entry_eq (b₁ b₂ k l r s : ℕ) (hb₂ : 0 < b₂) :
    ((clockEntry b₁ b₂ k l r s : ℤ) : ℂ) =
      (b₂ : ℂ) ^ k * clockFun k l (clockPoint b₁ b₂ r s) *
        Complex.exp (-((l * s : ℕ) : ℂ) * (twoLog b₁ b₂ : ℂ) / b₂) := by
  have hb : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
  have hbR : (b₂ : ℝ) ≠ 0 := by exact_mod_cast hb₂.ne'
  unfold clockEntry clockFun clockPoint twoLog
  push_cast
  -- the polynomial part
  have hpoly : (b₂ : ℂ) ^ k * ((r : ℂ) + (s : ℂ) * ((b₁ : ℂ) / b₂)) ^ k = ((r : ℂ) * b₂ + s * b₁) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  -- the exponential part
  have hexp : Complex.exp ((l : ℂ) * (Real.log 2 : ℂ) * ((r : ℂ) + (s : ℂ) * ((b₁ : ℂ) / b₂))) *
      Complex.exp (-((l : ℂ) * s) * ((b₁ : ℂ) * (Real.log 2 : ℂ) - (b₂ : ℂ) * (Real.log 3 : ℂ)) / b₂) =
      (2 : ℂ) ^ (l * r) * (3 : ℂ) ^ (l * s) := by
    rw [← Complex.exp_add]
    have e : (l : ℂ) * (Real.log 2 : ℂ) * ((r : ℂ) + (s : ℂ) * ((b₁ : ℂ) / b₂)) +
        -((l : ℂ) * s) * ((b₁ : ℂ) * (Real.log 2 : ℂ) - (b₂ : ℂ) * (Real.log 3 : ℂ)) / b₂ =
        ((l * r : ℕ) : ℂ) * (Real.log ((2 : ℕ) : ℝ) : ℂ) + ((l * s : ℕ) : ℂ) * (Real.log ((3 : ℕ) : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_add, cexp_nat_mul_log 2 (l * r) (by norm_num), cexp_nat_mul_log 3 (l * s) (by norm_num)]
    push_cast
    ring
  calc ((r : ℂ) * b₂ + s * b₁) ^ k * 2 ^ (l * r) * 3 ^ (l * s)
      = ((b₂ : ℂ) ^ k * ((r : ℂ) + (s : ℂ) * ((b₁ : ℂ) / b₂)) ^ k) *
          (Complex.exp ((l : ℂ) * (Real.log 2 : ℂ) * ((r : ℂ) + (s : ℂ) * ((b₁ : ℂ) / b₂))) *
            Complex.exp (-((l : ℂ) * s) * ((b₁ : ℂ) * (Real.log 2 : ℂ) - (b₂ : ℂ) * (Real.log 3 : ℂ)) / b₂)) := by
        rw [hpoly, hexp]
        ring
    _ = _ := by ring

/-- **The factor is near 1**: `|e^{−lsΛ/b₂} − 1| ≤ e^{ls|Λ|/b₂} − 1`. -/
theorem clock_factor_sub_one_le (b₁ b₂ l s : ℕ) (hb₂ : 0 < b₂) :
    ‖Complex.exp (-((l * s : ℕ) : ℂ) * (twoLog b₁ b₂ : ℂ) / b₂) - 1‖ ≤
      Real.exp ((l * s : ℕ) * |twoLog b₁ b₂| / b₂) - 1 := by
  set x : ℝ := -((l * s : ℕ) : ℝ) * twoLog b₁ b₂ / b₂
  have hx : (-((l * s : ℕ) : ℂ) * (twoLog b₁ b₂ : ℂ) / b₂) = (x : ℂ) := by
    simp only [x]
    push_cast
    ring
  rw [hx, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hax : |x| = ((l * s : ℕ) : ℝ) * |twoLog b₁ b₂| / b₂ := by
    simp only [x]
    rw [abs_div, abs_mul, abs_neg, Nat.abs_cast, Nat.abs_cast]
  rw [← hax]
  -- |e^x − 1| ≤ e^{|x|} − 1
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  · rw [abs_of_nonpos h]
    have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos (by linarith)]
    have h2 : 1 - Real.exp x ≤ Real.exp (-x) - 1 := by
      have := Real.add_one_le_exp (-x)
      have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x, Real.exp_pos (-x)]
    linarith

end RH.TwoLogs
