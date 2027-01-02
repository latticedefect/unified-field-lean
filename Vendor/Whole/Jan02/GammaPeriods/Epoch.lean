import Vendor.Whole.Jan01.LerchPort.OddValues
import Vendor.Whole.Jan01.EpochTwist.Period

/-!
# The period of the Schwarzschild epoch is an L-value

Tom, 2027-01-02: "Write it now".

`ChowlaSelberg.lean` has every discriminant below `−4`. This is `−4`, the Gaussian integers, by hand: `y² = x³ − x`, the Schwarzschild
epoch, has `ℤ[i]` for its multiplications.

* **`epochPeriod_eq`**: `Ω = 2√π · exp L′(χ₄, 0)`, with `Ω = Γ(¼)²/√(2π)` the tree's `RH.EpochTwist.epochPeriod`.
* **`ellK_eq_exp`**: the flat aeon's conformal length is `√(π/2) · exp L′(χ₄, 0)`.

That `Ω` is the period integral of the curve is OpenAI's `period_beta`, in the port, and is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GammaPeriods

open scoped Real

/-- `exp L′(χ₄, 0) = Γ(¼)²/(2π√2)`. -/
theorem exp_deriv_chi4 :
    Complex.exp (deriv (ZMod.LFunction RH.Lerch.chi4) 0) = ((Real.Gamma (1 / 4) ^ 2 / (2 * π * √2) : ℝ) : ℂ) := by
  have hg : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi := Real.pi_pos
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [RH.Lerch.odd_four.deriv, ← Complex.ofReal_exp, Real.exp_log (by positivity)]

/-- **The epoch's period is an L-value**: `Ω = 2√π · exp L′(χ₄, 0)`. -/
theorem epochPeriod_eq :
    (RH.EpochTwist.epochPeriod : ℂ) = 2 * ((√π : ℝ) : ℂ) * Complex.exp (deriv (ZMod.LFunction RH.Lerch.chi4) 0) := by
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have h : RH.EpochTwist.epochPeriod = 2 * √π * (Real.Gamma (1 / 4) ^ 2 / (2 * π * √2)) := by
    rw [RH.EpochTwist.epochPeriod, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_iff (by positivity)]
    have h3 : 2 * √π * (Real.Gamma (1 / 4) ^ 2 / (2 * π * √2)) * (√2 * √π) =
        (√π * √π) / π * Real.Gamma (1 / 4) ^ 2 := by
      have := Real.pi_pos
      field_simp
    rw [h3, hs, div_self Real.pi_ne_zero, one_mul]
  rw [exp_deriv_chi4, h]
  push_cast
  ring

/-- **The flat aeon's length is the same L-value**: `K(½) = √(π/2) · exp L′(χ₄, 0)`. -/
theorem ellK_eq_exp :
    (RH.TwistedTime.ellK : ℂ) = ((√π / √2 : ℝ) : ℂ) * Complex.exp (deriv (ZMod.LFunction RH.Lerch.chi4) 0) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h2c : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have h := epochPeriod_eq
  rw [RH.EpochTwist.omega_eq_two_sqrt_two_ellK] at h
  push_cast at h ⊢
  rw [div_mul_eq_mul_div, eq_div_iff h2c]
  linear_combination h / 2

end RH.GammaPeriods
