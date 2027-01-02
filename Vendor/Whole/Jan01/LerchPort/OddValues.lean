import Vendor.Whole.Jan01.LerchPort.OddJoin

/-!
# The derivative at `0` of an odd L-function: Gamma at the fractions

Tom, 2027-01-01: "like quick wins". `RH.Lerch.Stark` has the even characters (`L′(χ₅, 0) = log φ`) and lists the odd ones as waiting for
the odd half of Lerch's formula. With `RH.Lerch.lerch_formula` they follow.

* **`hasDerivAt_LFunction_odd`**: `L′(Φ, 0) = −L(Φ, 0) log N + ∑_j Φ(j) log Γ(j/N)` for every odd periodic `Φ`.
* `LFunction_chi4_zero`: `L(χ₄, 0) = ½`.
* **`odd_four`**: `L′(χ₄, 0) = log(Γ(¼)² / (2π√2))`, for the character of the Gaussian integers.

An even character gives a unit (`φ` at 5, `1 + √2` at 8); this odd one gives `Γ(¼)²`, the period of the square lattice's curve
up to algebraic numbers and `π`.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology HurwitzZeta
open scoped Real

namespace RH.Lerch

/-- **The derivative at `0` of the L-function of an odd periodic function.** -/
theorem hasDerivAt_LFunction_odd {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : Φ.Odd) :
    HasDerivAt (ZMod.LFunction Φ)
      (-(ZMod.LFunction Φ 0) * Complex.log N + ∑ j : ZMod N, Φ j * (Real.log (Real.Gamma ((j.val : ℝ) / N)) : ℂ)) 0 := by
  have h0 : Φ 0 = 0 := by
    have h := hΦ 0
    rw [neg_zero] at h
    have h2 : (2 : ℂ) * Φ 0 = 0 := by linear_combination h
    simpa using h2
  have hs : ∑ j : ZMod N, Φ j = 0 := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod N)) Φ
    have h1 : ∑ j : ZMod N, Φ (-j) = -∑ j : ZMod N, Φ j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hΦ j
    have h2 : ∑ j : ZMod N, Φ (-j) = ∑ j : ZMod N, Φ j := h
    have h3 : (2 : ℂ) * ∑ j : ZMod N, Φ j = 0 := by linear_combination h1 - h2
    simpa using h3
  refine (hasDerivAt_LFunction_zero Φ h0).congr_deriv ?_
  congr 1
  have h4 : ∀ j : ZMod N, Φ j * ((Real.log (Real.Gamma ((j.val : ℝ) / N)) - Real.log (2 * π) / 2 : ℝ) : ℂ) =
      Φ j * (Real.log (Real.Gamma ((j.val : ℝ) / N)) : ℂ) - Φ j * ((Real.log (2 * π) / 2 : ℝ) : ℂ) := fun j ↦ by
    push_cast; ring
  rw [Finset.sum_congr rfl fun j _ ↦ h4 j, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]

/-- The table of `(−4/·)`. -/
def tab4 : Fin 4 → ℤ := ![0, 1, 0, -1]

/-- The odd character mod 4. -/
def chi4 : ZMod 4 → ℂ := fun j ↦ ((tab4 j : ℤ) : ℂ)

theorem tab4_neg : ∀ j : Fin 4, tab4 (-j) = -tab4 j := by decide

theorem chi4_odd : chi4.Odd := fun j ↦ by
  have h : ((tab4 (-j) : ℤ) : ℂ) = ((-tab4 j : ℤ) : ℂ) := congrArg _ (tab4_neg j)
  rw [Int.cast_neg] at h
  exact h

theorem sum_zmod4 (f : ZMod 4 → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

theorem chi4_values : chi4 0 = 0 ∧ chi4 1 = 1 ∧ chi4 2 = 0 ∧ chi4 3 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((tab4 0 : ℤ) : ℂ) = 0; norm_num [tab4]
  · show ((tab4 1 : ℤ) : ℂ) = 1; norm_num [tab4]
  · show ((tab4 2 : ℤ) : ℂ) = 0; simp [tab4]
  · show ((tab4 3 : ℤ) : ℂ) = -1; simp [tab4]

/-- `L(χ₄, 0) = ½`. -/
theorem LFunction_chi4_zero : ZMod.LFunction chi4 0 = 1 / 2 := by
  obtain ⟨c0, c1, c2, c3⟩ := chi4_values
  have v1 : ((1 : ZMod 4).val : ℝ) / (4 : ℕ) = 1 / 4 := by
    rw [show (1 : ZMod 4).val = 1 from rfl]; norm_num
  have v3 : ((3 : ZMod 4).val : ℝ) / (4 : ℕ) = 3 / 4 := by
    rw [show (3 : ZMod 4).val = 3 from rfl]; norm_num
  have h1 := hurwitzZeta_at_zero (a := 1 / 4) ⟨by norm_num, by norm_num⟩
  have h3 := hurwitzZeta_at_zero (a := 3 / 4) ⟨by norm_num, by norm_num⟩
  rw [ZMod.LFunction, sum_zmod4, c0, c1, c2, c3, ZMod.toAddCircle_apply (1 : ZMod 4), ZMod.toAddCircle_apply (3 : ZMod 4), v1, v3, h1, h3]
  simp only [neg_zero, cpow_zero, one_mul, zero_mul, zero_add, add_zero]
  push_cast
  ring

/-- **The odd character of the Gaussian integers**: `L′(χ₄, 0) = log(Γ(¼)² / (2π√2))`. -/
theorem odd_four : HasDerivAt (ZMod.LFunction chi4) (Real.log (Real.Gamma (1 / 4) ^ 2 / (2 * π * √2)) : ℂ) 0 := by
  obtain ⟨c0, c1, c2, c3⟩ := chi4_values
  refine (hasDerivAt_LFunction_odd chi4 chi4_odd).congr_deriv ?_
  have v1 : ((1 : ZMod 4).val : ℝ) / (4 : ℕ) = 1 / 4 := by
    rw [show (1 : ZMod 4).val = 1 from rfl]; norm_num
  have v3 : ((3 : ZMod 4).val : ℝ) / (4 : ℕ) = 3 / 4 := by
    rw [show (3 : ZMod 4).val = 3 from rfl]; norm_num
  rw [LFunction_chi4_zero, sum_zmod4, c0, c1, c2, c3, v1, v3]
  have g1 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have g3 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi := Real.pi_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  have hr : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = π * √2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring, Real.sin_pi_div_four] at h
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [h, div_eq_iff (by positivity)]
    linear_combination -(π / 2) * hs
  have hl : Real.log (Real.Gamma (1 / 4)) + Real.log (Real.Gamma (3 / 4)) = Real.log π + Real.log √2 := by
    rw [← Real.log_mul g1.ne' g3.ne', hr, Real.log_mul hpi.ne' h2.ne']
  have h4 : Complex.log ((4 : ℕ) : ℂ) = ((2 * Real.log 2 : ℝ) : ℂ) := by
    rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hR : -(1 / 2) * (2 * Real.log 2) + (Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4))) =
      Real.log (Real.Gamma (1 / 4) ^ 2 / (2 * π * √2)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) h2.ne',
      Real.log_mul (by norm_num) hpi.ne']
    push_cast
    linarith
  rw [h4, ← hR]
  push_cast
  ring

end RH.Lerch
