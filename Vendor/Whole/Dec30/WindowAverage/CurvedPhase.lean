import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The window averages of Kuznetsov's kernels

Tom, 2026-12-30: "Close the even sector", "Regularise the even tail and the Eisenstein term together with a smooth window",
"prove this in lean" (the window averages).

Kuznetsov's formula predicts a family average over a window of spectral parameters: a Gaussian of width `H` about the wave's own
`t`. Every term of its Kloosterman side is a kernel whose phase moves with the spectral parameter, so the window replaces it by its
Gaussian average. `compute/pair_primes_2026-12-29/evenwindow.py` uses two such averages; this file proves the first and the
algebraic core of the second.

**What was there**, used by name: Mathlib's complex Gaussian integral `integral_cexp_quadratic`
(`∫ cexp (b x² + c x + d) = (π/−b)^{1/2} cexp (d − c²/(4b))` for `re b < 0`), `integrable_cexp_quadratic'`, and the complex
power and logarithm (`Complex.cpow_def`, `Complex.log_ofReal_mul`, `Complex.inv_cpow`, `Complex.cpow_neg`, `Complex.ofReal_cpow`).

* **`gaussian_curved_phase`**: `∫ exp(−s²/(2H²) + i(a s + b s²/2)) ds = (2πH²/(1 − i b H²))^{1/2} exp(−a²H²/(2(1 − i b H²)))`.
* **`window_curved_phase`**: the Gaussian average of `exp(i(a s + b s²/2))`, a phase that moves at the rate `a` and bends at the
  rate `b` across the window, is `(1 − i b H²)^{−1/2} exp(−a²H²/(2(1 − i b H²)))`. This is the J kernel's average (no turning
  point, its Liouville–Green phase to second order).
* **`window_linear_phase`**: with no bending, `exp(−a²H²/2)`: the first-order damping, which the even-sector computation tried
  first and which fails where the phase bends (against a numerical window average it was off by 0.14 at `t = 50`, `H = 3`).
* **`window_sin`**: the real form the computation uses, the average of `sin(φ + a s + b s²/2)`.
* **`window_char`**: the average of `exp(i k (α + σ Z))` over a standard Gaussian `Z` is `exp(i k α − k² σ²/2)`.
* **`airy_cubic_completion`**: `i (k³/3 + k α) − k² σ²/2 = i (κ³/3 + κ (α + σ⁴/4)) + σ⁶/12 + α σ²/2` at `k = κ − i σ²/2`. With
  `Ai(x) = (1/2π) ∫ exp(i(k³/3 + k x)) dk`, `window_char` under the integral and this completion of the cube give
  `E[Ai(α + σ Z)] = exp(σ⁶/12 + α σ²/2) Ai(α + σ⁴/4)` once the contour is moved from `Im k = 0` to `Im k = −σ²/2`.
* `AiryGaussianWindow`: that identity, as a named statement (Mathlib has no Airy function, and the contour shift is the analytic
  step). It is the K kernel's average across its turning point.

**Triviality.** `airy_cubic_completion` is a polynomial identity; `window_linear_phase` and `window_char` are special cases. The
analysis is `gaussian_curved_phase`, from Mathlib's Gaussian integral.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WindowAverage

open Real MeasureTheory
open Complex hiding exp continuous_exp

/-- `(r z)^s = r^s z^s` for `r > 0` real and `z ≠ 0`. -/
theorem ofReal_mul_cpow' {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def, if_neg (mul_ne_zero hr' hz), cpow_def, if_neg hr', cpow_def, if_neg hz,
    log_ofReal_mul hr hz, ofReal_log hr.le, add_mul, Complex.exp_add]

theorem one_sub_eq (b H : ℝ) : (1 - I * b * H ^ 2 : ℂ) = ((1 : ℝ) : ℂ) + ((-(b * H ^ 2) : ℝ) : ℂ) * I := by
  push_cast; ring

theorem one_sub_re (b H : ℝ) : (1 - I * b * H ^ 2 : ℂ).re = 1 := by
  rw [one_sub_eq, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

theorem one_sub_ne_zero (b H : ℝ) : (1 - I * b * H ^ 2 : ℂ) ≠ 0 := by
  intro h
  have := one_sub_re b H
  rw [h, zero_re] at this
  exact zero_ne_one this

/-- **The Gaussian integral of a curved phase.** -/
theorem gaussian_curved_phase {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    ∫ s : ℝ, cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2))
      = (2 * π * H ^ 2 / (1 - I * b * H ^ 2)) ^ (1 / 2 : ℂ) * cexp (-(a ^ 2 * H ^ 2) / (2 * (1 - I * b * H ^ 2))) := by
  set B : ℂ := ((-1 / (2 * H ^ 2) : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) * I with hB
  have hBre : B.re < 0 := by
    have : B.re = -1 / (2 * H ^ 2) := by
      rw [hB, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [this]
    have : 0 < 2 * H ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) this
  have hH0 : (H : ℂ) ≠ 0 := ofReal_ne_zero.mpr hH.ne'
  have hw := one_sub_ne_zero b H
  have e1 : ∀ s : ℝ, -(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2) = B * (s : ℂ) ^ 2 + I * a * s + 0 := by
    intro s; rw [hB]; push_cast; ring
  simp_rw [e1]
  rw [integral_cexp_quadratic hBre (I * a) 0]
  have hB' : B = -(1 - I * b * H ^ 2) / (2 * H ^ 2) := by rw [hB]; push_cast; field_simp; ring
  congr 1
  · congr 1
    rw [hB']
    field_simp
  · congr 1
    rw [hB']
    field_simp
    ring_nf
    rw [I_sq]
    ring

theorem arg_one_sub_ne_pi (b H : ℝ) : (1 - I * b * H ^ 2 : ℂ).arg ≠ π := by
  have h : |(1 - I * b * H ^ 2 : ℂ).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [one_sub_re]; norm_num))
  intro he
  rw [he, abs_of_pos Real.pi_pos] at h
  linarith [Real.pi_pos]

/-- **The window average of a curved phase**: over a Gaussian window of width `H`, `exp(i(a s + b s²/2))` averages to
`(1 − i b H²)^{−1/2} exp(−a²H²/(2(1 − i b H²)))`. -/
theorem window_curved_phase {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    ∫ s : ℝ, (((√(2 * π) * H)⁻¹ : ℝ) : ℂ) * cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2))
      = (1 - I * b * H ^ 2) ^ (-(1 / 2) : ℂ) * cexp (-(a ^ 2 * H ^ 2) / (2 * (1 - I * b * H ^ 2))) := by
  rw [integral_const_mul, gaussian_curved_phase hH a b, ← mul_assoc]
  congr 1
  have hw := one_sub_ne_zero b H
  have hpos : 0 < 2 * π * H ^ 2 := by positivity
  have e2 : (2 * π * H ^ 2 / (1 - I * b * H ^ 2) : ℂ) = ((2 * π * H ^ 2 : ℝ) : ℂ) * (1 - I * b * H ^ 2)⁻¹ := by
    push_cast; ring
  have e3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e2, ofReal_mul_cpow' hpos (inv_ne_zero hw), inv_cpow _ _ (arg_one_sub_ne_pi b H), cpow_neg, e3,
    ← ofReal_cpow hpos.le]
  have hs : (2 * π * H ^ 2) ^ (1 / 2 : ℝ) = √(2 * π) * H := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul' _ (sq_nonneg H), Real.sqrt_sq hH.le]
  rw [hs]
  have hne : (√(2 * π) * H : ℝ) ≠ 0 := by positivity
  have hne' : ((√(2 * π) * H : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hne
  rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hne, ofReal_one, one_mul]

/-- **With no bending**, the window average is `exp(−a²H²/2)`. -/
theorem window_linear_phase {H : ℝ} (hH : 0 < H) (a : ℝ) :
    ∫ s : ℝ, (((√(2 * π) * H)⁻¹ : ℝ) : ℂ) * cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s))
      = cexp (-(a ^ 2 * H ^ 2) / 2) := by
  have h := window_curved_phase hH a 0
  simp only [ofReal_zero, mul_zero, zero_mul, sub_zero, zero_div, add_zero, one_cpow, one_mul] at h
  rw [h]; congr 1; ring

/-- The curved phase under the Gaussian is integrable. -/
theorem integrable_curved {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    Integrable fun s : ℝ => cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2)) := by
  set B : ℂ := ((-1 / (2 * H ^ 2) : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) * I with hB
  have hBre : B.re < 0 := by
    have : B.re = -1 / (2 * H ^ 2) := by
      rw [hB, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [this]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have e1 : ∀ s : ℝ, -(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2) = B * (s : ℂ) ^ 2 + I * a * s + 0 := by
    intro s; rw [hB]; push_cast; ring
  simp_rw [e1]
  exact integrable_cexp_quadratic' hBre (I * a) 0

/-- **The real form**: over the window, `sin(φ + a s + b s²/2)` averages to the imaginary part of
`e^{iφ} (1 − i b H²)^{−1/2} exp(−a²H²/(2(1 − i b H²)))`. -/
theorem window_sin {H : ℝ} (hH : 0 < H) (φ a b : ℝ) :
    ∫ s : ℝ, (√(2 * π) * H)⁻¹ * Real.exp (-s ^ 2 / (2 * H ^ 2)) * Real.sin (φ + (a * s + b * s ^ 2 / 2))
      = (cexp (I * φ) * ((1 - I * b * H ^ 2) ^ (-(1 / 2) : ℂ) * cexp (-(a ^ 2 * H ^ 2) / (2 * (1 - I * b * H ^ 2))))).im := by
  rw [← window_curved_phase hH a b, ← integral_const_mul]
  have hint : Integrable fun s : ℝ => cexp (I * φ) * ((((√(2 * π) * H)⁻¹ : ℝ) : ℂ) *
      cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2))) :=
    ((integrable_curved hH a b).const_mul _).const_mul _
  have him := integral_im hint
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  congr 1
  ext s
  have e : cexp (I * φ) * ((((√(2 * π) * H)⁻¹ : ℝ) : ℂ) * cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2) + I * (a * s + b * s ^ 2 / 2)))
      = (((√(2 * π) * H)⁻¹ * Real.exp (-s ^ 2 / (2 * H ^ 2)) : ℝ) : ℂ) * cexp (((φ + (a * s + b * s ^ 2 / 2) : ℝ) : ℂ) * I) := by
    rw [ofReal_mul, ofReal_exp, mul_assoc, ← Complex.exp_add, ← mul_assoc, mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- **The characteristic function**: over a standard Gaussian `Z`, `exp(i k (α + σ Z))` averages to `exp(i k α − k² σ²/2)`. -/
theorem window_char (k α σ : ℝ) :
    ∫ z : ℝ, (((√(2 * π))⁻¹ : ℝ) : ℂ) * cexp (-(z : ℂ) ^ 2 / 2 + I * (k * (α + σ * z)))
      = cexp (I * k * α - (k * σ) ^ 2 / 2) := by
  have e : ∀ z : ℝ, (((√(2 * π))⁻¹ : ℝ) : ℂ) * cexp (-(z : ℂ) ^ 2 / 2 + I * (k * (α + σ * z)))
      = ((((√(2 * π) * 1)⁻¹ : ℝ) : ℂ) * cexp (-(z : ℂ) ^ 2 / (2 * (1 : ℝ) ^ 2) + I * ((k * σ : ℝ) * z))) * cexp (I * k * α) := by
    intro z
    rw [mul_one, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [e]
  rw [integral_mul_const, window_linear_phase one_pos (k * σ), ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **The algebraic core of the Airy window**: at `k = κ − i σ²/2`,
`i (k³/3 + k α) − k² σ²/2 = i (κ³/3 + κ (α + σ⁴/4)) + (σ⁶/12 + α σ²/2)`. -/
theorem airy_cubic_completion (κ α σ : ℂ) :
    I * ((κ - I * σ ^ 2 / 2) ^ 3 / 3 + (κ - I * σ ^ 2 / 2) * α) - (κ - I * σ ^ 2 / 2) ^ 2 * σ ^ 2 / 2
      = I * (κ ^ 3 / 3 + κ * (α + σ ^ 4 / 4)) + (σ ^ 6 / 12 + α * σ ^ 2 / 2) := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num
  ring_nf
  rw [I_sq, h3, h4]
  ring

/-- **The Airy–Gaussian window (named statement)**: for the Airy function `Ai`, the average of `Ai(α + σ Z)` over a standard
Gaussian `Z` is `exp(σ⁶/12 + α σ²/2) Ai(α + σ⁴/4)`. From `Ai(x) = (1/2π) ∫ exp(i(k³/3 + k x)) dk` it is `window_char` under the
integral, then `airy_cubic_completion` with the contour moved to `Im k = −σ²/2`; Mathlib has no Airy function. It averages the K
kernel of Kuznetsov's formula, Dunster's `Ai(α(r))`, across its turning point. -/
def AiryGaussianWindow (Ai : ℝ → ℝ) : Prop :=
  ∀ α σ : ℝ, ∫ z : ℝ, (√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2) * Ai (α + σ * z)
    = Real.exp (σ ^ 6 / 12 + α * σ ^ 2 / 2) * Ai (α + σ ^ 4 / 4)

end RH.WindowAverage
