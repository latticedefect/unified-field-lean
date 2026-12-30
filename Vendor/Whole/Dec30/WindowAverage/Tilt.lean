import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Variance

/-!
# The r-tilt of the window

Tom, 2026-12-30: "prove the r-tilt in lean".

In Kuznetsov's formula a window `h` of spectral parameters enters the diagonal and the Kloosterman kernels with the diagonal's
density: `∫ r tanh(πr) h(r) dr` against `∫ K_{2ir}(x) sinh(πr) r h(r) dr` and `∫ J_{2ir}(x) r h(r)/cosh(πr) dr`. Divided by the
diagonal, the kernels are averaged over the window tilted by `r` (`tanh(πr) = 1` to within `e^{−2πr}`; at `r ≥ 9.5` that is
below `10^{-25}`). For the Gaussian window `N(t, v)`, `v = H²` (`compute/pair_primes_2026-12-29/evenwindow.py`):

* **`tilt_mass`**: `∫ r dN(t, v) = t`: the diagonal is not moved.
* **`gaussian_second_moment`**, **`tilt_centre`**: `∫ r² = t² + v`, so the tilted window's centre is exactly `t + v/t`.
* **`tilt_exp`**: `∫ r e^{z r} dN(t, v) = (t + v z) e^{z t + v z²/2}` for every complex `z`; **`tilt_average`**: the tilted average
  of `e^{z r}` is `(1 + v z/t) e^{z t + v z²/2}`.
* **`shifted_centre`**: the Gaussian moved to the centre `t + v/t` gives `e^{z t + v z²/2} e^{v z/t}` instead.
* **`tilt_first_order`**: the two differ by at most `‖v z/t‖² ‖e^{z t + v z²/2}‖` when `‖v z/t‖ ≤ 1`: to first order the tilt is the
  move of the window's centre from `t` to `t + H²/t`, as `evenwindow.py` uses it. A kernel term whose phase moves at the rate `ψ'`
  is `z = i ψ'`, so the error is `(ψ' H²/t)²`, largest at small `t`, where the even sector's small turns sit.

**What was there**, used by name: Mathlib's `gaussianReal`, `integral_id_gaussianReal`, `variance_id_gaussianReal`,
`variance_eq_sub`, `memLp_id_gaussianReal`, `complexMGF_id_gaussianReal`, `hasDerivAt_complexMGF`,
`integrableExpSet_id_gaussianReal`, `Complex.norm_exp_sub_one_sub_id_le`.

**Triviality.** The mean and second moment are Mathlib's; `tilt_exp` is the derivative of the Gaussian's moment-generating function.
The content is the statement for Kuznetsov's window: the diagonal is untilted, the kernels are tilted, and the tilt is a move of the
centre by `H²/t` up to a second-order error.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WindowAverage

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable (t : ℝ) (v : ℝ≥0)

/-- **The diagonal is not tilted**: `∫ r dN(t, v) = t`. -/
theorem tilt_mass : ∫ r, r ∂gaussianReal t v = t := integral_id_gaussianReal

/-- **The second moment**: `∫ r² dN(t, v) = t² + v`. -/
theorem gaussian_second_moment : ∫ r, r ^ 2 ∂gaussianReal t v = t ^ 2 + v := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := t) (v := v) 2)
  rw [variance_id_gaussianReal] at h
  have e1 : (∫ ω, (id ^ 2 : ℝ → ℝ) ω ∂gaussianReal t v) = ∫ r, r ^ 2 ∂gaussianReal t v := by
    congr 1
  have e2 : (∫ ω, id ω ∂gaussianReal t v) = t := integral_id_gaussianReal
  rw [e1, e2] at h
  linarith

/-- **The tilted window's centre is `t + v/t`**: `∫ r² / ∫ r = t + v/t`. -/
theorem tilt_centre (ht : t ≠ 0) :
    (∫ r, r * r ∂gaussianReal t v) / (∫ r, r ∂gaussianReal t v) = t + v / t := by
  have : (fun r : ℝ => r * r) = fun r => r ^ 2 := by ext r; ring
  rw [this, gaussian_second_moment, tilt_mass]
  field_simp

/-- **The tilted exponential**: `∫ r e^{z r} dN(t, v) = (t + v z) e^{z t + v z²/2}` for every complex `z`. -/
theorem tilt_exp (z : ℂ) :
    ∫ r, (r : ℂ) * Complex.exp (z * r) ∂gaussianReal t v = (t + v * z) * Complex.exp (z * t + v * z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal t v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial
  have hd := hasDerivAt_complexMGF hz
  have hf : complexMGF id (gaussianReal t v) = fun w : ℂ => Complex.exp (w * t + v * w ^ 2 / 2) :=
    funext complexMGF_id_gaussianReal
  rw [hf] at hd
  have hd2 : HasDerivAt (fun w : ℂ => Complex.exp (w * t + v * w ^ 2 / 2))
      (Complex.exp (z * t + v * z ^ 2 / 2) * (t + v * z)) z := by
    have hin : HasDerivAt (fun w : ℂ => w * t + v * w ^ 2 / 2) (t + v * z) z := by
      have h1 : HasDerivAt (fun w : ℂ => w * t) (1 * t) z := (hasDerivAt_id' z).mul_const (t : ℂ)
      have h2 := ((hasDerivAt_pow 2 z).const_mul (v : ℂ)).div_const 2
      exact (h1.add h2).congr_deriv (by norm_num; ring)
    exact hin.cexp
  have := hd.unique hd2
  simp only [id] at this
  rw [this]; ring

/-- **The tilted average**: `(∫ r e^{z r}) / (∫ r) = (1 + v z/t) e^{z t + v z²/2}`. -/
theorem tilt_average (ht : t ≠ 0) (z : ℂ) :
    (∫ r, (r : ℂ) * Complex.exp (z * r) ∂gaussianReal t v) / (∫ r, (r : ℂ) ∂gaussianReal t v)
      = (1 + v * z / t) * Complex.exp (z * t + v * z ^ 2 / 2) := by
  rw [tilt_exp, integral_complex_ofReal, tilt_mass]
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp

/-- **The Gaussian moved to the centre `t + v/t`** averages `e^{z r}` to `e^{z t + v z²/2} e^{v z/t}`. -/
theorem shifted_centre (ht : t ≠ 0) (z : ℂ) :
    ∫ r, Complex.exp (z * r) ∂gaussianReal (t + v / t) v
      = Complex.exp (z * t + v * z ^ 2 / 2) * Complex.exp (v * z / t) := by
  have h := complexMGF_id_gaussianReal (μ := t + v / t) (v := v) z
  simp only [complexMGF, id] at h
  rw [h, ← Complex.exp_add]
  congr 1
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  push_cast
  field_simp
  ring

/-- **To first order the tilt is the move of the centre to `t + v/t`**: the tilted average and the shifted Gaussian's average of
`e^{z r}` differ by at most `‖v z/t‖² ‖e^{z t + v z²/2}‖` when `‖v z/t‖ ≤ 1`. -/
theorem tilt_first_order (ht : t ≠ 0) (z : ℂ) (hz : ‖(v : ℂ) * z / t‖ ≤ 1) :
    ‖(∫ r, (r : ℂ) * Complex.exp (z * r) ∂gaussianReal t v) / (∫ r, (r : ℂ) ∂gaussianReal t v)
        - ∫ r, Complex.exp (z * r) ∂gaussianReal (t + v / t) v‖
      ≤ ‖(v : ℂ) * z / t‖ ^ 2 * ‖Complex.exp (z * t + v * z ^ 2 / 2)‖ := by
  rw [tilt_average t v ht, shifted_centre t v ht]
  have e : (1 + v * z / t) * Complex.exp (z * t + v * z ^ 2 / 2) - Complex.exp (z * t + v * z ^ 2 / 2) * Complex.exp (v * z / t)
      = -(Complex.exp (z * t + v * z ^ 2 / 2) * (Complex.exp (v * z / t) - 1 - v * z / t)) := by ring
  rw [e, norm_neg, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le hz) (norm_nonneg _)

end RH.WindowAverage
