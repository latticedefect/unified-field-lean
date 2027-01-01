import Vendor.Whole.Dec31.ExactRipple.ExactRipple
import Vendor.Whole.Jan01.SchrodingerJoin.Washes

/-!
# The light that ripples add up to is what is left when their fringes wash out

Tom, 2027-01-01: "stitch FreeString, BetterGauge and ExactRipple next", "interferences".

**What the tree had**, used by name. Plane gravitational waves that ripple `N` times as fast and `1/N` as high converge to a space with a stream of light in it, of energy `1`, and that energy is the mean of `2 w'²`, `w` the ripple (`RH.ExactRipple.ripples_become_light`, 31 December). The mean over time of two ways that turn against each other is the sum of
their strengths (`RH.SchrodingerJoin.fringes_wash`, 1 January).

* **`ripple_is_two_ways`**: the energy `2 w'²` of the ripple is the strength of two waves of strength `½` that turn against each other, `1 + cos 2Nu`.
* **`light_is_washed`**: so its mean over a long stretch is `½ + ½ = 1`, the energy of the stream of light.

**What it teaches.** The ripple's energy goes up and down between `0` and `2`. Light is the part that does not: the third term is gone and the two strengths are left.

**Triviality check.** `2 cos² = 1 + cos` of the double. `ripples_become_light` takes the ripple faster on a fixed stretch; here the ripple is fixed and the stretch grows. The two are one change of scale apart, and that change is not written out here.

**What it is not.** A statement on single photons.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StringStitch

open Filter Topology RH.ExactRipple

/-- One of the two waves, of strength `½`. -/
def part : ℂ := ((√2)⁻¹ : ℝ)

theorem part_sq : ‖part‖ ^ 2 = 1 / 2 := by
  rw [part, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt two_pos.le, one_div]

/-- **The energy of the ripple is two ways that turn against each other.** -/
theorem ripple_is_two_ways {N : ℝ} (hN : N ≠ 0) (u : ℝ) :
    2 * deriv (w N) u ^ 2 = ‖part + part * Complex.exp (Complex.I * ((2 * N : ℝ) : ℂ) * u)‖ ^ 2 ∧ 2 * deriv (w N) u ^ 2 = 1 / 2 + 1 / 2 + Real.cos (2 * (N * u)) := by
  have e : Complex.exp (Complex.I * ((2 * N : ℝ) : ℂ) * u) = Complex.exp ((2 * (N * u) : ℝ) * Complex.I) := by congr 1; push_cast; ring
  have n : ‖part * Complex.exp ((2 * (N * u) : ℝ) * Complex.I)‖ = ‖part‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt two_pos.le, one_div]
  have c : (part * star (part * Complex.exp ((2 * (N * u) : ℝ) * Complex.I))).re = 1 / 2 * Real.cos (2 * (N * u)) := by
    rw [star_mul', ← mul_assoc, part, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hs, Complex.re_ofReal_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  have r : 2 * deriv (w N) u ^ 2 = 1 / 2 + 1 / 2 + Real.cos (2 * (N * u)) := by rw [(w_deriv hN u).deriv, Real.cos_two_mul]; ring
  refine ⟨?_, r⟩
  rw [r, e, RH.SchrodingerJoin.two_ways, n, part_sq, c]; ring

/-- **Light is the ripple with its fringes washed out**: the mean of the ripple's energy over a long stretch is the energy of the stream. -/
theorem light_is_washed {N : ℝ} (hN : N ≠ 0) (x : RH.GravityLaw.Coord 4) : Tendsto (fun T : ℝ => 1 / T * ∫ u in (0 : ℝ)..T, 2 * deriv (w N) u ^ 2) atTop (𝓝 (stream 1 x 0 0)) := by
  have h := RH.SchrodingerJoin.fringes_wash part part (ω := 2 * N) (mul_ne_zero two_ne_zero hN)
  rw [part_sq, add_halves] at h
  simp only [fun u : ℝ => (ripple_is_two_ways hN u).1]
  simpa [stream] using h

end RH.StringStitch
