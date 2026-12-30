import Vendor.Whole.Dec30.WindowAverage.Tilt
import Vendor.Whole.Dec30.WindowAverage.FrobeniusWindow

/-!
# The tilt in the Frobenius window

Tom, 2026-12-30: "wire the tilt into the frobenius window".

Kuznetsov's identity sees the window of spectral parameters in two ways (join 426, `RH.WindowAverage.tilt_mass`, `tilt_centre`): the
waves, counted with their own density (it grows like `r`, Weyl), and the Kloosterman kernels see it **tilted** by `r`; the beam, through
the Eisenstein term `(1/π) ∫ h τ/|ζ|²`, sees it **untilted**. Join 424 split the Frobenius latitudes into the beam's, locked to the
clock (`θ = r log p`), and the waves', free, spread by Haar's law. This file puts the two together.

* **`untilted_locked`**: over the untilted window `N(t, v)` the beam's frequency `2 cos(r L)` averages to `2 cos(t L) e^{−v L²/2}`:
  how the Eisenstein term sees it.
* **`tilted_locked`**: over the tilted window it would average to `2 (cos(t L) − (v L/t) sin(t L)) e^{−v L²/2}`.
* **`tilt_turns_clock`**: that is `2 cos((t + v/t) L) e^{−v L²/2}` to within `2 (v L/t)² e^{−v L²/2}`: the tilt turns a locked latitude
  forward by `v L/t = H² log p/t`, the move of the window's centre from `t` to `t + H²/t` read on the clock.
* **`tilt_free`**: a free latitude's law does not depend on `r`, so the tilt leaves its means alone; Haar's `0` and `0` for `λ` and
  `λ(p²)` (`haar_first`, `haar_second`) stand.
* **`tilted_wide`**: even tilted, the locked latitude's mean goes to `0` as the window widens (`v e^{−v L²/2} → 0`), so join 424's
  parting at `λ(p²)` (`locked_vs_free`) holds whether or not the window is tilted.

So the tilt lands on the free latitudes' side of Kuznetsov's identity, where it changes nothing in Haar's means but moves the window
the kernels see; and it would turn the locked latitudes' clock, which is why the beam must be taken untilted, as Motohashi's
continuous term has it.

**What was there**, used by name: join 426's `tilt_exp`, `tilt_mass`, `tilt_average`; join 424's `haar_first`, `haar_second`,
`locked_vs_free`, `wide_window_locked`; Mathlib's `gaussianReal`, `complexMGF_id_gaussianReal`, `integrableExpSet_id_gaussianReal`,
`integrable_cexp_mul_of_re_mem_interior_integrableExpSet`, `integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet`,
`Real.cos_bound`, `Real.sin_bound`, `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`.

**Triviality.** `tilt_free` is linearity; the locked averages are `tilt_exp` and the moment-generating function at `± i L`. The content
is which side of the identity the tilt lands on, and what it does to each kind of latitude.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WindowAverage

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable (t : ℝ) (v : ℝ≥0)

theorem mem_interior_gauss (z : ℂ) : z.re ∈ interior (integrableExpSet id (gaussianReal t v)) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial

theorem two_cos_cexp (x : ℂ) : 2 * Complex.cos x = Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) := by
  rw [Complex.cos]; ring_nf

/-- **The untilted window on a locked latitude**: `∫ 2 cos(r L) dN(t, v) = 2 cos(t L) e^{−v L²/2}`. -/
theorem untilted_locked (L : ℝ) :
    ∫ r, 2 * Complex.cos ((r : ℂ) * L) ∂gaussianReal t v = 2 * Complex.cos ((t : ℂ) * L) * Complex.exp (-(v * L ^ 2) / 2) := by
  have e : ∀ r : ℝ, 2 * Complex.cos ((r : ℂ) * L)
      = Complex.exp ((Complex.I * L) * (id r : ℝ)) + Complex.exp ((-Complex.I * L) * (id r : ℝ)) := by
    intro r; rw [two_cos_cexp]; simp only [id]; ring_nf
  simp_rw [e]
  rw [integral_add (integrable_cexp_mul_of_re_mem_interior_integrableExpSet (mem_interior_gauss t v _))
    (integrable_cexp_mul_of_re_mem_interior_integrableExpSet (mem_interior_gauss t v _))]
  have h1 := complexMGF_id_gaussianReal (μ := t) (v := v) (Complex.I * L)
  have h2 := complexMGF_id_gaussianReal (μ := t) (v := v) (-Complex.I * L)
  simp only [complexMGF] at h1 h2
  rw [h1, h2]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [id]
  rw [add_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1 <;> (congr 1; ring_nf; rw [hI]; ring)

/-- **The tilted window on a locked latitude**:
`∫ r · 2 cos(r L) / ∫ r = 2 (cos(t L) − (v L/t) sin(t L)) e^{−v L²/2}`. -/
theorem tilted_locked (ht : t ≠ 0) (L : ℝ) :
    (∫ r, (r : ℂ) * (2 * Complex.cos ((r : ℂ) * L)) ∂gaussianReal t v) / (∫ r, (r : ℂ) ∂gaussianReal t v)
      = 2 * (Complex.cos ((t : ℂ) * L) - (v * L / t) * Complex.sin ((t : ℂ) * L)) * Complex.exp (-(v * L ^ 2) / 2) := by
  have e : ∀ r : ℝ, (r : ℂ) * (2 * Complex.cos ((r : ℂ) * L))
      = ((id r : ℝ) : ℂ) ^ 1 * Complex.exp ((Complex.I * L) * (id r : ℝ))
        + ((id r : ℝ) : ℂ) ^ 1 * Complex.exp ((-Complex.I * L) * (id r : ℝ)) := by
    intro r; rw [two_cos_cexp]; simp only [id, pow_one]; ring_nf
  simp_rw [e]
  rw [integral_add (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (mem_interior_gauss t v _) 1)
    (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (mem_interior_gauss t v _) 1)]
  simp only [id, pow_one]
  rw [tilt_exp, tilt_exp, integral_complex_ofReal, tilt_mass]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Complex.cos, Complex.sin]
  have x1 : Complex.I * L * t + v * (Complex.I * L) ^ 2 / 2 = (t : ℂ) * L * Complex.I + (-(v * L ^ 2) / 2) := by
    ring_nf; rw [hI]; ring
  have x2 : -Complex.I * L * t + v * (-Complex.I * L) ^ 2 / 2 = -((t : ℂ) * L) * Complex.I + (-(v * L ^ 2) / 2) := by
    ring_nf; rw [hI]; ring
  rw [x1, x2, Complex.exp_add, Complex.exp_add]
  field_simp
  ring_nf

/-- **The tilt turns a locked latitude's clock**: `2 (cos θ − y sin θ)` is `2 cos(θ + y)` to within `2 y²` when `|y| ≤ 1`; with
`θ = t L`, `y = v L/t`, the tilted average is the untilted one at the latitude `(t + v/t) L`. -/
theorem tilt_turns_clock {θ y : ℝ} (hy : |y| ≤ 1) :
    |2 * (Real.cos θ - y * Real.sin θ) - 2 * Real.cos (θ + y)| ≤ 2 * y ^ 2 := by
  have hc := Real.cos_bound hy
  have hs := Real.sin_bound hy
  have e : 2 * (Real.cos θ - y * Real.sin θ) - 2 * Real.cos (θ + y)
      = 2 * (Real.cos θ * (1 - Real.cos y) + Real.sin θ * (Real.sin y - y)) := by
    rw [Real.cos_add]; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have h4 : |y| ^ 4 ≤ y ^ 2 := by
    rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; nlinarith [sq_nonneg y]
  have h3 : |y| ^ 3 ≤ y ^ 2 := by
    rw [show |y| ^ 3 = |y| * y ^ 2 by rw [← sq_abs]; ring]; nlinarith [abs_nonneg y, sq_nonneg y]
  have h5 : |y| ^ 5 ≤ y ^ 2 := by
    rw [show |y| ^ 5 = |y| * (|y| ^ 2) ^ 2 by ring, sq_abs]
    nlinarith [abs_nonneg y, sq_nonneg y, mul_nonneg (abs_nonneg y) (sq_nonneg (y ^ 2)), mul_le_mul_of_nonneg_left hy (sq_nonneg (y ^ 2))]
  have b1 : |1 - Real.cos y| ≤ y ^ 2 / 2 + y ^ 2 * (5 / 96) := by
    have : |1 - Real.cos y| ≤ |Real.cos y - (1 - y ^ 2 / 2)| + |y ^ 2 / 2| := by
      calc |1 - Real.cos y| = |-(Real.cos y - (1 - y ^ 2 / 2)) + y ^ 2 / 2| := by ring_nf
        _ ≤ |-(Real.cos y - (1 - y ^ 2 / 2))| + |y ^ 2 / 2| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)] at this
    nlinarith
  have b2 : |Real.sin y - y| ≤ y ^ 2 / 6 + y ^ 2 / 100 := by
    have : |Real.sin y - y| ≤ |Real.sin y - (y - y ^ 3 / 6)| + |y ^ 3 / 6| := by
      calc |Real.sin y - y| = |(Real.sin y - (y - y ^ 3 / 6)) + -(y ^ 3 / 6)| := by ring_nf
        _ ≤ |Real.sin y - (y - y ^ 3 / 6)| + |-(y ^ 3 / 6)| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have h36 : |y ^ 3 / 6| ≤ y ^ 2 / 6 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
    nlinarith
  have hcos := Real.abs_cos_le_one θ
  have hsin := Real.abs_sin_le_one θ
  calc 2 * |Real.cos θ * (1 - Real.cos y) + Real.sin θ * (Real.sin y - y)|
      ≤ 2 * (|Real.cos θ| * |1 - Real.cos y| + |Real.sin θ| * |Real.sin y - y|) := by
        rw [← abs_mul, ← abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 2 * (1 * (y ^ 2 / 2 + y ^ 2 * (5 / 96)) + 1 * (y ^ 2 / 6 + y ^ 2 / 100)) := by
        gcongr
    _ ≤ 2 * y ^ 2 := by nlinarith [sq_nonneg y]

/-- **The tilt leaves a free latitude alone**: the tilted average of anything that does not depend on `r` is itself. -/
theorem tilt_free (ht : t ≠ 0) (c : ℂ) :
    (∫ r, (r : ℂ) * c ∂gaussianReal t v) / (∫ r, (r : ℂ) ∂gaussianReal t v) = c := by
  rw [integral_mul_const, integral_complex_ofReal, tilt_mass]
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp

/-- **Tilted or not, a wide window sends a locked latitude's mean to `0`**: `2 (cos(t L) − (w L/t) sin(t L)) e^{−w L²/2} → 0` as the
window's variance `w → ∞`, for `L ≠ 0`. -/
theorem tilted_wide (L : ℝ) (hL : L ≠ 0) :
    Tendsto (fun w : ℝ => 2 * (Real.cos (t * L) - w * L / t * Real.sin (t * L)) * Real.exp (-(w * L ^ 2) / 2)) atTop (𝓝 0) := by
  have hL2 : 0 < L ^ 2 / 2 := by positivity
  have hlin : Tendsto (fun w : ℝ => L ^ 2 / 2 * w) atTop atTop := tendsto_id.const_mul_atTop hL2
  have hexp : Tendsto (fun w : ℝ => Real.exp (-(w * L ^ 2) / 2)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
    refine this.congr (fun w => ?_); simp only [Function.comp]; ring_nf
  have hwexp : Tendsto (fun w : ℝ => w * Real.exp (-(w * L ^ 2) / 2)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
    have h2 := h1.const_mul (2 / L ^ 2)
    rw [mul_zero] at h2
    refine h2.congr (fun w => ?_)
    simp only [Function.comp, pow_one]
    have : L ^ 2 ≠ 0 := by positivity
    rw [show -(w * L ^ 2) / 2 = -(L ^ 2 / 2 * w) by ring]
    field_simp
  have := (hexp.const_mul (2 * Real.cos (t * L))).sub (hwexp.const_mul (2 * (L / t) * Real.sin (t * L)))
  simp only [mul_zero, sub_zero] at this
  refine this.congr (fun w => ?_)
  ring

end RH.WindowAverage
