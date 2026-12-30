import Vendor.Whole.Dec30.TwinLink.TwinSquare
import Vendor.Whole.Dec30.WindowAverage.TiltFrobenius

/-!
# The tilt in the twin link

Tom, 2026-12-30: "wire the tilt into the twin link".

The twin link `b(p) b(p + 2) = b(K² − 1)` (`RH.TwinLink.twin_link`, `K = p + 1`) meets the window of spectral parameters in two places,
and the r-tilt of Kuznetsov's window (`RH.WindowAverage.tilt_centre`, `tilted_locked`) in both.

**The beam's twin turn.** In the even sector the Eisenstein term carries the beam's turn between the twins, `2 cos(t L_K)` with
`L_K = log((K + 1)/(K − 1))` (`RH.WindowAverage.window_pair`, its slow part). **`twin_log_bounds`**: `2/(K + 1) ≤ L_K ≤ 2/(K − 1)`.
**`twin_turn_untilted`**: over the window `N(t, v)` the turn is `2 cos(t L_K) e^{−v L_K²/2}`, and the damping is at least
`exp(−2v/(K − 1)²)`. **`twin_turn_tilted`**: tilted, the clock turns by `y = v L_K/t` with `0 ≤ y ≤ 2v/((K − 1) t)`, and the tilted
turn is the untilted one at the latitude `t L_K + y` to within `2y²`. Twins are the pairs the window touches least.

**Kuznetsov's first term.** At the twins the first term is `J_{2it}(4π√(K² − 1))`, whose phase stands at `−2π/K` modulo a turn
(`twin_phase`). Its Liouville–Green phase `√(x² + a²) − a arsinh(a/x)`, `a = 2t`, moves at the rate `−arsinh(a/x)`
(**`j_phase_rate`**: a rapidity, the window's Wick rotation of join 423). The tilt moves the window's centre by `v/t`, so to first
order it moves the phase by `−2 (v/t) arsinh(2t/x)`; **`twin_first_term_tilt`**: that is at most `v/(π√(K² − 1))` in size, the same
order `1/K` as the twin phase `2π/K` itself. **`twin_tilt_eleven`**: at `(11, 13)`, `L ∈ [2/13, 2/11]` and the tilt of the first
term's phase is at most `v/(π√143)`.

**What was there**, used by name: `RH.TwinLink.twin_phase`, `twin_link`; `RH.WindowAverage.untilted_locked`, `tilted_locked`,
`tilt_turns_clock`, `tilt_centre`; Mathlib's `Real.log_le_sub_one_of_pos`, `Real.hasDerivAt_arsinh`, `Real.arsinh_le_arsinh`,
`Real.arsinh_sinh`, `Real.self_le_sinh_iff`.

**Triviality.** The log bounds are `log y ≤ y − 1` twice; `j_phase_rate` is a derivative; the rest are joins of earlier statements
with these bounds. The content: the window and its tilt act on the twin link at order `1/K²` on the beam's turn and at order `1/K` on
Kuznetsov's first term.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The beam's twin turn is short**: `2/(K + 1) ≤ log((K + 1)/(K − 1)) ≤ 2/(K − 1)`. -/
theorem twin_log_bounds {K : ℝ} (hK : 1 < K) :
    2 / (K + 1) ≤ Real.log ((K + 1) / (K - 1)) ∧ Real.log ((K + 1) / (K - 1)) ≤ 2 / (K - 1) := by
  have h1 : 0 < K - 1 := by linarith
  have h2 : 0 < K + 1 := by linarith
  have hpos : 0 < (K + 1) / (K - 1) := div_pos h2 h1
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have e : ((K + 1) / (K - 1))⁻¹ - 1 = -(2 / (K + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    have e : (K + 1) / (K - 1) - 1 = 2 / (K - 1) := by field_simp; ring
    linarith

/-- **The window on the beam's twin turn**: over `N(t, v)` the turn `2 cos(r L_K)` averages to `2 cos(t L_K) e^{−v L_K²/2}`, and the
damping is at least `exp(−2v/(K − 1)²)`. -/
theorem twin_turn_untilted (t : ℝ) (v : ℝ≥0) {K : ℝ} (hK : 1 < K) :
    (∫ r, 2 * Complex.cos ((r : ℂ) * (Real.log ((K + 1) / (K - 1)) : ℝ)) ∂gaussianReal t v
        = 2 * Complex.cos ((t : ℂ) * (Real.log ((K + 1) / (K - 1)) : ℝ))
            * Complex.exp (-(v * (Real.log ((K + 1) / (K - 1)) : ℝ) ^ 2) / 2)) ∧
      Real.exp (-(2 * v / (K - 1) ^ 2)) ≤ Real.exp (-(v * Real.log ((K + 1) / (K - 1)) ^ 2) / 2) := by
  refine ⟨RH.WindowAverage.untilted_locked t v _, ?_⟩
  obtain ⟨hl, hu⟩ := twin_log_bounds hK
  have hL0 : 0 ≤ Real.log ((K + 1) / (K - 1)) := le_trans (by positivity) hl
  have hsq : Real.log ((K + 1) / (K - 1)) ^ 2 ≤ (2 / (K - 1)) ^ 2 := pow_le_pow_left₀ hL0 hu 2
  apply Real.exp_le_exp.mpr
  have hv : (0 : ℝ) ≤ v := v.2
  have : (2 / (K - 1)) ^ 2 = 4 / (K - 1) ^ 2 := by rw [div_pow]; norm_num
  rw [this] at hsq
  have h1 : 0 < (K - 1) ^ 2 := by have : 0 < K - 1 := by linarith
                                  positivity
  have key : v * Real.log ((K + 1) / (K - 1)) ^ 2 / 2 ≤ 2 * v / (K - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hv
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc v * Real.log ((K + 1) / (K - 1)) ^ 2 ≤ v * (4 / (K - 1) ^ 2) := this
      _ = 2 * v / (K - 1) ^ 2 * 2 := by ring
  linarith [key]

/-- **The tilt on the beam's twin turn**: the clock turns by `y = v L_K/t`, with `0 ≤ y ≤ 2v/((K − 1) t)`, and the tilted turn is
the untilted one at `t L_K + y` to within `2 y²` when `y ≤ 1`. -/
theorem twin_turn_tilted {t : ℝ} (ht : 0 < t) (v : ℝ≥0) {K : ℝ} (hK : 1 < K) :
    (∫ r, (r : ℂ) * (2 * Complex.cos ((r : ℂ) * (Real.log ((K + 1) / (K - 1)) : ℝ))) ∂gaussianReal t v) /
        (∫ r, (r : ℂ) ∂gaussianReal t v)
      = 2 * (Complex.cos ((t : ℂ) * (Real.log ((K + 1) / (K - 1)) : ℝ))
          - (v * (Real.log ((K + 1) / (K - 1)) : ℝ) / t) * Complex.sin ((t : ℂ) * (Real.log ((K + 1) / (K - 1)) : ℝ)))
          * Complex.exp (-(v * (Real.log ((K + 1) / (K - 1)) : ℝ) ^ 2) / 2) ∧
      0 ≤ v * Real.log ((K + 1) / (K - 1)) / t ∧ v * Real.log ((K + 1) / (K - 1)) / t ≤ 2 * v / ((K - 1) * t) ∧
      (v * Real.log ((K + 1) / (K - 1)) / t ≤ 1 →
        |2 * (Real.cos (t * Real.log ((K + 1) / (K - 1))) - v * Real.log ((K + 1) / (K - 1)) / t
            * Real.sin (t * Real.log ((K + 1) / (K - 1)))) - 2 * Real.cos (t * Real.log ((K + 1) / (K - 1))
            + v * Real.log ((K + 1) / (K - 1)) / t)| ≤ 2 * (v * Real.log ((K + 1) / (K - 1)) / t) ^ 2) := by
  obtain ⟨hl, hu⟩ := twin_log_bounds hK
  have hL0 : 0 ≤ Real.log ((K + 1) / (K - 1)) := le_trans (by positivity) hl
  have hv : (0 : ℝ) ≤ v := v.2
  have hy0 : 0 ≤ v * Real.log ((K + 1) / (K - 1)) / t := by positivity
  have hK1 : 0 < K - 1 := by linarith
  refine ⟨RH.WindowAverage.tilted_locked t v ht.ne' _, hy0, ?_, fun h1 => ?_⟩
  · rw [div_le_div_iff₀ ht (mul_pos hK1 ht)]
    have hm : v * Real.log ((K + 1) / (K - 1)) ≤ v * (2 / (K - 1)) := mul_le_mul_of_nonneg_left hu hv
    have e : v * (2 / (K - 1)) * ((K - 1) * t) = 2 * v * t := by field_simp
    calc v * Real.log ((K + 1) / (K - 1)) * ((K - 1) * t) ≤ v * (2 / (K - 1)) * ((K - 1) * t) :=
          mul_le_mul_of_nonneg_right hm (mul_pos hK1 ht).le
      _ = 2 * v * t := e
  · exact RH.WindowAverage.tilt_turns_clock (by rw [abs_of_nonneg hy0]; exact h1)

/-- `arsinh u ≤ u` for `u ≥ 0`. -/
theorem arsinh_le_self {u : ℝ} (hu : 0 ≤ u) : Real.arsinh u ≤ u := by
  have h : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu
  calc Real.arsinh u ≤ Real.arsinh (Real.sinh u) := Real.arsinh_le_arsinh.mpr h
    _ = u := Real.arsinh_sinh u

/-- **The J kernel's phase moves at the rate of a rapidity**: `d/da [√(x² + a²) − a arsinh(a/x)] = −arsinh(a/x)` for `x > 0`. -/
theorem j_phase_rate {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun a : ℝ => √(x ^ 2 + a ^ 2) - a * Real.arsinh (a / x)) (-Real.arsinh (a / x)) a := by
  have hpos : 0 < x ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun a : ℝ => √(x ^ 2 + a ^ 2)) ((2 * a) / (2 * √(x ^ 2 + a ^ 2))) a := by
    have hin : HasDerivAt (fun a : ℝ => x ^ 2 + a ^ 2) (2 * a) a := by
      simpa using ((hasDerivAt_id a).pow 2).const_add (x ^ 2)
    exact hin.sqrt hpos.ne'
  have h2 := (Real.hasDerivAt_arsinh (a / x)).comp a ((hasDerivAt_id' a).div_const x)
  have h3 := (hasDerivAt_id' a).mul h2
  have h := h1.sub h3
  refine h.congr_deriv ?_
  simp only [one_mul, Function.comp_apply]
  have hs : √(1 + (a / x) ^ 2) = √(x ^ 2 + a ^ 2) / x := by
    rw [show 1 + (a / x) ^ 2 = (x ^ 2 + a ^ 2) / x ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg x), Real.sqrt_sq hx.le]
  rw [hs]
  have hsq : 0 < √(x ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hpos
  field_simp
  ring

/-- **The tilt on Kuznetsov's first term at the twins**: with `x = 4π√(K² − 1)` (the first term, `c = 1`) and `a = 2t`, the first-order
move of the phase, `−arsinh(2t/x) · 2v/t`, is at most `v/(π√(K² − 1))` in size. -/
theorem twin_first_term_tilt {K t v : ℝ} (hK : 1 < K) (ht : 0 < t) (hv : 0 ≤ v) :
    |(-Real.arsinh (2 * t / (4 * π * √(K ^ 2 - 1)))) * (2 * v / t)| ≤ v / (π * √(K ^ 2 - 1)) := by
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith
  have hs : 0 < √(K ^ 2 - 1) := Real.sqrt_pos.mpr hK2
  have hx : 0 < 4 * π * √(K ^ 2 - 1) := by positivity
  have hu : 0 ≤ 2 * t / (4 * π * √(K ^ 2 - 1)) := by positivity
  have ha0 : 0 ≤ Real.arsinh (2 * t / (4 * π * √(K ^ 2 - 1))) := Real.arsinh_nonneg_iff.mpr hu
  have hale := arsinh_le_self hu
  rw [abs_mul, abs_neg, abs_of_nonneg ha0, abs_of_nonneg (by positivity)]
  calc Real.arsinh (2 * t / (4 * π * √(K ^ 2 - 1))) * (2 * v / t)
      ≤ 2 * t / (4 * π * √(K ^ 2 - 1)) * (2 * v / t) := by gcongr
    _ = v / (π * √(K ^ 2 - 1)) := by field_simp; ring

/-- **At the twins `(11, 13)`**: the beam's twin turn `log(13/11)` lies in `[2/13, 2/11]`, and the tilt moves Kuznetsov's first term's
phase by at most `v/(π√143)`. -/
theorem twin_tilt_eleven {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    2 / 13 ≤ Real.log (13 / 11) ∧ Real.log (13 / 11) ≤ 2 / 11 ∧
      |(-Real.arsinh (2 * t / (4 * π * √143))) * (2 * v / t)| ≤ v / (π * √143) := by
  have h := twin_log_bounds (K := 12) (by norm_num)
  have e1 : ((12 : ℝ) + 1) / (12 - 1) = 13 / 11 := by norm_num
  rw [e1] at h
  have h2 := twin_first_term_tilt (K := 12) (by norm_num) ht hv
  rw [show (12 : ℝ) ^ 2 - 1 = 143 by norm_num] at h2
  refine ⟨?_, ?_, h2⟩
  · have := h.1; norm_num at this ⊢; linarith
  · have := h.2; norm_num at this ⊢; linarith

end RH.TwinLink
