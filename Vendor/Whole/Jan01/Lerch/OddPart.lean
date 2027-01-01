import Vendor.Whole.Jan01.Lerch.EvenPart

/-!
# The odd half of Lerch's formula is Kummer's series

Tom, 2027-01-01: Lerch's formula itself. `EvenPart.lean` proves its even half and reduces the whole formula to `OddLerch a`,
`∂_s ζ_odd(0, a) = ½ log(Γ(a)/Γ(1 − a))`. Here that statement is turned, exactly, into a statement about the sine zeta function
at `s = 1`.

## The plan, and what Mathlib supports (surveyed 2027-01-01)

* **Kummer** (the route taken here). The odd functional equation `hurwitzZetaOdd a (1 − s) = Γℂ(s) sin(πs/2) sinZeta a s`
  (Mathlib, `hurwitzZetaOdd_one_sub`) is differentiated at `s = 1`, with `Γℂ′(1) = −(γ + log 2π)/π` (Mathlib,
  `hasDerivAt_Gammaℂ_one`) and `sinZeta a 1 = π(½ − a)` (`sinZeta_one`, `AtOne.lean`). This gives
  `∂_s ζ_odd(0, a) = (γ + log 2π)(½ − a) − sinZeta′(a, 1)/π` (`hasDerivAt_hurwitzZetaOdd_zero`, proved), so `OddLerch a` is
  equivalent to `KummerOdd a`: `sinZeta′(a, 1) = π((γ + log 2π)(½ − a) − ½ log(Γ(a)/Γ(1 − a)))` (`oddLerch_iff_kummerOdd`,
  proved). Right of `1`, `sinZeta′(a, s) = −∑ log n · sin(2πan) n^(−s)`; `KummerOdd a` is the odd part of Kummer's Fourier series
  `log Γ(a) = ½ log(π/sin πa) + (γ + log 2π)(½ − a) + (1/π) ∑ (log n/n) sin 2πan`. Mathlib has no Fourier series for `log Γ`.
* **Bohr–Mollerup** (`Real.eq_Gamma_of_log_convex`, `Real.BohrMollerup.tendsto_logGammaSeq`). It needs `∂_s ζ(0, y)` for a real
  `y > 0` with `y ↦ y + 1` (Mathlib's `hurwitzZeta` lives on `ℝ/ℤ`, so the shift `ζ(s, y) − ζ(s, y + 1) = y^(−s)` is not there),
  and convexity in `y`, which needs a representation of the continuation near `s = 0`.
* **Hermite / Euler–Maclaurin / Binet**. A representation of `ζ(s, y)` valid on `Re s > −1` (second-order Euler–Maclaurin with the
  periodized `B₂`) would give both the shift and convexity (as a limit of convex functions), and Bohr–Mollerup would then close
  Lerch with `ζ′(0) = −½ log 2π` (Mathlib). Mathlib has first-order Abel summation (used in `AtOne.lean`) and the periodized
  Bernoulli functions, but not this continuation.

**Not proved here:** `KummerOdd a` for general `a` (equivalently `OddLerch a`, equivalently Lerch's formula). What is missing is
one analytic input: the continuation of `ζ(s, y)` to a neighbourhood of `s = 0` by an integral (second-order Euler–Maclaurin),
or Kummer's series. Proved: the reduction, and `KummerOdd (1/2)`.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology HurwitzZeta
open scoped Real

namespace RH.Lerch

/-- **The derivative of the odd Hurwitz zeta function at `0`**, in terms of `sinZeta′(a, 1)`:
`∂_s ζ_odd(0, a) = (γ + log 2π)(½ − a) − sinZeta′(a, 1)/π`, for `0 < a < 1`. -/
theorem hasDerivAt_hurwitzZetaOdd_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (hurwitzZetaOdd a)
      (((Real.eulerMascheroniConstant : ℂ) + Complex.log (2 * π)) * (1 / 2 - a) - deriv (sinZeta a) 1 / π) 0 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ (π : ℂ) * s / 2) ((π : ℂ) / 2) 1 := by
    have := ((hasDerivAt_id (1 : ℂ)).const_mul (π : ℂ)).div_const 2
    simpa using this
  have hS : HasDerivAt (fun s : ℂ ↦ Complex.sin ((π : ℂ) * s / 2)) (Complex.cos ((π : ℂ) * 1 / 2) * ((π : ℂ) / 2)) 1 :=
    (Complex.hasDerivAt_sin _).comp 1 h1
  have hZ : HasDerivAt (sinZeta a) (deriv (sinZeta a) 1) 1 := ((differentiableAt_sinZeta a) 1).hasDerivAt
  have hH := (hasDerivAt_Gammaℂ_one.mul hS).mul hZ
  rw [show (1 : ℂ) = 1 - 0 by ring] at hH
  have hcomp := HasDerivAt.comp_const_sub (1 : ℂ) 0 hH
  have heq : (hurwitzZetaOdd a) =ᶠ[𝓝 0]
      fun u ↦ Gammaℂ (1 - u) * Complex.sin ((π : ℂ) * (1 - u) / 2) * sinZeta a (1 - u) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with u hu
    have hu' : ‖u‖ < 1 := by simpa using hu
    have := hurwitzZetaOdd_one_sub (a : UnitAddCircle) (one_sub_ne_neg_nat hu')
    rw [sub_sub_cancel] at this
    rw [this, Gammaℂ_def]
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hcos0 : Complex.cos ((π : ℂ) * 1 / 2) = 0 := by rw [mul_one]; exact Complex.cos_pi_div_two
  have hsin1 : Complex.sin ((π : ℂ) * 1 / 2) = 1 := by rw [mul_one]; exact Complex.sin_pi_div_two
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [sub_zero, Pi.mul_apply]
  rw [hcos0, hsin1, Gammaℂ_one, sinZeta_one ha]
  push_cast
  field_simp
  ring

/-- **Kummer's series, odd part, at `a`**: `sinZeta′(a, 1) = π((γ + log 2π)(½ − a) − ½ log(Γ(a)/Γ(1 − a)))`.
Right of `1`, `sinZeta′(a, s) = −∑ (log n) sin(2πan) n^(−s)`. -/
def KummerOdd (a : ℝ) : Prop :=
  deriv (sinZeta a) 1 = ((π * ((Real.eulerMascheroniConstant + Real.log (2 * π)) * (1 / 2 - a) -
    (Real.log (Real.Gamma a) - Real.log (Real.Gamma (1 - a))) / 2) : ℝ) : ℂ)

/-- **The odd half of Lerch's formula is the odd half of Kummer's series.** -/
theorem oddLerch_iff_kummerOdd {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : OddLerch a ↔ KummerOdd a := by
  have hd := (hasDerivAt_hurwitzZetaOdd_zero ha).deriv
  have hlog : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold OddLerch KummerOdd
  rw [hd, hlog]
  constructor
  · intro h
    have h' : deriv (sinZeta a) 1 = π * (((Real.eulerMascheroniConstant : ℂ) + ((Real.log (2 * π) : ℝ) : ℂ)) *
        (1 / 2 - a) - (((Real.log (Real.Gamma a) - Real.log (Real.Gamma (1 - a))) / 2 : ℝ) : ℂ)) := by
      rw [← h]; field_simp; ring
    rw [h']; push_cast; ring
  · intro h
    rw [h]; push_cast; field_simp; ring

/-- **Lerch's formula from the odd half of Kummer's series.** -/
theorem lerch_of_kummerOdd {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hk : KummerOdd a) :
    deriv (hurwitzZeta a) 0 = ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) :=
  lerch_of_odd ha ((oddLerch_iff_kummerOdd ha).mpr hk)

/-- `KummerOdd (1/2)`: the sine zeta function vanishes identically at `½`, and so does the right side. -/
theorem kummerOdd_half : KummerOdd (1 / 2) := by
  have h0 : sinZeta ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    funext s
    have hneg : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [neg_coe]; norm_num
    have := sinZeta_neg ((1 / 2 : ℝ) : UnitAddCircle) s
    rw [hneg] at this
    simp only [Pi.zero_apply]
    linear_combination this / 2
  unfold KummerOdd
  rw [h0, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  simp

end RH.Lerch

end

#print axioms RH.Lerch.hasDerivAt_hurwitzZetaOdd_zero
#print axioms RH.Lerch.oddLerch_iff_kummerOdd
#print axioms RH.Lerch.lerch_of_kummerOdd
#print axioms RH.Lerch.kummerOdd_half
