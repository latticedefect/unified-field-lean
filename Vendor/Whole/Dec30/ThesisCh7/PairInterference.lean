import Vendor.Whole.Dec30.ThesisCh7.QuarkStaircase
import Vendor.Whole.Nov17.YmGapNewer.WickAngle

/-!
# One Satake pair: how near it comes to condensing. The golden steps are its depth, the photon's boost its overshoot

Tom, 2026-12-30: "Build the interference / Write the complex action on the graph with Satake phases", "lets go".

**In plain words.** In the holonomy model a mode is a pair of letters whose fugacities carry its Satake phases, `α t` and `ᾱ t`
with `α = √q e^{iθ}`. The pair's action is `−log((1 − αt)(1 − ᾱt)) = −log(1 − a t + q t²)`, with `a = α + ᾱ = 2√q cos θ` its
Hecke value; summed over the primes this is the Euler product. The two phases interfere: along real fugacity the factor
`1 − a t + q t²` is a parabola whose lowest value is `1 − a²/4q`. A wave inside the cone (`a² < 4q`) never reaches zero: it never
condenses, and the nearest it comes is `sin²θ`. The photon (`a = q + 1`) does reach zero, at `t = 1` and `t = 1/q`, and
overshoots: its lowest value is `−tan²w_q`, with `w_q` the tree's Wick angle. So one quantity, the lowest value of the pair's
factor, gives the golden shares of the down-type steps as a depth (`cos²θ = 1 − sin²θ`) and the Wick boost as an overshoot.
This is the "failure of phases to close" that the pre-Astra chapter 7 names (§7.7.1h, addendum) and does not build, for one pair.

**Used by name.** `WickAngle.wickAngle`, `WickAngle.tan_wickAngle` (`Vendor/Whole/Nov17/YmGapNewer/WickAngle.lean`);
`RH.ThesisCh7.golden_values`, `goldVec` (`GoldenAngles.lean`, `QuarkDynkin.lean`).

## What is here

* **`pair_min`**, **`pair_min_at`**: `1 − a t + q t² ≥ 1 − a²/4q` for every real `t`, with equality at `t = a/2q`.
* **`depth_eq_sin_sq`**: if `a = 2√q cos θ`, the lowest value is `sin²θ`, and the share `a²/4q` is `cos²θ`.
* **`inside_never_condenses`**: if `a² < 4q`, the factor is positive at every real fugacity.
* **`golden_never_condenses`**: so for the golden values at 3, 5 and 7, both modes.
* **`photon_condenses`**: `1 − (q + 1) t + q t² = (1 − t)(1 − q t)`.
* **`photon_overshoot`**: its lowest value is `1 − (q + 1)²/4q = −tan²w_q`.
* **`wick_at_49`**: `tan w₄₉ = 24/7`, the 7–24–25 angle; the overshoot at `49 = 7²` is `−(24/7)²`.
* **`min_point_off_line`**, **`off_line_in_s`**, **`stable_min`**: the closest approach `t* = cos θ/√q` sits inside the critical
  circle by the factor `|cos θ|`, which in `s` is `Re s = ½ + log(1/|cos θ|)/log q`, to the right of the line; and it is a stable
  minimum, raised by `q h²` under any move `h`. The pair does not wander: it sits off the line, at a fixed depth.

**A reading, speculative (hypotheses H1, H2 and the charm lead).** The down-type quark steps are the golden depths at 7, 5, 3
(`m_u/m_d = 5φ²/28`, `m_d/m_s = 1/20`, `m_c/m_b = φ²/12`); the step into charm, `m_c/m_s = 11.768`, is near the photon overshoot
at `49`, `(24/7)² = 11.755`, a lead with about 4% odds by chance. Top is not placed.

**Not here.** Interference between pairs at a complex fugacity. At real fugacity each pair's phases are conjugate and the
action of several pairs is the product of their factors; the one canonical point of the full product is its central zero
(`s = 1`, root number `−1`), whose derivative is a height, not a ratio of steps.

Standard axioms (`ThesisCh7/PairInterferenceAxioms.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh7

open Real
open scoped goldenRatio

/-- **The pair's factor never drops below `1 − a²/4q`.** -/
theorem pair_min (a q t : ℝ) (hq : 0 < q) : 1 - a ^ 2 / (4 * q) ≤ 1 - a * t + q * t ^ 2 := by
  have h : 1 - a * t + q * t ^ 2 - (1 - a ^ 2 / (4 * q)) = q * (t - a / (2 * q)) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (t - a / (2 * q)), mul_nonneg hq.le (sq_nonneg (t - a / (2 * q)))]

/-- It reaches that value at `t = a/2q`. -/
theorem pair_min_at (a q : ℝ) (hq : 0 < q) : 1 - a * (a / (2 * q)) + q * (a / (2 * q)) ^ 2 = 1 - a ^ 2 / (4 * q) := by
  field_simp; ring

/-- **The depth is `sin²θ`**: with `a = 2√q cos θ` the lowest value is `sin²θ`, and the share `a²/4q` is `cos²θ`. -/
theorem depth_eq_sin_sq (q θ : ℝ) (hq : 0 < q) :
    1 - (2 * √q * cos θ) ^ 2 / (4 * q) = sin θ ^ 2 ∧ (2 * √q * cos θ) ^ 2 / (4 * q) = cos θ ^ 2 := by
  have hs : √q ^ 2 = q := sq_sqrt hq.le
  have e : (2 * √q * cos θ) ^ 2 / (4 * q) = cos θ ^ 2 := by
    rw [mul_pow, mul_pow, hs]; field_simp; ring
  refine ⟨?_, e⟩
  rw [e]; linarith [sin_sq_add_cos_sq θ]

/-- **Inside the cone the pair never condenses**: if `a² < 4q` the factor is positive at every real fugacity. -/
theorem inside_never_condenses (a q : ℝ) (hq : 0 < q) (h : a ^ 2 < 4 * q) (t : ℝ) : 0 < 1 - a * t + q * t ^ 2 := by
  have h1 := pair_min a q t hq
  have h2 : 0 < 1 - a ^ 2 / (4 * q) := by
    rw [sub_pos, div_lt_one (by linarith)]; exact h
  linarith

/-- **So the golden wave never condenses** at 3, 5 and 7, in both modes. -/
theorem golden_never_condenses (t : ℝ) :
    0 < 1 - (φ - 1) * t + 3 * t ^ 2 ∧ 0 < 1 - (ψ - 1) * t + 3 * t ^ 2 ∧ 0 < 1 - (-1) * t + 5 * t ^ 2 ∧
      0 < 1 - (-2 - φ) * t + 7 * t ^ 2 ∧ 0 < 1 - (-2 - ψ) * t + 7 * t ^ 2 := by
  have hφ := goldenRatio_sq
  have hφ1 := one_lt_goldenRatio
  have hφ2 := goldenRatio_lt_two
  have hψ := goldenConj_sq
  have hψ1 := neg_one_lt_goldenConj
  have hψ2 := goldenConj_neg
  refine ⟨inside_never_condenses _ _ (by norm_num) (by nlinarith) t, inside_never_condenses _ _ (by norm_num) (by nlinarith) t,
    inside_never_condenses _ _ (by norm_num) (by norm_num) t, inside_never_condenses _ _ (by norm_num) (by nlinarith) t,
    inside_never_condenses _ _ (by norm_num) (by nlinarith) t⟩

/-- **The photon condenses**: its factor is `(1 − t)(1 − qt)`, zero at `t = 1` and `t = 1/q`. -/
theorem photon_condenses (q t : ℝ) : 1 - (q + 1) * t + q * t ^ 2 = (1 - t) * (1 - q * t) := by ring

/-- **The photon overshoots by the Wick angle**: its lowest value is `1 − (q + 1)²/4q = −tan²w_q`. -/
theorem photon_overshoot (q : ℝ) (hq : 0 < q) : 1 - (q + 1) ^ 2 / (4 * q) = -(tan (WickAngle.wickAngle q)) ^ 2 := by
  rw [WickAngle.tan_wickAngle hq, div_pow, mul_pow, sq_sqrt hq.le]
  field_simp; ring

/-- **At `49 = 7²` the Wick angle is the 7–24–25 angle**: `tan w₄₉ = 24/7`, so the overshoot is `−(24/7)²`. -/
theorem wick_at_49 : tan (WickAngle.wickAngle 49) = 24 / 7 ∧ 1 - (49 + 1) ^ 2 / (4 * 49) = -((24 : ℝ) / 7) ^ 2 := by
  have h7 : √(49 : ℝ) = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨?_, by norm_num⟩
  rw [WickAngle.tan_wickAngle (by norm_num), h7]; norm_num

/-! ## Where the pair sits, and that it stays there -/

/-- **The closest approach sits off the critical circle.** With `a = 2√q cos θ` the lowest point is `t* = a/2q = cos θ/√q`, so
`|t*| = |cos θ|/√q`: inside the circle `|t| = 1/√q`, the critical line, by the factor `|cos θ|`, strictly when `|cos θ| < 1`. -/
theorem min_point_off_line (q θ : ℝ) (hq : 0 < q) :
    (2 * √q * cos θ) / (2 * q) = cos θ / √q ∧ (|cos θ| < 1 → |cos θ / √q| < 1 / √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hs2 : √q * √q = q := mul_self_sqrt hq.le
  refine ⟨?_, fun h => ?_⟩
  · have hsq : √q ^ 2 = q := sq_sqrt hq.le
    field_simp
    linear_combination (cos θ) * hsq
  · rw [abs_div, abs_of_pos hs]; exact div_lt_div_of_pos_right h hs

/-- **In the variable `s` of `t = q^{−s}`** the point `|t*| = c/√q` is `Re s = ½ − log c/log q`: to the right of the line by
`log(1/c)/log q`. -/
theorem off_line_in_s (q c : ℝ) (hq : 1 < q) (hc : 0 < c) : q ^ (-(1 / 2 - log c / log q)) = c / √q := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < log q := log_pos hq
  rw [show -(1 / 2 - log c / log q) = -(1 / 2) + log c / log q by ring, rpow_add hq0, rpow_neg hq0.le,
    sqrt_eq_rpow, rpow_def_of_pos hq0 (log c / log q)]
  rw [show log q * (log c / log q) = log c by field_simp, exp_log hc]
  ring

/-- **The minimum is stable**: moving the fugacity by `h` raises the factor by `q h²`; the curvature is `2q > 0`. -/
theorem stable_min (a q h : ℝ) (hq : 0 < q) :
    (1 - a * (a / (2 * q) + h) + q * (a / (2 * q) + h) ^ 2) - (1 - a * (a / (2 * q)) + q * (a / (2 * q)) ^ 2) = q * h ^ 2 ∧
      (h ≠ 0 → 0 < q * h ^ 2) := by
  refine ⟨by field_simp; ring, fun hh => mul_pos hq (by positivity)⟩

end RH.ThesisCh7
