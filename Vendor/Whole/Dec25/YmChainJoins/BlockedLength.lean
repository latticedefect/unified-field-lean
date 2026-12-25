import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The blocked length is not a physical length

ym_gap proved this first (`YMGap/MixCount.lean`, 2026-11-23: `not_mixingLengthAt_matched`, `mk_above`, ratio `44 log 2/(3π²) = 1.030`; `SU(3)` in
`SU3Group.lean`). Here is the length form for a general Casimir, at this pin and without OpenAI's family.

One Migdal–Kadanoff step of scale `b` in four dimensions (the weight to the power `b²`, then `b²` convolutions) takes the heat kernel of
time `t` on a compact simple group to that of time `t'` with `1/t' = 1/t - C (1 - b⁻²)/24` up to terms that vanish with `t`, `C` the
Casimir of the adjoint in the metric of `t` (`C = 8` for `SU(2)` as the unit three-sphere). The drop is curvature: it comes from the
Jacobian `∏ sin(α/2)/(α/2)` of the exponential map, and it is `0` for a torus. This expansion is by hand, checked numerically for `SU(2)` at
`b = 2, 3, 4` (`0.2506, 0.2967, 0.3127` against `0.25, 0.2963, 0.3125`); it is **not proved in Lean**.

OpenAI's family runs as `β = bar + (11 C/(24 π²)) log(1/a) + o(log(1/a))` (`History.Selected.running`; ym_gap `MixingExponent.lean`).

* `drop_lt_running`: at `b = 2` the drop `C/32` is below the drop `11 C log 2/(24 π²)` of the running coupling over a factor two of length,
  that is `π² < (44/3) log 2`. The ratio is `0.971`, the same for every simple group.
* `running_lt_infinitesimal`: as `b → 1` the drop per unit of `log b` is `C/12`, above `11 C/(24 π²)`: there the inequality is reversed.
* **`blocked_length_unbounded`**: along any family with that running, `a · 2^(32 β/C)` tends to infinity. So a mass of size `2^(-32 β/C)` in lattice
  units, which is what a comparison of Wilson's theory with the blocked one gives when each doubling keeps the rate up to a bounded total
  loss, tends to zero in physical units: it is a gap of the lattice theory at each coupling and not a gap of the continuum limit.

The number of steps to the strong coupling region is `32 β/C + O(1)` by the hand expansion and the measured flow (`4β - 1` for `SU(2)`, ym_gap
`scratch_mkflow`); the tree's proved bound is an upper bound, exponential in `β` (`RH.WeakCoupling.blockSteps_le_exp`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open Filter Topology Real

/-- `π² < (44/3) log 2`: the drop of one blocking step of scale two is below that of the running coupling. -/
theorem drop_lt_running {C : ℝ} (hC : 0 < C) : C * (1 - 1 / 2 ^ 2) / 24 < 11 * C / (24 * π ^ 2) * log 2 := by
  have h1 := pi_lt_d2
  have h2 := log_two_gt_d9
  have h3 : π ^ 2 < 9.9225 := by nlinarith [pi_pos]
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- For steps of scale near one the inequality is the other way: `11 < 2 π²`. -/
theorem running_lt_infinitesimal {C : ℝ} (hC : 0 < C) : 11 * C / (24 * π ^ 2) < C / 12 := by
  have h1 := pi_gt_three
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos, mul_pos hC pi_pos]

/-- **The blocked length outgrows every physical length along the family.** -/
theorem blocked_length_unbounded {X : Type*} {l : Filter X} {C bar : ℝ} (hC : 0 < C) {a β : X → ℝ} (ha : ∀ᶠ x in l, 0 < a x)
    (ha0 : Tendsto (fun x => -log (a x)) l atTop)
    (hrun : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, |β x - (bar + 11 * C / (24 * π ^ 2) * -log (a x))| ≤ ε * -log (a x)) :
    Tendsto (fun x => a x * (2 : ℝ) ^ (32 * β x / C)) l atTop := by
  have hl := log_two_gt_d9
  have hl' := log_two_lt_d9
  have h3 : π ^ 2 < 9.9225 := by nlinarith [pi_pos, pi_lt_d2]
  -- the excess of the exponent
  have hs : 1.024 / (32 * log 2) ≤ 11 / (24 * π ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have key : ∀ᶠ x in l, 0.001 * -log (a x) + 32 * bar / C * log 2 ≤ log (a x) + 32 * β x / C * log 2 := by
    filter_upwards [hrun (C / 1000) (by positivity), ha0.eventually_ge_atTop 0] with x hx hx0
    set s := -log (a x) with hsd
    have h4 := (abs_le.1 hx).1
    have h5 : bar + C * (1.024 / (32 * log 2)) * s - C / 1000 * s ≤ β x := by
      have h6 : C * (1.024 / (32 * log 2)) * s ≤ 11 * C / (24 * π ^ 2) * s := by
        refine mul_le_mul_of_nonneg_right ?_ hx0
        calc C * (1.024 / (32 * log 2)) ≤ C * (11 / (24 * π ^ 2)) := mul_le_mul_of_nonneg_left hs hC.le
          _ = _ := by ring
      linarith
    have h7 : 32 / C * log 2 * (bar + C * (1.024 / (32 * log 2)) * s - C / 1000 * s) ≤ 32 / C * log 2 * β x :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h8 : 32 / C * log 2 * (bar + C * (1.024 / (32 * log 2)) * s - C / 1000 * s) =
        32 * bar / C * log 2 + 1.024 * s - 32 * log 2 / 1000 * s := by
      field_simp
    have h9 : log (a x) = -s := by rw [hsd]; ring
    have h10 : 32 * β x / C * log 2 = 32 / C * log 2 * β x := by ring
    rw [h9, h10]
    nlinarith
  have hlim : Tendsto (fun x => log (a x) + 32 * β x / C * log 2) l atTop :=
    tendsto_atTop_mono' l key (tendsto_atTop_add_const_right l _ (ha0.const_mul_atTop (by norm_num)))
  refine (tendsto_exp_atTop.comp hlim).congr' ?_
  filter_upwards [ha] with x hx
  rw [Function.comp_apply, exp_add, exp_log hx, rpow_def_of_pos (by norm_num), mul_comm (log 2)]

end RH.YmChainJoins

#print axioms RH.YmChainJoins.drop_lt_running
#print axioms RH.YmChainJoins.running_lt_infinitesimal
#print axioms RH.YmChainJoins.blocked_length_unbounded
