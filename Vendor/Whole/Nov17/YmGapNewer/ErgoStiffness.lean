-- PORT: ym_gap `YMGap/ErgoStiffness.lean` (latticedefect/ym_gap; on disk as `.lake/ym_gap/YMGap/ErgoStiffness.lean`), brought
-- into the build beside `LadderGap` on 2026-12-24 by `scripts/ymgap_port/bring_in.py`. The import lines are rewritten to this
-- repository's modules; the imports `YMGap.PlaquetteLevels` are dropped; 2 ranges (104 of 288 lines) that need ym_gap's or
-- OpenAI's Yang-Mills library beyond the modules of `Ports/OpenaiYm` are cut, each marked `-- PORT` where it stood; 1 lines are
-- repaired for this pin, each marked `-- PORT`. Nothing else is changed.

import Vendor.Whole.Nov17.YmGapNewer.SurfaceGravity

/-!
# The stiffness is the ergosphere, and on `E₈` it steps down a rung at a time (2026-11-21)

## Where this comes from

Tom, 2026-11-21, on the missing step "a theorem turning the one-link loss into a drop of a cell's stiffness per
doubling": "the stiffness is the erosphere and before it changes down a run e.g. the fundemental quantization of
quantum gravity"; the same hour, "what is the spacing changes based on the coupling"; then, asked whether to write it
in Lean with its door: "Yes, write it".

## What was already here (the check first)

* The pair of levels as a Kerr hole: `KerrOrbits` (two eigenvalues are two horizons), `SurfaceGravity` (`velocity`,
  `fold_share`: the inner horizon's share at the fold rung, `velocity = 1 − 2 · share`), `CubeA1gTouch` (`ergoOut`,
  `ergoIn`, `ergo_touch_of`, `pair_propagator`: the excited level's weight over the period is `e^{−2·touch}`).
* The rungs: `E8Touch` (`touchE`, `touchE_up`: `+2 log φ` per level; `propagator_up`; `touch_gap`),
  `PlaquetteLevels.propagator_iterate`.
* The stiffness of a pinned cell, as minus the second derivative of its free energy in a twist:
  `StiffnessIteration` (`cellStiff`, `StiffAt`), `ReferenceStiffness` (`IteratesFrom`, open).
* The spacing against the coupling: `RicciFlow` (`hatBeta_coarse`: one block step toward the coarser lattice lowers
  the coupling by `slope · log(block)`; `flow_extinction`; `extinction_gt`), from their `History.Transfer`.

Not written: that the stiffness of a pair is its ergoregion, and what one rung does to it.

## What is here

**A pair of levels `x ≥ y > 0`** (the two horizons), closed through a twist of angle `θ` carried by the excited
level: `twistTrace x y θ = x + y cos θ`.

* **`neg_deriv2_log_twistTrace`**: minus the second derivative of `log (twistTrace)` at zero twist is
  `pairStiff x y = y/(x + y)`: the stiffness of the pair, in the sense of `cellStiff`, is the excited level's share.
* `ergoOut_equator`, `ergoOut_pole`, **`ergo_thickness`**: at the equator the outer ergosurface is at `x + y`, the
  outer horizon is at `x`, and the thickness of the ergoregion there is exactly `y`, the inner horizon.
* **`pairStiff_eq_ergo`**: **the stiffness is the ergosphere**: `pairStiff x y` is the equatorial thickness of the
  ergoregion divided by the radius of the ergosurface.
* `pairStiff_eq_velocity` (`(1 − velocity)/2`, `SurfaceGravity`), **`pairStiff_odds`** (the odds of the stiffness
  are `y/x`, the propagator), `stiffOf t = 1/(1 + e^{2t})`, `pairStiff_eq_stiffOf` (the stiffness at the touch angle
  `½ log(x/y)`), `stiffOf_le_iff` (it falls as the touch grows).

**On `E₈`.** `stiffE x = pairStiff (par x) (perp x)`, the stiffness of the pair of an icosian.

* `stiffE_eq_stiffOf`: it is `stiffOf (touchE x)`. `stiffE_odds`: its odds are `perp/par`.
* **`stiffE_iterate`**: after `k` rungs the stiffness is exactly `1/(1 + φ^{4k} · par/perp)`. The touch moves only by
  whole rungs of `2 log φ` (`E8Touch.touchE_up`), so the stiffness takes only these values: it does not drift, it
  holds and then drops a rung.
* **`stiffE_iterate_le`**: after `k` rungs it is at most `φ^{−4k}` times the starting odds `perp/par`. (An identity
  of the levels of `E₈`. The rate per unit of physical time is the number of rungs in that time, which nothing here
  fixes.)

**The door.** `A1gStiffRungsAt C o`: at all large lattices, at some period `N`, the stiffness of the cube-fixed pair
of their slice (at its touch angle `y`, `sA(N) = 4 cosh² y`) is at most the `E₈` stiffness `k` rungs down, with
`2k ≥ c · a N + 2`: the stiffness has stepped down a number of rungs linear in the physical time.
**`a1gRungAt_of_stiffRungs`**: then the open step `A1gRungAt C o`.

## What it gives

Tom's sentence is an identity for a pair of levels: its stiffness under a twist is the thickness of its ergoregion at
the equator over the radius of the ergosurface, and the odds of that stiffness are the propagator. On `E₈` the touch
is quantised, so the stiffness is: one rung multiplies its odds by `φ⁻⁴` and there is nothing between two rungs. A
definite drop per level is then not an estimate to be found; it is the only way the stiffness can change.

## What is not here

* **Their pair on the rungs.** The quantisation is a theorem about `E₈`. That the cube-fixed pair of their kernel
  takes those values is the hypothesis of the door; `A1gStiffRungsAt` is `E8Touch.A1gReadsE8At` read through
  `stiffOf`, and is not a weaker statement.
* **The clock below their reference level.** That the stiffness goes down one rung for each fixed dilation between
  their reference coupling and the end of the flow (`RicciFlow.flow_extinction`). Their theorem
  (`History.Transfer`) covers the levels from the cutoff down to the reference level only.
* **The stiffness of a pinned cell.** `StiffnessIteration.cellStiff` is the second derivative of the free energy of
  a pinned cell of their lattice in a twist of the field; `pairStiff` is the same quantity for a pair of levels and a
  twist carried by the excited one. No theorem here joins the two, and `ReferenceStiffness.IteratesFrom` is not
  touched.
* A pair with more than one excited level, and a twist under which the excited level has another charge.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ErgoStiffness

open Filter -- PORT: the source also opened `YangMills.E8Block`, `CubeSkeleton`, `PlaquetteLevels`, `BraidTime`, `GoldenCubeGap`, `YM`, `YM.Lattice` and `YM.Slice`, used only in the ranges cut below.
open scoped goldenRatio Topology

/-! ## The stiffness of a pair of levels under a twist -/

/-- The trace of a pair of levels closed through a twist of angle `θ` carried by the excited level. -/
def twistTrace (x y θ : ℝ) : ℝ := x + y * Real.cos θ

/-- **The stiffness of a pair of levels `x ≥ y`**: the excited level's share of the trace. -/
def pairStiff (x y : ℝ) : ℝ := y / (x + y)

lemma hasDerivAt_twist (x y θ : ℝ) : HasDerivAt (fun t => x + y * Real.cos t) (-(y * Real.sin θ)) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_mul y).const_add x
  exact h.congr_deriv (by ring)

lemma hasDerivAt_logTwist {x y : ℝ} (θ : ℝ) (hpos : 0 < x + y * Real.cos θ) :
    HasDerivAt (fun t => Real.log (x + y * Real.cos t)) (-(y * Real.sin θ) / (x + y * Real.cos θ)) θ :=
  (hasDerivAt_twist x y θ).log hpos.ne'

lemma hasDerivAt_slope {x y : ℝ} (hxy : x + y ≠ 0) :
    HasDerivAt (fun t => -(y * Real.sin t) / (x + y * Real.cos t)) (-(y / (x + y))) 0 := by
  have hnum : HasDerivAt (fun t => -(y * Real.sin t)) (-(y * Real.cos 0)) 0 :=
    ((Real.hasDerivAt_sin 0).const_mul y).neg
  have hden := hasDerivAt_twist x y 0
  have hd0 : x + y * Real.cos 0 ≠ 0 := by rwa [Real.cos_zero, mul_one]
  have h := hnum.div hden hd0
  refine h.congr_deriv ?_
  rw [Real.cos_zero, Real.sin_zero]
  simp only [mul_one, mul_zero, neg_zero, sub_zero]
  rw [div_eq_iff (pow_ne_zero 2 hxy)]
  have e : y / (x + y) * (x + y) = y := div_mul_cancel₀ y hxy
  linear_combination (x + y) * e

/-- **The stiffness of a pair is the excited level's share**: minus the second derivative, at zero twist, of the
logarithm of the twisted trace is `y/(x + y)`. -/
theorem neg_deriv2_log_twistTrace {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    -(deriv (deriv fun t => Real.log (twistTrace x y t)) 0) = pairStiff x y := by
  have hpos : ∀ t, 0 < x + y * Real.cos t := fun t => by
    have h1 : (0 : ℝ) ≤ Real.cos t + 1 := by linarith [Real.neg_one_le_cos t]
    have h2 := mul_nonneg hy.le h1
    linarith
  have hd : (deriv fun t => Real.log (twistTrace x y t))
      = fun t => -(y * Real.sin t) / (x + y * Real.cos t) :=
    funext fun t => (hasDerivAt_logTwist t (hpos t)).deriv
  have hne : x + y ≠ 0 := (by linarith : (0 : ℝ) < x + y).ne'
  rw [hd, (hasDerivAt_slope hne).deriv, neg_neg]
  rfl

-- PORT (unified-field-lean, 2026-12-24): the source's section "The stiffness is the ergosphere" (`ergoOut_equator`,
-- `ergoOut_pole`, `ergo_thickness`, `pairStiff_eq_ergo`) is cut here: it needs `ergoOut` of ym_gap's `CubeA1gTouch`, which is
-- not in this build. Source lines 136 to 165.

/-- The stiffness and the velocity of `SurfaceGravity`: `stiffness = (1 − velocity)/2`. -/
theorem pairStiff_eq_velocity {x y : ℝ} (h : x + y ≠ 0) :
    pairStiff x y = (1 - SurfaceGravity.velocity x y) / 2 := by
  unfold pairStiff SurfaceGravity.velocity
  have e : (1 : ℝ) - (x - y) / (x + y) = 2 * y / (x + y) := by
    rw [eq_div_iff h, sub_mul, one_mul, div_mul_cancel₀ _ h]
    ring
  rw [e]
  ring

/-- **The odds of the stiffness are the propagator**: `stiffness/(1 − stiffness) = y/x`. -/
theorem pairStiff_odds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    pairStiff x y / (1 - pairStiff x y) = y / x := by
  unfold pairStiff
  have hne : x + y ≠ 0 := (add_pos hx hy).ne'
  have h1 : 1 - y / (x + y) = x / (x + y) := by
    rw [eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne]
    ring
  rw [h1, div_eq_div_iff (div_pos hx (add_pos hx hy)).ne' hx.ne']
  ring

/-- The stiffness at the touch angle `t`: `1/(1 + e^{2t})`. -/
def stiffOf (t : ℝ) : ℝ := 1 / (1 + Real.exp (2 * t))

lemma stiffOf_pos (t : ℝ) : 0 < stiffOf t := by
  unfold stiffOf
  positivity

/-- The stiffness falls as the touch grows. -/
theorem stiffOf_le_iff {s t : ℝ} : stiffOf s ≤ stiffOf t ↔ t ≤ s := by
  unfold stiffOf
  have hs : (0 : ℝ) < 1 + Real.exp (2 * s) := by positivity
  have ht : (0 : ℝ) < 1 + Real.exp (2 * t) := by positivity
  rw [div_le_div_iff₀ hs ht, one_mul, one_mul, add_le_add_iff_left, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- The stiffness of a pair is the stiffness at its touch angle `½ log(x/y)`. -/
theorem pairStiff_eq_stiffOf {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    pairStiff x y = stiffOf ((Real.log x - Real.log y) / 2) := by
  unfold pairStiff stiffOf
  rw [show 2 * ((Real.log x - Real.log y) / 2) = Real.log x - Real.log y by ring, Real.exp_sub,
    Real.exp_log hx, Real.exp_log hy, div_eq_div_iff (add_pos hx hy).ne'
      (add_pos one_pos (div_pos hx hy)).ne']
  have e : x / y * y = x := div_mul_cancel₀ x hy.ne'
  linear_combination e

-- PORT (unified-field-lean, 2026-12-24): the source's sections "On `E₈`" and "The door" (`stiffE`, `stiffE_odds`,
-- `stiffE_eq_stiffOf`, `stiffE_iterate`, `stiffE_iterate_le`, `A1gStiffRungsAt`, `a1gRungAt_of_stiffRungs`) are cut here: they
-- need ym_gap's `E8Touch` and `PlaquetteLevels` (`touchE`, `propagator_iterate`, `A1gRungAt`), which import OpenAI's whole
-- construction. Source lines 213 to 286.

end YangMills.ErgoStiffness
