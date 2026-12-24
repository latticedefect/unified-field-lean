# TwoDim: check of the Lean

Files read in full: `TwoDim.lean`, `TwoDim/{Ricci,Conformal,HalfPlane,Geodesic,Laplace,BilliardWave,Area}.lean`,
`Axioms/TwoDim.lean`, `notes/TwoDim.md`, and `Defs.lean`, `OpenaiTwo.lean`. The tree's objects the statements use were read at
their definitions (LadderGap, OpenAI's `Metric.lean`, `hypLap`, `tile`, `table`, `HeckeWave`).

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.TwoDim`: `Build completed successfully (10950 jobs).`, exit 0.
`scripts/lean_queue.sh .../Axioms/TwoDim.lean`: exit 0, 44 lines, each `[propext, Classical.choice, Quot.sound]`.
No sorry, axiom, native_decide, unsafe, implemented_by, #eval or admit in the module's files.

## Targets

| # | Lean | Verdict |
|---|---|---|
| 1 | `Ricci.lean:223`, `Ricci.lean:240` | ok |
| 2 | `HalfPlane.lean:101` | ok, for `0 < κ`; `LadderGap.halfPlane_curvature` applies through `gaussianCurvature_eq_conformalCurvature`, `halfPlane_pullback` through `pullback_toHP` |
| 3 | `HalfPlane.lean:176`, `HalfPlane.lean:196` | ok, Einstein on all of `ℝ²` |
| 4a | `isGeodesic_vertical`, `isGeodesic_circle` (`Geodesic.lean`) | ok |
| 4b | `Geodesic.lean:161`, `Geodesic.lean:256` | ok under regularity: components and first derivatives differentiable, curve in `{y > 0}`, all `t : ℝ` |
| 5 | `Laplace.lean:31`, `:53`, `:84`, `:90` | ok; the `hypLap` forms take `F` of class `C²` at the point |
| 6 | `Area.lean:162`, `Area.lean:279` | ok; the area is the integral of `√|det g|` |

No hypothesis is a named `Prop` or contradictory; the domains are nonempty (`upperHalf_nonempty`).

## Independent computation

`compute/sage/gravity_law/TwoDim/verify/check.sage`, from the formulas of `Defs.lean`: Ricci `= K g` and `R = 2K` at a point for a generic
Riemannian metric and (Ricci only) a Lorentzian one, targets 2, 3 and 5 symbolically, the geodesic equation on both families
at a point (and a control curve that fails it), the tile's area and three triangles. All agree with the Lean's signs and factors.

## Text that says more than the Lean

- `Geodesic.lean:14` and `:355`, and `notes/TwoDim.md` ("needs the same two hypotheses"): the counterexample
  `stepCurve` fails only the first differentiability hypothesis. Its derivative is `0` everywhere, so it satisfies the second
  (`compute/sage/gravity_law/TwoDim/verify/Step.lean`, `stepCurve_second`, compiled). Nothing shows the second is needed. On paper it follows
  from the others: where the velocity is not zero the equation forces both derivatives to be differentiable, the speed is
  constant on such an interval, and a derivative cannot jump to 0 at its end. That argument is not in Lean.
- `Geodesic.lean:16`: "the free motion between two bounces" is a segment; `IsGeodesic` is over all `t : ℝ`, and no statement
  covers a curve on an interval.
- `Geodesic.lean:254` and `TwoDim.lean` (`billiard_space`): the "vertical lines" include the constant curves (`a = 0`), which
  these two docstrings omit (`Geodesic.lean:158` says it).
- `Area.lean:15`: "phase space" of finite volume; the Lean gives the area of the tile, the configuration space.
- `HalfPlane.lean:14`: "the space the Gowdy wave map goes to"; no statement of the module is about a wave map.
- `Laplace.lean:53`, `:84`, `:90`: the docstrings omit the `C²` hypothesis.
