# TwoDim: dimension 2 and the half-plane

Module `Vendor.Whole.Dec24.GravityLaw.TwoDim`, namespace `RH.GravityLaw.TwoDim`. Every target is proved with no hypothesis
beyond the domain and smoothness conditions in its statement; no named `Prop` is assumed.

## Searched, and what was used

`rg --no-ignore --hidden` over the repository, in the Lean and then in `*.md *.sage *.py *.tex`: gaussianCurvature, ricci,
Christoffel, conformalCurvature, halfPlane metric, toHalfPlane, IsGeodesic, geodesic equation, gaussBonnet, hyperbolic area,
area form, volume of tile / fd / 𝒟, hypLap, Gowdy, wave map, Liouville's formula, Laplace–Beltrami. Matches were opened where
the line bore on a target; the long thesis chapters that matched only in prose were not read through, and `READ_KERR.md`,
`READ_BILLIARD.md`, `READ_THESIS.md` were seen only as search hits. No Lean in the matches had the geodesic equation or a
Ricci tensor of the half-plane.

Imported and used:

- `Ports/OpenaiErh/OAI/Geometry/IsometricImmersion/{Metric, Metrics/WarpedMetric}.lean`: `gaussianCurvature`,
  `warpedMetric`, `warpedMetric_smoothPositiveOn`.
- `Vendor/Whole/Nov17/YmGapNewer/LadderGap.lean`: `halfPlaneFactor`, `conformalCurvature`, `halfPlane_curvature`,
  `gaussianCurvature_hyperbolic`, `toHalfPlane`, `halfPlane_pullback`, `verticalPoint`, `circlePoint`, `vertical_isGeodesic`,
  `circle_isGeodesic`, `triRegion`, `triArea_eq_setIntegral`, `gaussBonnet_triangle`.
- `Definitions/Def_RH_Triangle_Scattering.lean`: `hypLap`.
- `Vendor/Whole/Dec21/BilliardBound/{Table, ReflectionGroup}.lean`: `table`, `mem_table_y`, `tile`.
- `Vendor/Whole/Dec22/HartnollAdelic/{WaveCoeff, WaveCount}.lean`: `HeckeWave`, `exists_heckeWave_seq`.
- `Vendor/FLT/Definitions/Def_AutomorphicForm_FundamentalDomainExactVolume.lean`: `setLIntegral_Ici_density`. (Its
  `volume_fd_eq` gives `π/3` for the full domain `𝒟`; `volume_tile` here is half of that.)

## Targets

| # | Lean | Status |
|---|---|---|
| 1 | `ricci_eq_gaussianCurvature_mul`, `scalarCurvature_eq_two_mul` | proved. `C²` at `p`, symmetric and positive definite near `p`. The proofs use only nondegeneracy at `p` (`RegularAt`, `ricci_eq_of_regular`), so they hold for Lorentzian metrics too. Also `einsteinTensor_eq_zero` |
| 2 | `isEinstein_halfPlane` | proved for `0 < κ` on `{y > 0}`. The curvature is `LadderGap.halfPlane_curvature` through `gaussianCurvature_eq_conformalCurvature`: the tree's `conformalCurvature`, defined by Liouville's formula, equals the curvature from the Riemann tensor for any `C²` nonvanishing factor. `pullback_toHP`: the pullback under `toHalfPlane κ` is `warpedMetric (hyperbolicWarp κ)`, Einstein on `ℝ²` (`isEinstein_warped`) |
| 3 | `pullback_gowdyMap`, `gowdyMap_bijOn`, `isEinstein_gowdyTarget` | proved |
| 4 | `isGeodesic_vertical`, `isGeodesic_circle`, `geodesic_classification`, `isGeodesic_iff`, `geodesic_dist` | proved; converse corrected, see below |
| 5 | `waveOp_halfPlane_one`, `waveOpC_halfPlane_eq_neg_hypLap`, `waveOp_re_eq_neg_hypLap`, `waveOp_im_eq_neg_hypLap` | proved. The first needs no regularity of `Φ`; the others take `F` of class `C²` at the point, which turns `hypLap`'s iterated `deriv` into partial derivatives. Join: `heckeWave_waveOpC`, `exists_waves_of_metric` |
| 6 | `metricArea_tile`, `triArea_tendsto_tile` | proved. `metricArea g S` is the integral of `√|det g|`. Also `metricArea_toCoord` (the metric's area is Mathlib's invariant measure), `metricArea_triangle` (Gauss–Bonnet from the area form), `iUnion_triRegion` (the tile is the union of the triangles over `0 < θ < π/6`), `triArea_ladder_tendsto_tile` (`n → ∞`) |

`billiard_space` states the results for `κ = 1` together.

## The correction to target 4

"Every geodesic of that metric is one of these" is false for `RH.GravityLaw.IsGeodesic` read alone. Lean's `deriv` is `0`
where a function has no derivative, so a curve that sits at height 1 for `t < 0` and at height 2 for `t ≥ 0` satisfies the
equation at every `t`: `isGeodesic_stepCurve`. The true statement takes the curve in `{y > 0}` with its components and their
first derivatives differentiable. `IsGeodesic` quantifies over all `t : ℝ`, so the classification is of curves defined for all
time; geodesic segments on an interval are not covered. A constant curve is the vertical family with `a = 0`.

Anyone using `IsGeodesic` elsewhere in this folder needs the same two hypotheses for a converse.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.TwoDim` ended with `✔ [10950/10950] Built Vendor.Whole.Dec24.GravityLaw.TwoDim (6.9s)`
and `Build completed successfully (10950 jobs).` No scratch computation was needed.

## Next step

The geodesic flow on the tile with reflection at the walls (item B2 of `NEEDS.md`), from `isGeodesic_iff` and the reflection
group `RH.BilliardBound.W`. `Vendor.lean` does not import this module yet.

## Axioms (`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/TwoDim.lean`)

```
'RH.GravityLaw.TwoDim.coordPartial_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.christoffel_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.metric_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.riemann_lower_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.ricci_eq_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.ricci_eq_gaussianCurvature_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.scalarCurvature_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.einsteinTensor_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.christoffel_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.waveOp_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.gaussianCurvature_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.gaussianCurvature_eq_conformalCurvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.TwoDim.christoffel_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.posDef_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.gaussianCurvature_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isEinstein_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.scalarCurvature_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.pullback_toHP' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isEinstein_warped' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.pullback_gowdyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.gowdyMap_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isEinstein_gowdyTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isGeodesic_vertical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isGeodesic_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.geodesic_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isGeodesic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.geodesic_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.isGeodesic_stepCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.waveOp_halfPlane_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.waveOpC_halfPlane_eq_neg_hypLap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.waveOp_re_eq_neg_hypLap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.waveOp_im_eq_neg_hypLap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.heckeWave_waveOpC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.exists_waves_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.areaForm_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.metricArea_toCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.metricArea_tile_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.metricArea_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.volume_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.metricArea_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.iUnion_triRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.triArea_tendsto_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.triArea_ladder_tendsto_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.TwoDim.billiard_space' depends on axioms: [propext, Classical.choice, Quot.sound]
```
