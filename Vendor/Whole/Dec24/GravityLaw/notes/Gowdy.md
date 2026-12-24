# Gowdy

Lean: `Gowdy.lean` (imports all below) and `Gowdy/{Metric, Symbols, Ricci, WaveMap, Homogeneous, Null, Bounds, Cone,
Velocity, Solution, Energy, Example}.lean`. Namespace `RH.GravityLaw.Gowdy`.

## Searched and reused

`rg --no-ignore --hidden -i` over the whole tree (Lean, md, sage, py, tex) for `gowdy|ringstr|wave.?map|asymptotic.?velocity`,
and over `intake Vendor Ports Theorems Definitions docs .lake/{ym_gap,alpoge_dl,flt_fetch}` for
`velocity.?term|AVTD|belinski|gowdy|harmonic map`. Matches on the subject: `TwoDim/HalfPlane.lean` only (`gowdyTarget`,
`gowdyMap`, `pullback_gowdyMap`). The other matches of the first search were Mathlib files, the GOLDEN_KERR note (line 95, a
map of waves) and the Turok paper's notes (no line on Gowdy or wave maps); of the second, the Clerck and Hartnoll reference
notes and two paper sources under `scratch_rescue_2026-12-24`, matched by `belinski` and not read.

- `Defs.lean`; `Calculus` (partials, `ricci_of_eventuallyEq`, `inverseMetric_*`).
- `TwoDim/HalfPlane.lean`: `gowdyTarget`, `gowdyMap`, `halfPlane`, `christoffel_halfPlane`.
- `TwoDim/Geodesic.lean`: `isGeodesic_halfPlane_iff`, `isGeodesic_iff`, `geodesic_dist` (on `LadderGap`'s
  `verticalPoint`, `circlePoint`).

Sage: `compute/sage/gravity_law/Gowdy/gowdy_ricci.sage` (output `gowdy_ricci.out`) computes the Ricci tensor from the formulas of `Defs.lean`
over a jet ring; `gen_lean.sage` prints the Lean tables `gam`, `gamT`, `gamX`.

## Targets

1. **Metric and vacuum equations: proved, no hypothesis beyond C².** `gowdy`, `quad_gowdy` (the line element),
   `isLorentzianAt_gowdy`, `ricci_gowdy`, `gowdy_isVacuum_iff` over any open set of the `(τ, θ)` plane. Sage and Lean
   agree with the convention as given; nothing was corrected.
2. **Wave map: proved, with the source metric named.** `tension`, `IsWaveMap` are general definitions.
   `isWaveMap_gowdyTarget_iff` (target `dP² + e^(2P) dQ²`), `isWaveMap_halfPlane_iff` (target `(dx² + dy²)/y²`, map
   `(Q, e^(−P))`). Made precise: the target text names no source metric. The one used is three-dimensional,
   `−e^(−2τ) dτ² + dθ² + e^(−2τ) dχ²`, with maps that do not depend on `χ`; the flat metric `−e^(−2τ) dτ² + dθ²` in two
   dimensions gives an extra first-order term.
3. **No `θ`-dependence: proved.** `homogeneous_iff_geodesic`, `homogeneous_iff_halfPlane`, `homogeneous_classification`
   (vertical lines and half-circles, parameter `aτ + b`), `homogeneous_speed` (constant speed; hyperbolic distance
   `|a||s − t|`), `kasner_isVacuum`. The half-plane versions take `p`, `q` twice differentiable.
4. **Decoupling: proved at every point, no named hypothesis.** `asymptotic_velocity`: for `P`, `Q` C³ on `{τ > T0}`,
   periodic in `θ`, solving the field equations, at every `θ₀` there is a `v` with `P_τ → v`, `e^P Q_τ → 0`, and
   `e^(−2τ) P_θ²`, `e^(2P−2τ) Q_θ²`, `e^(−2τ) P_θθ`, `e^(P−2τ) Q_θθ`, `P_ττ`, `e^P Q_ττ → 0`. `cone_asymptotic_velocity`: the
   same uniformly on `|θ − θ₀| ≤ e^(−τ)`. `vacuum_asymptotic_velocity`: the same from `IsVacuum` of the metric, with
   `λ_τ → v²`. `homogeneous_velocity_sq`: with no `θ`-dependence `v²` is the geodesic's speed squared.
   Not stated here: uniformity over the whole circle, regularity of `v` in `θ`, `|v| < 1` on an open dense set, and
   curvature blow-up (the rest of Ringström 2009).
5. **Energy: proved.** `energy`, `hasDerivAt_energy` (`E' = −∫ e^(−2τ)(P_θ² + e^(2P) Q_θ²)`), `energy_antitone`, and
   `energy_tendsto`: `E(τ) → ½ ∫ v(θ)² dθ`.

`points_decouple` joins 1, 2, 4 and 5 on one vacuum metric. `Example.lean`: `P = vτ + f(τ) cos θ`,
`f(τ) = ∫_0^{2π} cos(e^(−τ) sin φ) dφ`, `Q = 0`, with its `λ`, is vacuum on all of `ℝ⁴`, meets the hypotheses with period `2π`,
and depends on `θ` (`wavy_isVacuum`, `wavy_isGowdySolution`, `wavy_depends`).

## The proof of 4

`a = (P_τ + e^(−τ)P_θ, e^P(Q_τ + e^(−τ)Q_θ))`, `b` the same with `−`. Along the null curves `|a|²' = −|a|² + a·b`, so the
maximum of `|a|²`, `|b|²` over a backward-closed region does not increase (`max_principle`). The transverse derivatives
satisfy a damped equation, so they are bounded (`exists_bounds`). On `|θ − θ₀| ≤ e^(−τ)` the maximum has a limit `L`; near a
point where it is nearly attained `a − b` is nearly `0` on the whole backward cone (`near_max_cone`), which gives
`|a|², |b|² → L`, `a − b → 0` (`cone_limit`). On the edge `θ = θ₀ + e^(−τ)`, `a₁' = L − a₁² + o(1)`, so `a₁ → ±√L`
(`riccati_limit`), and the other null curves carry this to the whole interval (`cone_velocity`).

## Next step

`|v| < 1` off a small set of `θ` and the limit of the metric at each `θ` as a Kasner metric with exponents in `v`.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Gowdy`:

```
✔ [8731/8732] Built Vendor.Whole.Dec24.GravityLaw.Gowdy.Example (4.2s)
✔ [8732/8732] Built Vendor.Whole.Dec24.GravityLaw.Gowdy (3.7s)
Build completed successfully (8732 jobs).
```

`Axioms/Gowdy.lean`:

```
'RH.GravityLaw.Gowdy.quad_gowdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.isLorentzianAt_gowdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.christoffel_gowdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.ricci_gowdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.lambda_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.gowdy_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.isWaveMap_gowdyTarget_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.isWaveMap_halfPlane_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.homogeneous_iff_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.homogeneous_iff_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.homogeneous_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.homogeneous_speed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.kasner_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.homogeneous_velocity_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.max_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.NullSys.exists_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.near_max_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.cone_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.riccati_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.cone_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.cone_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.IsGowdySolution.nullSys' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.cone_asymptotic_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.asymptotic_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.lambda_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.vacuum_asymptotic_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.hasDerivAt_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.energy_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.energy_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.points_decouple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.hasDerivAt_modeD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.wavy_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.wavy_isGowdySolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Gowdy.wavy_depends' depends on axioms: [propext, Classical.choice, Quot.sound]
```
