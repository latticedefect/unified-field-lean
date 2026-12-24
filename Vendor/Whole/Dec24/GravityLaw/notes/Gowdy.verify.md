# Gowdy: check of the module

Read in full: `Defs.lean`, `Gowdy.lean`, the twelve files of `Gowdy/`, `Axioms/Gowdy.lean`, `notes/Gowdy.md`,
`TwoDim/HalfPlane.lean`, `TwoDim/Geodesic.lean`.

## Compile, constructs, axioms

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Gowdy`: `Build completed successfully (8732 jobs).`
- `scripts/lean_queue.sh …/Axioms/Gowdy.lean`: exit 0; 34 theorems, each `[propext, Classical.choice, Quot.sound]`
  (`compute/sage/gravity_law/Gowdy/verify/axioms.out`).
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`: none in the module's files.

## Targets

1. **ok.** `gowdy_isVacuum_iff` (Ricci.lean:182). `gowdy` is the metric of the target (`quad_gowdy`, Metric.lean:40),
   `IsVacuum` is that of `Defs.lean`; both directions; hypotheses: `V` open, `P`, `Q`, `λ` C² on `V`. An independent Sage
   computation of Ricci from the formulas of `Defs.lean`, for one choice of non-solution `P`, `Q`, `λ` at two points, agrees with
   the table `ric` (Ricci.lean:75) to 2e-15 (`ricci.sage`, `ricci.out`).
2. **ok.** `isWaveMap_gowdyTarget_iff` (WaveMap.lean:192), `isWaveMap_halfPlane_iff` (WaveMap.lean:311). `tension` is the general
   one, from `waveOp` and `christoffel`. The target metric is `TwoDim.halfPlane 1`, the metric of `TwoDim.billiard_space`. The source
   metric (three-dimensional, WaveMap.lean:40) is the module's choice; the target text names none.
3. **ok.** `homogeneous_iff_geodesic` (Homogeneous.lean:56), `homogeneous_iff_halfPlane` (:76), `homogeneous_classification`
   (:106), `homogeneous_speed` (:121). Stated for solutions on all `τ ∈ ℝ`, not on `{τ > T0}`.
4. **ok.** `asymptotic_velocity` (Solution.lean:225), `cone_asymptotic_velocity` (:141), `vacuum_asymptotic_velocity` (:278).
   Hypotheses: C³, periodic in `θ`, the field equations (or `IsVacuum`). Every `θ`, no smallness, no named Prop. The hypotheses
   are met: `wavy_isGowdySolution` (Example.lean:230), `wavy_isVacuum` (:217), with `wavy_depends` (:239).
5. **ok.** `hasDerivAt_energy` (Energy.lean:135), `energy_antitone` (:147), `energy_tendsto` (:155).

Numerical run for 4 and 5 (`evolve.py`, `evolve.out`): one solution with `Q ≠ 0`, period 2π, `τ` from 0 to 12.
`dE/dτ` agrees with the formula; `max |e^P Q_τ|` falls from 0.37 to 0.0036 and `max e^(−τ)|P_θ|` from 0.20 to 1.1e-5; `E = 0.842480`
against `½∫P_τ² = 0.842466` at `τ = 12`.

## Docstrings that say more than the Lean

- `Gowdy.lean:17-18` ("one free flight in the billiard's half-plane for each point") and `Gowdy/Solution.lean:14-15` ("the
  statement that the billiard of one point describes many points"): the Lean gives the limit of the velocity and the vanishing of
  the terms; it does not state that `(Q, e^(−P))(·, θ)` approaches a geodesic, and it has no bounces.
- `Gowdy.lean:44-48` (`points_decouple`): "a function `v` on the circle", but `v : ℝ → ℝ` and its periodicity is not stated (same at
  `Energy.lean:153`); "all terms with `θ`-derivatives" does not include `λ_θ`, which is in `vacuum_asymptotic_velocity` only.
- `Gowdy/Solution.lean:274-277`: "every term with a `θ`-derivative" covers the terms in `P`, `Q` and `e^(−τ) λ_θ`; `λ_θθ` is not stated.
- `Gowdy/Energy.lean:146`: "toward the singularity"; no singularity is stated or proved.

## Not stated

- The example's velocity: by its formula `P_τ = v + f'(τ) cos θ` with `f' → 0`, so its limit is the constant `v`. No example in the
  Lean has a limit velocity that depends on `θ`.
- From Ringström 2009: uniformity over the circle, regularity of `v`, `|v| < 1` on an open dense set, curvature blow-up
  (as `notes/Gowdy.md` says).
- `Vendor.lean` has no line for these modules.
