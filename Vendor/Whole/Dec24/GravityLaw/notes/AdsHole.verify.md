# AdsHole: check of the Lean

Verdict: the module compiles, uses only the three standard axioms, and all five targets are proved as asked. The defects below are
docstrings that say more than their statements, and one gap in the results beyond the targets.

## Build
- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.AdsHole`: `Build completed successfully (10772 jobs).` (dependencies replayed from cache).
- `scripts/lean_queue.sh …/Axioms/AdsHole.lean`: exit 0; 53 lines, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`, `partial def`: no hit in the module's files, comments included.

## Targets
1. ok. `isEinstein_hole` (Einstein.lean:176): every `n` (`d = n + 3`), every real `k`, `μ`, `L ≠ 0`, on `holeDomain`, nonempty by `holeDomain_nonempty` (:130).
   `d = 4`: :202, with the matrix at :182. `d = 5`: :231, matrix at :208. The Ricci tensor is that of `Defs.lean`.
2. ok. `lapse_eq_zero_iff` (Einstein.lean:345), `isKilling_dt`, `quad_dt_horizon`, `tendsto_kappaSq` (the limit), `ingoing_gradient_iff` (the sign),
   `isTemperature_iff` (Surface.lean:312). `IsTemperature` (:224) is the absence of a conical defect, not the closed formula. `F'(r₊) > 0` is a range condition.
3. ok. `temperature_heat` (Surface.lean:374), `isTemperature_iff_hecke` (:390), `hecke_horizon_of_einstein` (AdsHole.lean:76). Factor `4πL`; the tree's `d` is
   the boundary dimension `n + 2`. `k = 1`, which is the case the tree's `heat` describes.
4. ok. `isEinstein_btz` (Btz.lean:151), `btzN_eq_zero_iff`, `tendsto_kappaSq_btz`, `btz_law` (BtzHorizon.lean:121), which applies both halves of the tree's
   `btz_two_horizons`; `btzDomain_nonempty`.
5. ok. `tendsto_action_sub` (Action.lean:243), `hawkingPage_action` (:303), `offShell_of_action` (AdsHole.lean:55). The action is an integral of `Defs`'
   `scalarCurvature` plus the boundary term; the reference is thermal anti-de Sitter space with the circle matched on the wall. The tree's `freeEnergy` is in
   `RH.HorizonHecke` and `offShell` in `RH.HorizonFreeEnergy`; `Nov16/HawkingPage.lean` has no gravitational free energy.

## Tests (`compute/sage/gravity_law/AdsHole/verify/`)
- `check.sage.py`, `check.out`: a separate implementation of the `Defs` formulas. `R_ab = c g_ab` for `d = 3..6`, `k = 1, 0, −1, 7/10`, on both sides of the
  horizon, and for BTZ in all three regions; the two BTZ surface gravities; the conical ratio; `4πLT − heat`; and the action difference at a large cutoff
  against the closed form for `n = 1, 2, 3`, `r₊` below and above `L`. All agree. (Quick test, not a receipt.)
- `Sat.lean` compiles: the hypotheses of `hawkingPage_action` are satisfiable; `actionLimit` is the limit of the action difference at `period`; and a planar
  hole (`n = 1`, `L = 1`, `r₊ = 1/10`) breaks the inequality of `ramanujan_le_temperature`.

## Defects
- AdsHole/Surface.lean:402: "No anti-de Sitter hole is colder than the Ramanujan bound". The statement is for `k = 1`, `n ≥ 1`; it is false for the module's planar holes (`Sat.lean`).
- AdsHole/Metric.lean:307: "The horizon's chart is the round sphere, the plane or hyperbolic space". `horizon_quadric` says only that the points lie on the
  quadric; that the map is onto, one-to-one, or the inverse of stereographic projection is not stated. The induced metric is `horizon_chart`.
- AdsHole.lean:73: "the surface gravity at the horizon is `2πT`". The Lean gives the limit of `kappaSq` as `(2πT)²`; the sign is in `temperature_eq_kappa`, not in this theorem.
- AdsHole/Action.lean:353: "The entropy is a quarter of the horizon's area". `M` (`energy`, :338) is defined by its closed formula and `ω r₊^{n+1}` is not
  derived as the area of the metric's horizon; `actionLimit` (:334) is a closed formula that no theorem of the module ties by name to the limit
  (`Sat.lean` does, in one line). None of this enters a target.
