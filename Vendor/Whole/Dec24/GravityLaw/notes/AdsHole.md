# AdsHole: the horizon that is a Hecke factor is the horizon of a solution of Einstein's equations

Files: `AdsHole.lean`, `AdsHole/Metric.lean`, `AdsHole/Einstein.lean`, `AdsHole/Surface.lean`, `AdsHole/Action.lean`, `AdsHole/Btz.lean`,
`AdsHole/BtzHorizon.lean`, `Axioms/AdsHole.lean`. Namespace `RH.GravityLaw.AdsHole`. No scratch computations were needed: Lean checked the
Ricci tensor against the definitions directly.

## Searched

`rg --no-ignore --hidden -i` from the repository root, no directory left out:

- `*.lean`: `HorizonFreeEnergy | Schwarzschild near AdS | BTZ | birmingham | hawking.?page | SAdS | thermal ads | topological black hole |
  on-shell action | Gibbons.?Hawking`; `*.md, *.sage, *.py, *.tex`: `BTZ | hawking.?page | AdS.?Schwarzschild | on-?shell action`. Both lists
  were cut at 80 files. Not every matching file was opened.
- `*.lean` in `intake`, `.lake/ym_gap`, `.lake/alpoge_dl`, `.lake/flt_fetch`, `Ports`, `Vendor`: `btz | surface gravity | conical |
  anti-de Sitter | einstein metric | constant curvature`, the first 25 lines of each.

Read and reused (imported):

- `Calculus/{Partial,Curvature,Diagonal}.lean`: `ricci_diagExp`, `ricci_congr`, `ricci_of_isOpen`, `isLorentzianAt_diagExp`.
- `Horizon/Generator.lean`: `radialKappaSq`. `Horizon/Ingoing.lean` was the model for the regular coordinates.
- `Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean`: `heat`, `degree`, `hecke`, `freeEnergy`, `horizon_iff_root`, `ramanujan_le_hecke`,
  `freeEnergy_neg_iff`.
- `Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean`: `offShell`, `offShell_hecke`.
- `Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean`: `tAdS`.
- `Vendor/Whole/Nov07/KerrComplexTime.lean`: `btz_two_horizons`.

Read, not used: `Vendor/Whole/Nov16/HawkingPage.lean` (the gauge theory on `S³`; the gravitational free energy is in `HorizonHecke` and
`HorizonFreeEnergy`).

## Targets

Every target is proved with no named hypothesis.

| Target | Lean | Range |
|---|---|---|
| 1 metric, Einstein, general `d = n + 3 ≥ 3` | `hole`, `ricci_stat`, `isEinstein_hole`, `einsteinEquation_hole`, `isLorentzianAt_hole`, `holeDomain_nonempty` | all real `k`, `μ`; `L ≠ 0`; `r > 0`, `f ≠ 0`, `1 + k|x|²/4 ≠ 0` |
| 1 `d = 4`, `d = 5` | `hole_four_eq`, `isEinstein_hole_four`, `hole_five_eq`, `isEinstein_hole_five` | same |
| 1 the chart | `horizon_quadric`, `horizon_chart` | `k = 1, 0, −1` |
| 2 horizon, Killing, surface gravity, temperature | `lapse_eq_zero_iff`, `lapse_pos`, `isKilling_dt`, `quad_dt_horizon`, `tendsto_kappaSq`, `ingoing_gradient_iff`, `isTemperature_iff`, `temperature_eq_kappa` | any `F` that is `C²` at a zero with `F' ≠ 0` (`F' > 0` for the temperature); `lapse_pos` needs `k ≥ 0` |
| 3 Hecke | `deriv_lapse_heat`, `temperature_heat`, `isTemperature_iff_hecke`, `ramanujan_le_temperature`, `temperature_five` | `k = 1`; Hecke statements `n ≥ 1` |
| 4 BTZ | `btz`, `isEinstein_btz`, `btzN_eq_zero_iff`, `tendsto_kappaSq_btz`, `btz_law`, `btz_zero` | `btz_law`: `0 < r₋ < r₊` |
| 5 Hawking–Page | `action`, `action_euclid`, `tendsto_action_sub`, `hawkingPage_action`, `offShell_of_action` | `k = 1`, `L, r₊ > 0`; sign and `offShell` need `n ≥ 1`, `G > 0` |
| all in one | `hecke_horizon_of_einstein` | `n ≥ 1`, `L, r₊ > 0` |

**Choices and the factors found.**

- The chart of the horizon is conformally flat, `r² |dx|²/(1 + k|x|²/4)²`, so all three horizons and all dimensions are one diagonal metric.
  `horizon_chart` says it is the metric induced on the quadric `k|X|² + Z² = 1`; for `k = 1` that is the unit sphere less one point. The
  usual `(θ, φ)` form is not stated.
- **The tree's `d` is the dimension of the boundary**, `d_tree = n + 2`, one less than the spacetime dimension. With `ρ = r₊/L`,
  `4πLT = heat (n + 2) ρ`; the factor is `4πL`.
- For the other horizons `L f'(r₊) = (n + 2)ρ + nk/ρ` (`deriv_lapse_curv`): the join with `heat` is for `k = 1` only.
- `kappaSq` is the full gradient `|∇N|²/(4N)`. In dimension 4 it equals `Horizon.radialKappaSq` on this metric (`kappaSq_eq_radialKappaSq`).
- The temperature is defined by a law (`IsTemperature`): circumference of the thermal circle over its proper radius `∫ √g_rr` tends to `2π`.
- The action is `−(1/16πG)∫√g(R − 2Λ) − (1/8πG)∮√h K`, `R` being `scalarCurvature` of `Defs.lean`. `√h K` is `√(g^{rr}) ∂_r √h`, which is the
  extrinsic curvature for metrics without `r`-cross terms, as both here are. The integral is iterated over `τ`, `r`, `x`.
- The periods are matched by equal proper length at the wall. Then `ΔI → β (ω Lⁿ/16πG) freeEnergy (n + 2) ρ`: the tree's "positive factor" is
  `ω Lⁿ/(16πG)`. `ω` (`omega`) is the integral of the volume density of the unit horizon over the chart, proved finite and positive; its closed
  form is not stated.

**Beyond the targets.** `lapse_of_isEinstein`: Einstein's equations force `F = k − μ/rⁿ + r²/L²` for a static metric of this shape, on any
`r > a ≥ 0` where `F` is `C²` and nonzero. `pullback_ingoing`, `ingoing_mul_inv`: coordinates regular across the horizon. `entropy_of_action`:
`βM − I = ω r₊^{n+1}/(4G)`, a quarter of the horizon's area; `hasDerivAt_actionLimit`: `dI = M dβ` along the family.

## Next step

- The rotating hole in three dimensions: its temperature and action by the same two laws (here only the surface gravities).
- `M` is defined as `ω(n + 1)μ/(16πG)` and shown to be `dI/dβ`; not derived from an integral at infinity.
- The ingoing metric is Einstein across `r = r₊` (`pullback_ingoing` with `Covariance.isEinstein_pullback_iff` off the horizon, continuity on it).

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.AdsHole`: `Build completed successfully (10772 jobs).`

`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/AdsHole.lean`:

```
'RH.GravityLaw.AdsHole.horizon_quadric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.horizon_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.ricci_stat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.scalarCurvature_of_einstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.einsteinEquation_of_isEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.holeDomain_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isEinstein_stat_lapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isEinstein_hole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.hole_four_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isEinstein_hole_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.hole_five_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isEinstein_hole_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isLorentzianAt_hole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.einsteinEquation_hole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.lapse_of_isEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.lapse_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.deriv_lapse_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.lapse_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isKilling_dt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.quad_dt_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.tendsto_kappaSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.kappaSq_eq_radialKappaSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.ingoing_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.pullback_ingoing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.ingoing_gradient_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.exists_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.tendsto_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isTemperature_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.temperature_eq_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.deriv_lapse_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.deriv_lapse_curv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.temperature_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isTemperature_iff_hecke' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.ramanujan_le_temperature' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.temperature_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.quad_btz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isEinstein_btz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.isKilling_corot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.btzN_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.quad_corot_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.tendsto_kappaSq_btz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.btz_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.btzDomain_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.btz_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.integrable_sphereDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.omega_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.action_euclid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.tendsto_action_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.hawkingPage_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.offShell_of_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.entropy_of_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.hasDerivAt_actionLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.AdsHole.hecke_horizon_of_einstein' depends on axioms: [propext, Classical.choice, Quot.sound]
```
