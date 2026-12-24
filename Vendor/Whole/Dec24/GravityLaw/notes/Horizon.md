# Horizon: the horizon quantities derived from the Kerr metric

Lean: `Horizon.lean` (first law with every quantity from the metric), `Horizon/Basic.lean` (metric field, inverse, Killing fields),
`Horizon/Generator.lean` (null generator, surface gravity), `Horizon/AreaLaw.lean` (area, first law, Smarr, CFT temperatures),
`Horizon/Ingoing.lean` (ingoing coordinates, Killing horizon). Namespace `RH.GravityLaw.Horizon`.

## Search

`rg --no-ignore --hidden -i` over all `*.lean`, then `*.md *.sage *.py *.tex`, for: surface gravity, horizon generator, smarr,
first law, ingoing, killing, boyer, eddington, Kerr. The Lean list was cut at 80 file names and the notes list was narrowed to
smarr / horizon generator / ingoing kerr / surface gravity; not every matching file was opened. For what the Kerr files state,
`READ_KERR.md` was used as the index.

Reused (imported):
- `Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean`: `kerr`, `horE`, `horG`, `rp_pos`.
- `Vendor/Whole/Nov07/KerrComplexTime.lean`: `rp`, `rm`, `kp`, `km`, `omp`, `omm`, `D`, `delta_eq`, `rp_sq_add`, `rm_sq_add`,
  `tortoise_hasDerivAt`.
- `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`: `area`, `innerArea`, `angMom`; `Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`: `tL`, `tR`.

Seen, not used: `OAI.CKSSchwarzschild.advancedMetric` (`intake/raw/openai_knp/CKSBondiPenrose.lean:3150`), the spherical case in
horizon-regular coordinates, stated on `ℝ × E3`, not as a `MetricField`; `YMGap/SurfaceGravity.lean`, closed formulas in two eigenvalues.

## Targets

All are proved with no named hypothesis.

| Target | Lean | Range | Note |
|---|---|---|---|
| 1 metric field | `kerrBL`, `quad_kerrBL`; `eq_kerrBL_of_quad`, `inverseMetric_kerrBL`, `det_kerrBL_ne_zero` | every `M a p`; the last two on `kerrDomain` | KerrVacuum's metric was not on disk when this was written; `eq_kerrBL_of_quad` makes any symmetric field with this quadratic form equal to this one |
| 2 Killing | `isKilling_dt`, `isKilling_dphi`, `isKilling_kerrBL` | `kerrDomain`; exterior nonempty (`exterior_nonempty`) | |
| 3 generator | `quad_chi_horizon`, `eventually_generator_timelike`, `omega_unique` | `0 ≤ a < M` | null at every latitude; negative on one `r`-interval for all `t, θ, φ`; uniqueness from one latitude with `sin θ ≠ 0` |
| 4 surface gravity | `tendsto_surfaceGravity`; `tendsto_surfaceGravity_inner` for `km` | `0 ≤ a < M`; inner `0 < a < M` | corrected, see below |
| 5 area | `area_eq_integral`, `area_eq_integral_kerrBL`, `innerArea_eq_integral` | `0 ≤ a ≤ M`, `0 < M`; inner `0 < a ≤ M` | extremal included |
| 6 first law, Smarr | `first_law`, `first_law_mass`, `smarr`, `smarr_angMom` | `0 < M`, `|J| < M²` | both signs of `J` |
| 7 ingoing | `kerrIn`, `contDiffAt_kerrIn`, `det_kerrIn_ne_zero`, `pullback_kerrIn`, `pullback_kerrIn_exterior`, `horizon_gradient` | `0 ≤ a < M` | every latitude; pullback on all of `Σ ≠ 0`, `r ≠ r±` |

**Correction to 4.** The target said "for every theta". On the axis (`sin θ = 0`) the Boyer–Lindquist matrix is singular, Lean's matrix
inverse is `0`, and the expression is `0` for every `r` (`radialKappaSq_axis`), while `κ₊² > 0`. The theorem therefore has the
hypothesis `sin θ ≠ 0`. `horizon_gradient`, in ingoing coordinates, gives `κ₊` at every latitude, the axis included.

**Choice in 5.** `innerE`, `innerG` are defined here from `kerr` at `r = r₋`, as `horE`, `horG` are at `r₊`.

**Beyond the targets.**
- `first_law_of_metric`, `smarr_of_metric`: for any numbers `Ω`, `κ` with `∂_v + Ω∂_φ̃` null and `∂_μ g(χ,χ) = −2κ χ_μ` at one point of the
  horizon off the axis, the integral of the induced area element has derivative `(8π/κ) dM − (8πΩ/κ) dJ`. `horizon_data_iff`: these
  numbers are exactly `omp` and `kp`; `exists_horizon_data`: they exist for every sub-extremal `(M, J)`.
- `tR_eq`: `T_R = κ₊/(2π Ω₊)`; `tL_mul_area`: `T_L (A₊ − A₋) = T_R (A₊ + A₋)`.
- `inner_horizon_gradient`: at `r₋` the sign is `+2κ₋`; `kappa_unique`; `ingoing_inverse`.

What stays a definition: the radius `r₊` is the root of `Δ` (`delta_eq`), and `J = Ma` is the tree's `angMom`. Neither `M` nor `J` is
derived here from an integral at infinity.

## Next step

- When KerrVacuum is built: apply `eq_kerrBL_of_quad` to its `kerrBL`, so its vacuum theorem and these are about one metric field.
- `M` and `J` as Komar integrals of `∂_t` and `∂_φ`.
- `kerrIn` is vacuum across `r = r₊`, from the vacuum theorem for `kerrBL` and the pullback.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Horizon`: `Build completed successfully (9906 jobs).`

`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/Horizon.lean`:

```
'RH.GravityLaw.Horizon.quad_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.eq_kerrBL_of_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.inverseMetric_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.det_kerrBL_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.exterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.isKilling_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.isKilling_dt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.isKilling_dphi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.isKilling_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.quad_chi_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.omega_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.eventually_generator_timelike' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.tendsto_surfaceGravity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.radialKappaSq_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.tendsto_sqrt_surfaceGravity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.tendsto_surfaceGravity_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.area_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.area_eq_integral_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.innerArea_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.first_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.first_law_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.smarr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.smarr_angMom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.tR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.tL_mul_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.contDiffAt_kerrIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.det_kerrIn_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.ingoing_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.pullback_kerrIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.pullback_kerrIn_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.jacobian_mulVec_tphi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.isKilling_kerrIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.lower_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.horizon_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.inner_horizon_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.kappa_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.horizon_data_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.first_law_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.smarr_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Horizon.exists_horizon_data' depends on axioms: [propext, Classical.choice, Quot.sound]
```
