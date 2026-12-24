# KerrGeodesic: geodesics of the hole

Lean: `KerrGeodesic.lean` (imports all) and `KerrGeodesic/{General, Kerr, Principal, Photon, Carter, Schwarzschild, Isco}.lean`.
Namespace `RH.GravityLaw.KerrGeodesic`. No hypothesis is left as a named Prop.

## Search

`rg --no-ignore --hidden -i` over the repository (`.lake/packages` and `intake/raw/research/scratchpads` filtered out) for
geodesic, carter, killing, isco, innermost, photon sphere, photonorbit, principal null, boyer, kerr in `*.lean`; carter, isco, innermost
stable, photon sphere, photon orbit, principal null, boyer in `*.md *.sage *.py *.tex`. The file lists were cut at 60 to 150 names, so
not every matching file was opened; nothing here is a claim that a statement is absent from the repository.

Reused (imported):
- `GravityLaw/Horizon/Basic.lean`: `kerrBL`, `quad_kerrBL`, `kerrDomain`, `det_kerrBL_ne_zero`, `isKilling_dt`, `isKilling_dphi`.
- `GravityLaw/Horizon/Ingoing.lean`: `kerrIn`, `rstar`, `rsharp`, `toIngoing`. `rstar` is the function of
  `RH.KerrComplexTime.tortoise_hasDerivAt` (`Vendor/Whole/Nov07/KerrComplexTime.lean:149`), and its derivative there is used.
- `GravityLaw/Calculus`: the rules for `coordPartial`.
- `Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean`: `RH.QueensKerr.kerr`.
- `Definitions/Def_U64_KerrOrbits.lean` (`PhotonOrbit`, `kerrHorizon`, `mass`, `spinSq`) and the statements
  `Theorems/Thm_YangMills_KerrOrbits_{photonOrbit_of_angle, orbit_param, extremal_meet, extremal_retrograde, schwarzschild_orbit}.lean`.

Read, not imported: `YMGap/LadderGap.lean` (its geodesics are distance-minimising lines of the half-plane, another definition);
`intake/raw/thesis_lean_framework/Framework/Substrate/KerrOrbitStructure.lean` (the radii 1, 2, 4, 9 and the period `x^(3/2) + 1`, as
natural-number identities); `intake/raw/thesis_other/04_substrate/OB03_TIMELIKE_ISCO_AUDIT_2026-09-09.md` (Myers–Perry, D = 8).

No Christoffel symbol is computed: `isGeodesicAt_iff_momentum` turns the equation of `IsGeodesic` into `ṗ_l = ½ ∂_l g_ij γ̇^i γ̇^j`
for any symmetric, differentiable, nondegenerate metric field.

## Targets

| Target | Lean | Result |
|---|---|---|
| 1a principal directions null | `kerr_principal_null`, `kerr_principal_null'` | proved, `Σ ≠ 0`, `Δ ≠ 0` |
| 1b their curves are geodesics | `principalRay_isGeodesicOn`, `principal_isGeodesicAt`; `ingoingRay_isGeodesic`, `principal_complete` | corrected, see below; proved |
| 1c tortoise is their time | `principalRay` (`t = t₀ ± r*(r)`), `tortoise_is_time` (`t ∓ r*(r)` constant along any curve in the principal direction, exterior), `toIngoing_principalRay` | proved, `0 ≤ a < M` |
| 2 circular photon orbits | `photonOrbit_iff_BL` (`r₀ ≠ 0`, `Δ(r₀) ≠ 0`), `photonOrbit_iff_In` (`r₀ ≠ 0`, horizons included) | corrected, see below; proved |
| 2 the tree's statements | `geodesic_of_angle`, `angle_of_geodesic` (converse, `a² ≤ M²`), `geodesic_of_param`, `geodesic_extremal_meet`, `geodesic_extremal_retrograde`, `schwarzschild_photon_iff` | proved |
| 3 Killing charges | `charge_const` (any metric, any Killing field), `energy_const`, `angMomZ_const`, `speed_const`, `massSq_const` | proved |
| 3 Carter's constant | `carter_const`, `conserved`, `carter_eq_quadratic`, `radial_equation`, `polar_equation`, `carter_principal` | proved |
| 4 photon sphere `3M` | `photonSphere_of_geodesic` (any latitude off the axis, any direction), `photonSphere_force_iff`, `schwarzschild_photon_iff_BL` | proved |
| 4 ISCO `6M` | `circular_iff`, `stable_iff`, `stable_radii`, `isco` | proved |

### Corrections

- **1b.** `IsGeodesic` asks for the equation at every real parameter. For `0 ≤ a < M` the ray `r = ± s` crosses `r = r±`, where `kerrBL` is
  singular and `t` is infinite, so the statement is `IsGeodesicOn` on every `s` whose point is in `kerrDomain`; that set contains all
  `s` with `± s > r₊` (`principalRay_mem_domain`). On all of `ℝ`: the ingoing ray in ingoing coordinates, through both horizons
  (`ingoingRay_isGeodesic`, `a ≠ 0`, off the axis and the equator), and both rays in `kerrBL` when `a² > M²` (`principal_complete`).
- **2.** The equivalence as written is false for `kerrBL` at a horizon: there the matrix is singular, Lean's inverse is `0`, every circle
  satisfies the equation (`orbit_BL_horizon`), and `a = 0`, `r₀ = 2M` is a counterexample (`photonOrbit_iff_BL_false_at_horizon`). So
  `kerrBL` has `Δ(r₀) ≠ 0`. In `kerrIn` no condition at the horizon is needed. `r₀ ≠ 0` excludes the ring. The mass is not restricted.

### Choices

- `carter` is defined as `p_θ² + (aE sin θ − L/sin θ)² + μ² a² cos²θ` with `E`, `L`, `μ²` the charges of the two Killing fields and
  `−g(γ̇, γ̇)`; that it is constant along every geodesic is the theorem.
- `StableOrbit` is stability of the motion, not a sign of a potential: equatorial unit-mass geodesics that start near the circle in `r`,
  `ṙ` and `L` stay near it in `r`. Perturbations out of the plane are not in the definition. Instability for `3M < r₀ ≤ 6M` is shown by
  constructed geodesics (`exists_plunge`), at `6M` too.
- The curves in the conservation theorems are asked to be twice differentiable (`TwiceDiffAt`), because Lean's `deriv` is `0` where a
  function is not differentiable.

## A contradiction with the record

At `a = M` the circle at `r = 4M` is a null geodesic for exactly one angular velocity, `Ω = −1/(7M)` (`geodesic_extremal_retrograde`), so its
coordinate period over `2π` is `7M`. `KerrOrbitStructure.lean` assigns the retrograde photon sphere the period `4^(3/2) + 1 = 9`. In
these units `x^(3/2) + 1` is the prograde formula; the retrograde one is `x^(3/2) − 1`, which is `7` at `x = 4`. The Lean proves the
`7M`; the sentence on the two general formulas is the standard one and is not a theorem here. The file was not edited.

## Next step

- The same `StableOrbit` for `a ≠ 0` from `radial_equation`: the retrograde extremal radius `9M` of the record.
- `conserved` for `kerrIn`, which would carry the constants through the horizon.
- The Hamilton–Jacobi separation: `carter` as the separation constant of the wave equation of `kerrBL`.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.KerrGeodesic`:

```
Build completed successfully (9936 jobs).
```

`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/KerrGeodesic.lean`:

```
'RH.GravityLaw.KerrGeodesic.isGeodesic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.isGeodesicAt_iff_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.charge_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.speed_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.kerr_principal_null' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.kerr_principal_null'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.principal_isGeodesicAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.principalRay_isGeodesicOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.principalRay_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.tortoise_is_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.ingoingRay_isGeodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.toIngoing_principalRay' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.principal_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.photon_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.photonOrbit_iff_BL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.photonOrbit_iff_In' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.photonOrbit_iff_BL_false_at_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.KerrGeodesic.orbit_BL_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.geodesic_of_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.angle_of_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.geodesic_of_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.geodesic_extremal_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.geodesic_extremal_retrograde' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.schwarzschild_photon_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.schwarzschild_photon_iff_BL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.energy_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.angMomZ_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.massSq_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.carter_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.carter_eq_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.radial_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.polar_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.carter_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.photonSphere_of_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.photonSphere_force_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.circular_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.EqMotion.energy_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.Veff_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.exists_infall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.exists_plunge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.stable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.stable_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrGeodesic.isco' depends on axioms: [propext, Classical.choice, Quot.sound]
```
