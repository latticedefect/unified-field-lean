# The Queen's Kerr papers against the black holes in the Lean (2026-12-23)

Tom: "compare agains the rh-lean blackhole". Papers: `literature/papers/pelavasnearylake2001` (the ergosurface, "PNL") and
`abdelqaderlake2015` (curvature invariants, "AL"), both read in full. Lean read by its statements: `KerrComplexTime`, `KerrCFT`,
`FabricEntropy`, `HorizonHecke`, `ThermoHalf`, `ErgoTemp`, `ErgoBand`, `HeckeTouch`, `KerrOrbits`, `RungHoles` (the 8D cell only);
of `HawkingRungs` and `LatticeStates` only the area lines.

The hole of a Hecke eigenvalue `λ` at `q`: `M = λ/4`, `a = √q/2`. The rung `D = q + 1` is the photon's hole.

**Lean:** `Vendor/Whole/Dec23/QueensKerr/` (`RH.QueensKerr`, 47 theorems and 19 definitions, standard axioms: `Axioms.lean`,
`axioms.out`). No route of its own.
- `QueensKerr.lean` (Tom: "Move it in"): the matches below. The papers' formulas are entered as closed forms and checked against
  their metrics by `scratch/compare.py` and `scratch/prime_holes.py`.
- `SurfaceCurvature.lean`, `ErgoMetric.lean` (Tom: "Prove it"): PNL (19) from the Kerr metric.

## The total curvature, proved

`ergo_totalCurvature`: for every `0 ≤ a ≤ M`, the Gauss curvature of the metric that Kerr induces on the outer ergosurface at a
constant time integrates to `4π√(1 − (a/M)²)`. PNL's footnote 2 has only a numerical demonstration. The way is the thesis's (receipt
208, `QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` §4):
1. `kerr` is the metric (AL (A.1)). On `r = M + √(M² − a² cos²θ)` it induces `ergoE dθ² + ergoG dφ²`, in closed form PNL (9)
   (`ergoE_eq`, `ergoG_eq`).
2. The curvature is taken from the Christoffel symbols (`gaussK`), and `K√(EG) = −(F′P)′` with `G = F²`, `E = P⁻²`
   (`gaussK_mul_area`), so the integral is `2π(F′P(0) − F′P(π))` (`Profile.totalCurvature_eq`).
3. `F` and `P` extend smoothly past the poles through a root `w` of `M² − a² cos²θ`: the square root itself for `a < M`, and
   `M sin θ` at `a = M` (`exists_root`). So the extremal case is covered, with a convergent integral (`ergo_intervalIntegrable`).

With it: the cone at the north pole (`ergo_cone`), the horizon's `4π` (`horizon_totalCurvature`), and `4π√(λ² − 4q)/λ` on the hole
of `λ ≥ 2√q` (`ergo_totalCurvature_hole`). `scratch/kerr_check.py` evaluates the Lean definitions as written: the integral agrees
to 12 digits at `a/M = 0.3, 0.8` and to 6 at `0.99`, and `K` agrees with the classical `−f″/f`.
Whether a proof of (19) has been published since 2001 was not searched.

## Matches

| Paper | In the Lean | Theorem |
|---|---|---|
| Total curvature of the ergosurface `T_S = 4π√(1 − (a/M)²)` (PNL 19) | `8π r₊κ₊`; on a rung `4πκ₋ = 4π(D − 2)/D` (`foldKerr_kappa`); `4π T_R/T_L` (`KerrCFT`), so `4π S_R/S_L` (`photon_right_left`) | `ergo_totalCurvature`; `ergoCurvature_kappa`, `ergoCurvature_rung`, `ergoCurvature_temps`, `ergoCurvature_photon` |
| Cone deficit at each pole (PNL 22) | over `4π`: `1/(q + 1)`, the photon's cost (`photon_cost`, `average_entropyL_ratio`) | `ergo_cone`; `poleDeficit_photon`, `curvature_add_deficits` |
| The horizon embeds in 3-space for `a/M ≤ √3/2` (PNL p. 7) | the photon rung `D = 4`, `q = 3`; `√3/2` is `temp_ratio_ads4` | `embeds_rung_iff`, `embeds_prime_iff` |
| Horizon curvature (PNL 16), at the pole | `4(D − 4)/((D − 1)D²)`, so it is `≤ 0` exactly for `D ≤ 4`, the bound in `rh_iff_corner` | `horizonPoleCurvature_rung`, `horizonPoleCurvature_nonneg_iff`, `rh_iff_horizonPoleCurvature` |
| Horizon area `8πm²(1 + √(1 − A²))` (PNL 8, AL 13) | `RH.FabricEntropy.area` | `horizonArea_eq` |
| Horizon detector `Q₂` (AL 12) | at `r = μ/2` its numerator is Hecke's `μ² − λμ + q` | `detectH_hole`, `detectH_hole_eq_zero_iff` |
| Ergosurface detector `Q₁` (AL 11) | the same polynomial with `q cos²θ` for `q` | `detectE_hole_eq_zero_iff` |
| Weyl invariant `W₁ = 48m²/(r + ia cos θ)⁶` (AL A.2) | at the horizon's pole, `W₁(κ₊ + iΩ₊)³ = 3/(4M r₊⁶)`, with `complex_surface_gravity` | `weyl_pole` |
| Ergosurface `r = M + √(M² − a² cos²θ)` (PNL 10) | matter's own hole: the two ergosurfaces meet exactly at the Satake angle; the real-angle side of `ergo_touch` | `matter_ergosurfaces_meet_iff` |

`rh_iff_horizonPoleCurvature` is `rh_iff_corner` with `D ≤ 4` rewritten as a sign of curvature. It restates that theorem and proves nothing new
about zeros. What is new is that the boundary `D = 4` is also the Queen's threshold.

Measured in passing: the ergosurface's polar curvature changes sign at `a/M = 0.524544` (PNL: about 0.525), `q ≈ 12.457`, so it
is negative on the photon's hole for the primes up to 11 and positive from 13.

## In the papers, not in the Lean before this folder

Searched `*.lean` outside `.lake` for Kretschmann, Weyl invariant / scalar / tensor, Gauss–Bonnet, conical, deficit, Ricci-flat,
total curvature, ergosurface. Not found for these holes: a metric or any curvature; the Weyl invariants and `Q₁, Q₂, Q₃`; the
cone points and their Gauss–Bonnet theorem; the ergosurface's area (PNL 11); mass and spin from one point (AL 15–18); "Kerrness".
`RH.QueensKerr` now has the metric, the total curvatures and the cone from it, and the closed forms of the horizon's curvature at
its pole, `W₁`, `Q₁` and `Q₂`. Still open: those last four from the metric, the Gauss–Bonnet theorem itself, the ergosurface's area, `Q₃`, mass and spin from one point, "Kerrness".

## In the Lean, not in the papers

The two sheets and the exchange of the horizons, the temperatures, `S₊S₋ = (2πJ)²`, the over-extremal (matter) holes, and the
8D cell. The polynomial `cellQuartic` of `RungHoles.mp8_extremal` is the one in the thesis's 8D ergosurface equation
(`QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` §5).
