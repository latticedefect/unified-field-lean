# The Queen's Kerr papers against the black holes in the Lean (2026-12-23)

Tom: "compare agains the rh-lean blackhole". Papers: `literature/papers/pelavasnearylake2001` (the ergosurface, "PNL") and
`abdelqaderlake2015` (curvature invariants, "AL"), both read in full. Lean read by its statements: `KerrComplexTime`, `KerrCFT`,
`FabricEntropy`, `HorizonHecke`, `ThermoHalf`, `ErgoTemp`, `ErgoBand`, `HeckeTouch`, `KerrOrbits`, `RungHoles` (the 8D cell only);
of `HawkingRungs` and `LatticeStates` only the area lines.

The hole of a Hecke eigenvalue `λ` at `q`: `M = λ/4`, `a = √q/2`. The rung `D = q + 1` is the photon's hole.

**Lean:** `Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean` (`RH.QueensKerr`, 22 theorems and 7 definitions, standard axioms:
`Axioms.lean`, `axioms.out`; Tom: "Move it in"). No metric is defined in Lean: the curvature formulas are the papers', entered as
closed forms and checked against their metrics by `scratch/compare.py` and `scratch/prime_holes.py`. No route of its own.

## Matches

| Paper | In the Lean | Theorem |
|---|---|---|
| Total curvature of the ergosurface `T_S = 4π√(1 − (a/M)²)` (PNL 19) | `8π r₊κ₊`; on a rung `4πκ₋ = 4π(D − 2)/D` (`foldKerr_kappa`); `4π T_R/T_L` (`KerrCFT`), so `4π S_R/S_L` (`photon_right_left`) | `ergoCurvature_kappa`, `ergoCurvature_rung`, `ergoCurvature_temps`, `ergoCurvature_photon` |
| Cone deficit at each pole (PNL 22) | over `4π`: `1/(q + 1)`, the photon's cost (`photon_cost`, `average_entropyL_ratio`) | `poleDeficit_photon`, `curvature_add_deficits` |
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
`RH.QueensKerr` now has the closed forms of the curvatures, the cones, `W₁`, `Q₁` and `Q₂`. Still open: a metric and the closed
forms derived from it, the Gauss–Bonnet theorem itself, the ergosurface's area, `Q₃`, mass and spin from one point, "Kerrness".

## In the Lean, not in the papers

The two sheets and the exchange of the horizons, the temperatures, `S₊S₋ = (2πJ)²`, the over-extremal (matter) holes, and the
8D cell. The polynomial `cellQuartic` of `RungHoles.mp8_extremal` is the one in the thesis's 8D ergosurface equation
(`QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` §5).
