# Reading: De Luca, Silverstein, Torroba, *A Frontier de Sitter model in M theory* (arXiv:2612.30255v1)

121 pp., 18 December 2026, hep-th. Read 2026-12-21 from `https://arxiv.org/html/2612.30255` (LaTeX of every formula) and
the PDF. Read: §§1–6 and Appendices A–F in full. Not read: the references, and the authors' supplement
(`github.com/gbdl/ds-frontier`: Python packages and their Lean 4.35.0 files), which was not fetched.

Status words. **Lean**: proved in `Vendor/Whole/Dec21/FrontierDeSitter/`. **Tested**: recomputed in
`scratch/check_wells.py` (quick test, output `check_wells.out`, not a receipt). **Input**: a physical or cited statement
the Lean takes from the paper. **Read**: read, not used and not checked.

## What the paper claims

A positive local minimum of the four-dimensional potential of M-theory on a seven-dimensional twisted torus with one `E8`
wall and four negative-tension five-planes, `Λ/M₄² ≈ 7·10⁻³⁵`. The authors state it "under the stated assumptions on local
source matching and M-theory EFT power counting" (abstract). It is not a theorem, and its corrections are estimates.

## Numbered equations (289)

| eqs. | content | status |
|---|---|---|
| 1.1 | first balance: curvature, plane tension and flux form a square in `L` | Lean: `first_balance`, `first_balance_extremal` |
| 1.2 | the curvature scale `a` and flux density `ℓ_B` | Lean: the two terms of `tension_completes_square` |
| 1.3–1.4 | scaling of the seven lengths; the second three-term balance | Lean through 4.19; Tested through 4.20 |
| 1.5–1.6 | stretching `X` against `Y` at fixed volume | Read |
| 1.7 | `X²/Y² = 6W²Z/q + U²/V²` | Lean: `shape_ratio`; Tested: 203.272 against 203.273 from the radii |
| 1.8 | the energy after the profiles relax (notation) | Read |
| 2.1–2.10 | action, stress tensor, tension and charge of the planes, wall action, field equations, Bianchi identity | Read; the units of 2.5 are used in the test |
| 2.11–2.15 | warped metric, Planck mass, the nilmanifold and its metric | Read |
| 2.16 | scalar curvature `−½(NF/XY)²` | Input to `tension_completes_square`; not proved |
| 2.17–2.20 | the quotient, its fixed planes, the plane metric | Its reflections in Lean: `RH.FluxQuaternion.kept_fluxes`, `glides_hurwitz`, `inversion_null_root`; the rest Read |
| 2.21–2.22 | the invariant metric and volume | Read; volume used in the test |
| 2.23–2.25 | flux ansatz and the Bianchi source | The legs of the eight fluxes in Lean: `RH.FluxQuaternion.kept_fluxes`, `flux_units`; the rest Read |
| 2.26 | `N c₀ = −32` | Input; `tension_completes_square` holds for every `N` and `c₀` |
| 2.27–2.29 | total flux; the four-chain and the flux through it, `(−8 + p₃′)/4` | Input to `flux_iff` |
| 2.30 | the Hořava–Witten condition: flux period = Chern–Simons period modulo 1 | Input |
| 2.31 | the magnetic matrix `V_m = ⅓ diag(1, 1, −2)` | Lean: `a2Part_glueRoot`, the `A2` part of an `E8` root |
| 2.32 | the Wilson line and its three allowed values | Lean: `wilson`, `wilson_commute_iff` |
| 2.33 | the turning line and its projector | Lean: `proj`, `proj_glue_u`, `proj_glue_v` |
| 2.34 | the transport matrix | Lean: `transport`, `transport_inv`, `transport_turn` |
| 2.35 | the Chern–Simons form and its trace | Input |
| 2.36–2.38 | the period as an integral, the density, the value `−1/3` | Lean: `trace_density`, `wall_period` |
| 2.39–2.40 | the two cycles; `p₃′ = 20/3 + 8m₃` | Lean: `flux_iff`; Tested |
| 2.41 | the two flux terms at `m₃ = 0` | Read |
| 2.42–2.43 | the Casimir sum over half-integral windings | Lean: `windSum`, the full sum, with `winding_tail` and `casimir_const`; Tested |
| 3.1–3.8 | the plane's exterior field; localising the tension costs nothing on the matched profile | Read |
| 3.9–3.10 | the remaining tension is the cross term `−aℓ_B/2` | Lean: `tension_completes_square` |
| 3.11–3.36 | fields that follow the warp factor; the trial configuration | Read |
| 4.1–4.7 | the constrained functional and the Einstein-frame potential | Read; 4.6–4.7 are the normalisation of `potential` |
| 4.8 | `a` and `ℓ_B` | as 1.2 |
| 4.9–4.10 | the flux combinations `n_i = 2/3`, `g_eff = 79966` | Lean: `residual`, `residual_flux`, `residual_flux_min` for `n_i`; `g_eff` Tested by use |
| 4.11–4.14 | shears and the exact flux mode | the shears are variables of `potential`; the flux mode is at its minimum, as in 4.15 |
| 4.15–4.16 | the reference potential and the Casimir density | Lean: `refEnergy`, `casimirD`, `potential`, `potential_eq`; its terms as walls: `RH.WallLattice.energies_are_walls` |
| 4.17 | positive mass of the wall amplitude `b` | Lean: `height_amplitude`, `b = 0` at the minimum |
| 4.18 | the radial coordinate `ρ` | as 1.3 |
| 4.19 | `𝒜/ρ¹⁸ − ℬ/ρ²¹ + 𝒞/ρ²⁴` | Lean: `radial_eq_pot`, `pot_hecke`; it is Boyle–Turok's Friedmann polynomial, `RH.HartnollTurokVacuum.pot_turning` |
| 4.20–4.21 | the coefficients | Tested: `𝒜𝒞/ℬ² = 0.25108` with the shears at zero |
| 4.22 | the larger stationary point | Lean: `isLocalMin_iff`, `isLocalMin_eq` |
| 4.23 | the window `1/4 < 𝒜𝒞/ℬ² < 49/192` | Lean: `paper_window`, and as an angle `deSitter_angle`, `paper_angle`; as `¼ < s(1 − s) < ¼ + 1/192`, `RH.HartnollTurokVacuum.window_selberg` |
| 4.24–4.26 | fluxes, radii, vacuum energy | Lean: `exists_deSitter_minimum`, `RH.VacuumUniverse.hubble`; Tested |
| 4.27–4.29 | the Hessian in the eleven mean fields | Lean: positivity only (`form_ge`, `shear`, `height_amplitude`); the printed eigenvalues were not checked |
| 4.30–4.34 | the physical scales | Read; `H₄` Tested |
| 5.1–5.18 | hand estimates of forces on the inhomogeneous modes | Read |
| 5.19–5.29 | bounds on forces and Hessian up to momentum `0.12/ℓ₁₁` | Read |
| 5.30–5.45 | the two-step minimisation, the 279 ppm estimate against the 405 ppm allowance | Read |
| 5.46–5.63 | the volume barrier and its insensitivity to higher-dimension operators | Read |
| A.1–A.3 | the wall condition; the gravitational period vanishes | Input |
| A.4–A.22 | the `E8` bundle on the whole wall; its integral class vanishes | Read |
| A.23–A.24 | the trace of the projector's derivatives | Lean: `trace_proj`, and in `trace_density` |
| A.25–A.28 | a second derivation by a curved auxiliary connection | Read |
| A.29 | the period is `a · Tr Q² = 2a/3` | Lean: `wall_period_eq_glue` at `a = 1`, `Q` the `A2` part of an `E8` root |
| A.30–A.44 | one quantised field with all six fluxes | Read |
| B.1–B.4 | eliminating the external warp factor | Read |
| C.1a–C.32 | force and stiffness estimates | Read |
| D.1–D.9 | the gravitational boundary term at the wall | Read |
| F.1–F.2 | the membrane phase and the wall condition | Input |
| F.3 | clock, shift and the central Wilson line | Lean: `clock_shift`, `wilson_commute_iff` |
| F.4 | the transport matches the face identifications | Lean in the `3 × 3` factor: `proj_glue_u`, `proj_glue_v`, `transport_turn`; their statement is in the 27 |
| F.5–F.6 | the Chern–Simons integral `−1/3` | Lean: `wall_period`, for the `3 × 3` integral of 2.36 |
| F.7 | `Tr₂₄₈/30 = Tr₂₇/3` on `E6` | Input |
| F.8 | the periods `−1/3` and `−1/6` | Lean: `small_cycle` gives the second from `2h` and `3h`, which are Input |
| F.9 | `p₃′ = 20/3 + 8m₃` | Lean: `flux_iff` |

Unnumbered displays: the tables of scales, Hessian eigenvectors, estimates and barrier sensitivities, and the powers of
the localised sources in §5.6. All read, none used.
