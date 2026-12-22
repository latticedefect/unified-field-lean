# frontier_de_sitter: the volume potential of an M-theory vacuum on the record's Hecke quadratic

Tom, 2026-12-21: pasted arXiv:2612.30255 (De Luca, Silverstein, Torroba, *A Frontier de Sitter model in M theory*), then
"read then apply to lean here". Every numbered equation is accounted for in `READING.md`.

## Where the Lean went

`Vendor/Whole/Dec21/FrontierDeSitter/`, 65 theorems and 21 definitions, standard axioms (`Axioms.lean`, `axioms.out`).

| Module | Namespace | Theorems | On |
|---|---|---|---|
| `HeckeWell` | `RH.DeSitterWell` | 26 | `RH.HeckeHoles`, `RH.FreyStitch.hasse_bound` |
| `WallFlux` | `RH.WallFlux` | 39 | `RH.HeckeGauge.centreSU3`, the record's `E8` (`RH.GluedGenus.InE8Dbl`, `e8RootsDbl`) |

## 1. The potential is a Hecke factor (`HeckeWell`)

The paper's radial potential is `x⁶(A − Bx + Cx²)` at `x = ρ⁻³`. For any `n ≥ 1`, `xⁿ(A − Bx + Cx²)` is the record's Hecke
quadratic at `λ = B`, `q = AC`.

- **The sign of the vacuum energy is the regime of the hole** (`vacuum_regime`). At a well the energy is positive exactly
  when the hole of `RH.HeckeHoles` has no real horizon, zero exactly when it is extremal, negative exactly when it has two.
- **The window is an angle** (`deSitter_angle`). With `B = 2√(AC) cos θ`, a well of positive energy exists exactly when
  `sin θ < 1/(n + 1)`. The paper's `1/4 < AC/B² < 49/192` (`paper_window`) is `sin θ < 1/7` (`paper_angle`).
- **The first balance is at the edge** (`first_balance_extremal`): `λ = 2√q` for every `A, B > 0`, so its hole is extremal
  and its energy is zero. The product of twist and flux is the plane charge, which makes the tension the cross term
  (`tension_completes_square`).
- **At a finite field.** `xⁿ(1 − ax + qx²)` is `xⁿ` times a local factor. For every elliptic curve over a finite field the
  energy is nowhere negative, by Hasse's bound (`curve_energy_nonneg`), and the curves with a well of positive energy are
  those with `a > 0`, `a² < 4q`, `n(n + 2)(4q − a²) < a²` (`curve_deSitter_iff`). The photon eigenvalue `q + 1` has a well
  of negative energy at every `q > 1` (`photon_antiDeSitter`).

## 2. The fractional flux is the glue of E8 (`WallFlux`)

- The paper's flat connection has the clock and shift matrices as face identifications (`clock_shift`), and its
  Chern–Simons integral is `−1/3` for every `C¹` profile (`wall_period`), computed from the transport matrix and its
  derivatives (`hasDerivAt_transport_sigma`, `_u`, `_v`, `trace_density`).
- On the record's `E8`, the `A2` parts of two vectors pair to `−t t′/3` modulo 1 and the complementary parts to `+t t′/3`
  (`a2_pairing`, `complement_pairing`). The half-integral root `½(1,1,−1,1,1,1,1,−1)` has `A2` part `⅓(1,1,−2)`, which is
  the paper's `Q` and `V_m`, of norm `2/3`; the period is that norm modulo 1 (`wall_period_eq_glue`).
- The two cycles allow exactly `p₃′ = 20/3 + 8m` (`flux_iff`). The flux left in the potential is `2/3 − 4m`, smallest at
  `m = 0`, where it is the norm of the same root (`residual_flux_min`).

## Quick test (`scratch/check_wells.py`, output `check_wells.out`; not a receipt)

- The angle window against direct minimisation: 200,000 random wells, `n = 1..9`, no mismatch.
- The paper's minimum recomputed from its fluxes, radii and shears: `V/M₄⁴ = 7.03·10⁻³⁵`, `H₄/M₄ = 4.84·10⁻¹⁸`, as printed.
  With the shears at zero it is `1.02·10⁻³⁴`; the shears lower it by about a third.
- At that point, shears at zero: `AC/B² = 0.25108`, `sin θ = 0.0655`, inside `sin θ < 1/7`.
- First primes with a trace in the window at `n = 6`: `(43, 13)`, `(73, 17)`, `(101, 20)`. `(43, 13)` and the miss
  `(31, 11)` are `window_at_43`.

## What is not proved

- Nothing here proves that the M-theory vacuum exists. The paper's own claim is conditional on source matching and power
  counting, and those estimates (its §5 and Appendix C) were read, not checked.
- The window is for the radial ray of the reference potential at fixed shape with the shears at zero (eq. 4.19). The full
  minimum has eleven directions; its Hessian was not recomputed.
- The join of §1 is an identity of quadratics. The paper says nothing about primes, and no map from the compactification
  to a curve is claimed.
- Taken from the paper as inputs: the curvature `−½(NF/XY)²`, the charge `N c₀ = −32`, the wall condition (flux period =
  Chern–Simons period), the trace conversion in `E6 ⊂ E8`, the equality of the `3 × 3` integral with the period in a
  periodic frame (its Appendix A.2), and `2h ≡ −1/3`, `3h ≡ 1/2` on the smaller cycle.
- The authors' own Lean and Python were not fetched. `wall_period` was proved here from their eqs. 2.33–2.38.

## Attack points

- The reference minimum as a certificate: `V_ref > 0` with positive Hessian at the printed radii, by interval bounds on the
  winding sum. Finite, and it would replace the quick test.
- The curvature input from the metric (2.15), so that `A` in the potential has no input left.
