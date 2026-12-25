# Bogoliubov: Hawking's radiation derived

Lean: `Bogoliubov.lean` (the joins) and `Bogoliubov/`: `Gamma`, `Packets`, `Spectral`, `Planck`, `Fock`, `Block`, `KerrWave`, `Modes`,
`Kruskal`, `Rindler`. Namespace `RH.GravityLaw.Bogoliubov`. No named Prop is left as a hypothesis.

## Search

`rg --no-ignore --hidden -i`, over `*.lean` and then `*.md *.sage *.py *.tex`: bogoliubov, bogolyubov, hawking rad, unruh, rindler, tortoise,
klein gordon, kruskal, waveOp, d'alembert, regge wheeler, teukolsky, fock, annihilation, creation operator, canonical commutation, CCR,
plancherel, Gamma/Laplace integrals. The Lean lists were cut at 40 to 80 names. Matching lines were read; the files opened are the ones
below. Not opened: Sierra's Rindler paper, the Turok readings, the OpenAI Bose-gas summaries (other uses of the words).

Reused by import:
- `Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean`: `hawking_continuation`, `planck_of_bogoliubov`, `gamma_planck`, `kap`, `omg`, `kap_eq_kp`, `omg_eq_kerr`.
- `Vendor/Whole/Nov07/KerrComplexTime.lean`: `rp rm kp km omp`, `tortoise_hasDerivAt`, `delta_eq`.
- `Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean`: `hawkT`, `kap_pos`, `div_hawkT`.
- This folder: `Defs`, `Calculus/Partial` (partials), `Calculus/Curvature` (`minkowski`), `Horizon/Basic` (`kerrBL`), `Horizon` (`IsHorizonData`).

Seen, not used: `Vendor/Nov02/BKPlancherel.lean` (Parseval for the one function `psi`; the general form is proved here as
`plancherel_of_integrable`); `.lake/ym_gap/YM/TraceExtension/Fock/` (photon Fock space of the Yang-Mills submission: heads of four
files read; tied to its trace data); `Vendor/Nov01/Counting.lean:68` (Rindler/Unruh as an interpretation, no statement).

## Targets

| Target | Lean | Status |
|---|---|---|
| 1 wave equation | `kerr_wave` (every C² `ψ(t,r) Y(θ,φ)`, on the whole Boyer-Lindquist domain), `schwarzschild_mode` (every `χ(t,r*)`, any spherical eigenvalue), `kerr_mode` (every `m`, not only `m = 0`) | proved |
| 1 potential, modes at the horizon | `pot_horizon`, `horizon_outgoing`, `outgoing_corotating`, `outgoing_unique` | proved |
| 2 the mode in `U` | `outMode_kruskal` | proved |
| 2 why `U`, why `κ` | `lapse_kruskal`, `kruskal_rate` (the rate is `kp M a` and no other), `kruskal_pullback`, `kruskalR_smooth`, `kruskalMetric_horizon` | proved, beyond the target |
| 2 Fourier transform | `gammaLaplace`, `modeFT_eq`, `modeFT_ratio` (`-e^{-πω/κ}`), `modeFT_ratio_norm` (through `hawking_continuation`; `e^{-2πω/κ}`) | corrected and proved, see below |
| 3 normalisation | `kg_slice`, `kg_split`, `kg_conserved`, `bogoliubov_normalisation` | proved for wave packets |
| 3 the transformation | `posPart_toU`, `negPart_toU`, `density_ratio`; as operators `b`, `ccr`, `b_ccr` | proved |
| 4 Planck | `hawking_limit` (applies `planck_of_bogoliubov`), `meanNumber_tendsto`, `planck_average` (every packet, no limit), `mean_number`, `hawking_number` | proved |
| 4 temperatures | `hawking_kerr`, `hawking_metric`, `hawking_schwarzschild` (`1/8πM`), `hawking_rung` (`hawkT D`), all together `hawking_radiation` | proved |
| 5 Rindler | `rindler_pullback`, `rindler_observer`, `rindler_wave`, `rindler_mode`, `rindler_null`, `unruh` | proved |

**Correction to 2.** At a fixed convergence factor `ε > 0` the ratio is `((ε − ik)/(ε + ik))^{−(1+iν)}`, not `−e^{−πν}`. The ratio
`−e^{−πν}` is the limit `ε → 0⁺`, and that is what `modeFT_ratio` states.

**How 3 is made exact.** A mode of sharp frequency has infinite norm, so `|α|² − |β|² = 1` is stated for wave packets, smooth with compact
support in `u`. `posPart`, `negPart` are `(1/π)∫₀^∞ k |ĝ(±k)|² dk`; their difference is the Klein-Gordon form (Plancherel), and the form is
the same in `u` and in `U`. For the packets `φ(δu) e^{−iωu}` the normalised weights have limits `A`, `B` as `δ → 0`; `A − B = 1` comes from
the conserved form at every `δ`, `A = e^{2πω/κ} B` from the Gamma integral. The size of `|Γ(1+iν)|²` (`gamma_planck`) is used only as a
bound for the limits there; `planck_average` uses its value.

**Normalisation between `D` and `(M, a)`**: `M = D/4`, `a = √(D−1)/2`, `kp M a = kap D`, `kp M a/2π = hawkT D`, `omp M a = omg D`.

**The state.** `Fock` builds the commutation relations over the Kruskal frequencies: polynomials in the amplitudes, `cr` multiplication,
`an` a derivation, vacuum `1`, expectation the constant term. `mean_number`: `⟨b†b⟩ = negPart g`.

## What the theorems do not say

- The number is that of the outgoing mode at the horizon. Its passage through the potential to infinity (the greybody factor) is not here:
  the exact solution of the radial equation with the horizon behaviour `e^{iqr*}`, and its transmission coefficient, are not constructed.
- The field quantised in `Fock` is the outgoing one of a single null coordinate. That the Klein-Gordon form of the 4-dimensional
  field on the horizon reduces to `kgForm` times the angular integral is not proved.
- The state is the vacuum of the Kruskal frequencies on the eternal hole. That a collapse produces it is not proved.
- `cr` is not shown to be the adjoint of `an` for an inner product on the polynomials, and positivity of the expectation is not proved;
  the relations and the vacuum conditions are.
- `kruskal_pullback` is for the `(t, r)` part of Schwarzschild; for Kerr the regularity statement is `lapse_kruskal`/`kruskal_rate`.
- `ω − mΩ₊ > 0` throughout: superradiant modes, whose form is negative, are not treated.

## Next step

- The radial solution with `u ~ e^{iqr*}` at the horizon (a Volterra equation: `V` decays like `e^{2κ₊r*}` as `r* → −∞`), its flux, and
  so Hawking's `Γ/(e^{q/T} − 1)` at infinity.
  Done on 2026-12-24 in `Greybody` (`notes/Greybody.md`): the solutions with prescribed behaviour at the horizon and at infinity, the
  reflection and transmission coefficients, the flux identity `ω(1 − |R|²) = (ω − mΩ₊)|T|²`, and the modes with `ω − mΩ₊ < 0`.
- The form on the polynomials that makes `cr` and `an` adjoint.

## Sage

`compute/sage/gravity_law/Bogoliubov/kerr_modes.py`, output `kerr_modes.out`: exact, all three differences `0` (block determinant, the wave operator of Kerr
on `e^{−iωt}R(r)S(θ)`, the radial operator with the potential `pot`).

## Build

`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Bogoliubov`, last lines as printed:

```
✔ [10919/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Planck (35s)
✔ [10920/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov.KerrWave (48s)
✔ [10921/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Fock (35s)
✔ [10922/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Modes (24s)
✔ [10923/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Rindler (33s)
✔ [10924/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Kruskal (37s)
✔ [10925/10925] Built Vendor.Whole.Dec24.GravityLaw.Bogoliubov (13s)
Build completed successfully (10925 jobs).
```

`Axioms/Bogoliubov.lean`:

```
'RH.GravityLaw.Bogoliubov.kerr_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kerr_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.schwarzschild_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.pot_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.horizon_outgoing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.outgoing_corotating' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.outgoing_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.lapse_kruskal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kruskal_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kruskal_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kruskalR_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kruskalMetric_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.gammaLaplace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.outMode_kruskal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.modeFT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.modeFT_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.modeFT_ratio_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kg_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kg_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.kg_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.bogoliubov_normalisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.posPart_toU' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.negPart_toU' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.density_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.meanNumber_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.planck_average' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.ccr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.b_ccr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.mean_number' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_number' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.rindler_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.rindler_observer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.rindler_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.rindler_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.rindler_null' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.unruh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_kerr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_schwarzschild' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_rung' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.occupation_late' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hawking_radiation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Bogoliubov.hypotheses_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
```
