# Bogoliubov: check of the statements

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`.

- Build: `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Bogoliubov`: `Build completed successfully (10925 jobs).` `scripts/lean_queue.sh .../Axioms/Bogoliubov.lean`: exit 0,
  44 theorems, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`: no hit in the module's files.
- No theorem takes a named open Prop. Hypotheses are ranges (`0 ≤ a < M`, `κ > 0`, `ω − mΩ₊ > 0`, `D > 2`), regularity, and the angular
  equation at the point. `Bogoliubov.lean:139` shows a profile `φ` and two angular functions (at `a = 0`) that satisfy them.

| Target | Lean | Verdict |
|---|---|---|
| 1 | `Bogoliubov/KerrWave.lean:62`, `Bogoliubov/Modes.lean:178, 268, 332, 368` | ok |
| 2 | `Bogoliubov/Gamma.lean:73, 113, 127, 160, 183` | ok; the ratio is the limit `ε → 0⁺` |
| 3 | `Bogoliubov/Packets.lean:144, 161, 236, 261`, `Bogoliubov/Spectral.lean:462, 471, 481`, `Bogoliubov/Fock.lean:164, 177` | ok, for wave packets |
| 4 | `Bogoliubov/Planck.lean:149, 238`, `Bogoliubov/Fock.lean:193, 223`, `Bogoliubov.lean:39, 49, 58, 68, 111` | ok |
| 5 | `Bogoliubov/Rindler.lean:37, 81, 100, 126, 147, 175` | ok, in 1+1 dimensions |

## Numbers (quick test, `compute/sage/gravity_law/Bogoliubov/verify/check.py`, `check.out`; not a receipt)

- `negPart (toU κ f)` by FFT in `U` against `planck_average`: 0.129277 / 0.129381, 0.121402 / 0.121436, 0.138214 / 0.138250; `posPart − negPart`
  against `kgForm`: equal to 6 digits in those three. The narrowest packet (`δ = 0.15`) gives 0.132583 / 0.137442; its `U` grid does not resolve
  the packet near `U = 0`. A first version that cut the integral where the phase was unresolved gave wrong weights and was replaced.
- `modeFT_eq` at `ν = 0.3`, `k = 1.7`, `ε = 0.5` agrees. The ratio of its closed form at `ε = 1e-5` is −0.3896625 against −e^{−πν} = −0.3896611.
- `kp = kap` and `omp = omg` at `D = 2.5, 4, 7` agree.

## Joins not stated in Lean

- `Bogoliubov/Packets.lean:37`: `kgForm` is the form of functions of one null coordinate; `kg_slice` (161) ties it to a slice of flat `(t, x)`. That
  the form of the field on `kerrBL` reduces to it at the horizon is not stated.
- `Bogoliubov.lean:111`: `hawking_radiation` is a conjunction. No theorem says that the packets counted solve the wave equation of `kerrBL`; the
  operator tends to 0 on the sharp-frequency profile only.
- `Bogoliubov/Fock.lean:167`: `bdag` is not shown to be the adjoint of `b`, nor `expect` positive.
- The module is not imported by `Vendor.lean`.

## Docstrings that say more than the statement

- `Bogoliubov.lean:106`: "`κ₊` is the rate at which the metric is regular in `U`"; the conjunct is a positive limit of
  `(Δ/(r² + a²)) e^{−2κ₊r*}`. Uniqueness of the rate is `kruskal_rate`, not in this theorem.
- `Bogoliubov.lean:84`: `occupation_late` speaks of a fixed time near the horizon and of the wave equation; the statement is invariance under `u ↦ u − s`.
- `Bogoliubov.lean:57`: "`κ₊ = 1/4M`" is not in the statement, which takes the rate `1/(4M)`; it is `rp_zero` (`Bogoliubov/Modes.lean:34`).
- `Bogoliubov/Modes.lean:13`: "the only outgoing one"; `outgoing_unique` (398) assumes `u′ = ipu` and concludes `u = u(0) e^{ipx}`.
- `Bogoliubov/Kruskal.lean:7-9, 68`: for Kerr "the metric in `(U, V)` is finite and nondegenerate"; the statement is the limit of the lapse. The
  pullback is proved for Schwarzschild only.
- `Bogoliubov/Packets.lean:53`: "`O(1/(1 + k²)²)`"; the statement is `C/(1 + k²)`.
- `Bogoliubov/Fock.lean:13, 18`: "the Klein–Gordon product of `g` with the field" and "a state"; no field operator is defined and positivity is not proved.
- `Bogoliubov/Rindler.lean:125`: "the wave equation of flat space"; the statement is for the metric `rindler κ`. Its link to Minkowski is
  `rindler_pullback`; that `waveOpC` commutes with the pullback is not stated here.
