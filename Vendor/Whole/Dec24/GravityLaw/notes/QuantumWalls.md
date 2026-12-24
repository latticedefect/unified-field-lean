# QuantumWalls: the Dirichlet walls from the quantum equation with its real potential

Tom, 2026-12-24: "Derive the walls. Prove Dirichlet walls from the quantum equation with its real wall potential".

What it proves: the wave of the homogeneous vacuum universe, with the exponential curvature potential of Bianchi IX and no condition at a
wall, tends toward the singularity to a wave that is zero beyond the walls and solves the problem with zero on the walls: the
Laplacian `lapOp.closure` of `WaveBasis`, whose eigenfunctions are the Hecke waves. Before this the walls entered `DeWittWave` "as a
Dirichlet condition, not as a potential" (`notes/DeWittWave.md`).

Files: `QuantumWalls/{Potential, Abstract, Slices, Fold, Form, TestFn, WeakGreen, CutWave, Pair, Limit, Main, Equation}.lean`,
`QuantumWalls.lean`, `Axioms/QuantumWalls.lean`. Namespace `RH.GravityLaw.QuantumWalls`.

## The steps

| step | Lean | statement |
|---|---|---|
| 1 | `quantum_polar` | the quantised constraint `wdwOp Ψ = c wallPot(−β) Ψ` is `∂_s(s² ∂_s Ψ) + (hypLap + pot (2c) s) Ψ = 0` on the whole half-plane, `pot c s z = c s² wallPot(−β(s, z))` |
| 2 | `neg_le_wallPot` | `wallPot(−β(s, z)) ≥ −2 e^(−2s)` at every point, from `wallPot = ½(A₀ − A₁ − A₂)² − 2A₁A₂` |
| 3 | `wave_weak`, `wave_unique`, `wave_equation`, `slice_equation` | `wave q f` is the one wave of finite energy (in the sector odd under the relabellings) with `(hypLap + q + 1) u = f`; it solves the equation as a distribution, against every `C²` function of compact support, across the walls |
| 4 | `weak_zero` | a weak limit of waves of bounded energy is zero beyond the walls: the potential tends to `+∞` there |
| 5 | `wall_bound`, `cutC_tendsto` | a function that is zero on the walls keeps no potential energy in the limit: `s² e^(−4βs) β² ≤ 1` |
| 6 | `green_lim` | Green's identity for a wave that is zero beyond the walls against a cut-off Hecke wave, whose normal derivative at the wall is not zero: the wave has no trace there |
| 7 | `starProjection_tendsto`, `dirichlet_walls` | the solutions converge in `L²`, with gradient and potential energy; on the tile the limit is `(L + 1 + η)⁻¹ f` |
| 8 | `hecke_limit` | with a Hecke wave on the table as source the limit is that Hecke wave over `¼ + (Im s)² + 1 + η` |
| 9 | `quantum_walls` | steps 1, 3 and 7 in one statement, with Einstein's equations for Bianchi IX |

## Reused

`BianchiNine`: `wallPot`, `betaOf`, `bigTable`, `wallPot_tendsto_atTop`, `exists_relabel`, `wallPot_relabel`. `DeWittWave`: `wdwOp`,
`polar_form_hypLap`. `WaveBasis`: `lapOp`, `wave_spectral_theorem`, `exists_waveBasis`. `BilliardBound`: `tile`, `Odd`, `zero_of_fixed` (an odd
function is zero on its mirrors), `HeckeWave.oddW`. `ManyPoints.Moebius`: `lap1_W` (the Laplacian commutes with the reflections).

Searched before writing (all of `Vendor`, `Solutions`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake/ym_gap`, and the notes): vanishing at a
wall, Dirichlet, hard, sharp and infinite wall, confinement, penalty, barrier, strong resolvent, Mosco. The results on vanishing at a wall
found there (`odd_automorphic_walls`, `odd_walls`, `HeckeWave.walls`, `waveF_wall`) come from oddness; none takes the limit of the potential.

## Checked

2026-12-24: `lake build Vendor.Whole.Dec24.GravityLaw.QuantumWalls` completes, no `sorry`; `Axioms/QuantumWalls.lean` prints
`[propext, Classical.choice, Quot.sound]` for the twelve theorems it lists.

## What is taken, not derived

- The ordering of the quantised constraint: the wave operator of the DeWitt metric.
- The sector odd under the relabellings of the axes. It gives the two symmetry walls `β₁ = β₂` and `β₂ = β₃`; the potential gives the
  curvature walls `βᵢ = 0`.
- The limit is taken slice by slice: `u_s` solves the space part of the equation at each `s`, with a fixed source `f`. That a solution of the
  full wave equation in `s` follows the Dirichlet evolution at late times is not stated here.
