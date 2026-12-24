# Root: notes

Files: `Root.lean` (`root`), `Root/{Path, Kerr, OpenInputs, Theory, Wave, Lattice, Circle, Complete}.lean`, `Axioms/Root.lean`, `scratch/Root/squeeze.py` with
`squeeze.out`. Namespace `RH.GravityLaw.Root`.

| File | What it holds |
|---|---|
| `Path` | `RootI`, 40 conjuncts, each the statement (`type_of%`) of a theorem of a module |
| `Kerr` | `horizon_radius`; `KerrPath`, 35 conjuncts |
| `OpenInputs` | `WaveEdge`, `OpenInputs` (9 fields), `rootI_conditional`, `OpenInputs.waveLimits` |
| `Theory` | `CircleExistence`, `GowdyExistence`, `RootII`; what follows from them |
| `Wave` | definitions of the quantised Gowdy wave map: `IsLatticeFlow`, `BareGowdy`, `GowdyField`, `GowdyField.Clauses`, `ClassicalLimit` |
| `Lattice` | the couplings of the Gowdy metric, the frozen evolution, observables that distinguish the points of the table |
| `Circle` | `CircleTheory`: Hilbert space and unitary evolution for a kernel of correlations; the lattice theories have it |
| `Complete` | the evolution of the module `Evolution` on all of `L²` of the table |

## Read and searched

Read: the notes and `*.verify.md` of the modules that `Path`, `Kerr` and `OpenInputs` use; of the others (`AdsHole`, `Calculus`, `Covariance`, `Friedmann`, `Identities`, `Linearised`,
`MyersPerryVacuum`) the targets sections, some with long lines cut, and a search of the notes for named propositions left open, which found none; the Lean of the main files and of the definitions used (`ManyPoints/{Lattice, Clauses, Continuum, Compactness}`,
parts of `Gowdy`, `Evolution`, `WaveBasis`, `Horizon`, `Bogoliubov`, `KerrWave`, `WaveRamanujan`, `ClassicalLimit`), `Dec24/InversionPath/Path.lean`,
`Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean`. The proofs in the modules were not read again.

`rg --no-ignore --hidden -i` over `*.lean *.md *.sage *.py *.tex` of the whole folder, `.lake/packages` left out, file names only: `gns|gelfand.?naimark|reconstruct(ion|s)` (2777
files, too wide to be of use), `time.?dependent|propagator|time.?ordered|dyson` (203), `coherent state|classical limit|egorov|semiclassical|ehrenfest` (86), `gowdy|asymptotic.?velocity`
(outside this folder one: `LIVE_PROOF.md:99`), `JointExistence|Hierarchy` (1462), `corichi|mena.?marug|pierri|unitar(y|ily) implement` (2, loop-gravity reading notes). The first 25 names of each
were listed and, but for the lines of `LIVE_PROOF.md`, the matches were not opened. This is not a claim that nothing related is on disk.

Reused by import: every module of the folder named in `Path`, `Kerr`, `OpenInputs`; `Dec21/BilliardBound` (`tile`, `W`, `eq_one_of_mem_tile`).

## Targets

| # | Lean | Status |
|---|---|---|
| 1 | `RootI` | proved, no hypothesis |
| 1, conditional clauses | `rootI_conditional` | proved under `RamanujanPetersson`, `WaveZerosOnLine`, `WaveEdge`, `LimitsAreArea`, `NoEscape`, `Recollapse`, `∀ T, ContinuumCore T` |
| 2 | `OpenInputs` | the structure is stated; its fields are open |
| 3 | `RootII` | stated as a `Prop`, not proved. Corrected in one point, below |
| 4 | `KerrPath` | proved, no hypothesis |

**1.** Added here for it: `exists_complete_family`, `evolution_complete`. The module `Evolution` evolves the closed span of one sequence of waves and does not claim it is the whole
space; the basis of `WaveBasis` makes it all of `L²(tile)`. The wave operator of the DeWitt metric is the quantisation of the constraint by the choice of that operator (no ordering
term); no theorem derives the choice.

**2.** Fields: the seven inputs of `rootI_conditional`, `SymSqEntire` (no theorem of the folder uses it), and `RootII`. `WaveEdge` is defined here: the hypothesis `hedge` of
`zeros_on_line_of_edge`, for every wave. Not fields: `WaveLimitsExist` (follows, `OpenInputs.waveLimits`) and `DedekindFactor` (a property of one wave, sufficient for
`WaveZerosOnLine`, needed by nothing). The other modules' notes report no named Prop (`Linearised.newton_of_isGeodesic` has a hypothesis, a family of geodesics, whose existence is not proved; no statement here uses it).

**4.** Added here: `horizon_radius`, `g^{rr} = 0` in ingoing coordinates exactly at the tree's `rp`, `rm`; the module `Horizon` took `rp` as the root of `Δ`. The near-region symmetry is
local, as `notes/KerrWave.md` says, `temperature_right`, `temperature_left` give `β²` inside a family of triples, and the Planck law is that of the packets at the horizon, without the passage to infinity.

## What `RootII` says

For every Hilbert basis `T` of Hecke waves:

- `CircleExistence T`: `ContinuumExistence T` of `ManyPoints` with, for the limit kernel, a Hilbert space with a cyclic vacuum, a Euclidean evolution, and a strongly continuous
  one-parameter unitary group that is its continuation to imaginary time. `lat_reconstructs`: every lattice theory has this (cyclicity of the vacuum is not claimed for the lattice).
- `GowdyExistence T`: for every `L > 0`, observables `f v` that distinguish the points of the table; for every `ħ > 0` couplings, insertions, and unitary evolutions `V` of the lattice
  theories that solve the Schrödinger equation with the time-dependent Hamiltonian; along every sequence of lattices a subsequence of all correlations, at all times, converges to those of a
  field with `GowdyField.Clauses` (dense states, continuity, rotations, commutation outside the light cones `|e^(−τ) − e^(−σ)|`, no smaller cone); and `ClassicalLimit`.
- The Hamiltonian comes from the source metric of `Gowdy.isWaveMap_halfPlane_iff`: `½∫(|π|² + e^(−2τ)|∂_θ z|²)`. `gowdy_eps`, `gowdy_rate`: with `g² = ħe^τ`, `c = e^(−τ)` it is
  `(ħ(n+1)/2L)(ham(e^(−2τ)/ħ²) − λ_0)`, so the coupling `e^(−2τ)` of `ManyPoints.lamN_decoupling` is derived and not chosen (`gowdy_decouples`).
- Decoupling at the singularity: it is a consequence of the light cones, `GowdyField.Clauses.decoupling`; at each number of points it is proved (`gowdy_decouples`).
- Classical limit: for each solution of the Gowdy field equations in the table on `[τ₀, τ₁]` there are states in which every `e^{iΦ_v(τ,h)}` has the expectation of the solution as `ħ → 0`.
  `ClassicalLimit.of_vacuum` states it for a metric with `IsVacuum`; `exists_wavy_in_table` gives a solution that depends on `θ`, so it is not empty.
- From the statement: `RootII.gowdy`.

**The correction.** The task asks for the limit "with its unitary evolution". For the Gowdy part no unitary operator on the Hilbert space of the limit is asked to carry the fields at
one time to those at another. Quick test, the free field `φ_ττ = e^(−2τ) φ_θθ` in the vacuum of the modes `H_0^{(2)}(k e^(−τ))` (`squeeze.out`):

```
10000 variance ratio tau=1 / tau=0: 2.71828180675  e = 2.71828182846
sum_{k<=2000} (r_k-1)^2 = 5900.949
```

The sum of `(r_k − 1)²` diverges, so by the criterion of Kakutani and Feldman–Hájek the laws of the field at the two times are mutually singular, and a unitary that carries one into the other does not
exist. (Paper argument, for the free field; that unitarity needs a rescaled field is the subject of work of Corichi, Cortez and Mena Marugán on Gowdy models, cited from memory, not looked up.)
So the field is in the Heisenberg picture: one Hilbert space, unitary exponentials at every time, limits of lattice theories whose evolution is unitary. The part with a unitary group in
the limit is `CircleExistence`, where the Hamiltonian does not depend on the time.

**Choices.** The couplings `g ħ n τ`, `c ħ n τ` may depend on the number of points and the time, and must tend to those of the wave map as `ħ → 0` (`BareGowdy`): a limit `n → ∞` may need it. The reference state is the
state of lowest energy at the time `0`. The Schrödinger equation is asked in the weak sense on the core; `frozen_flow` proves it for couplings that do not depend on the time. For
couplings that do, the existence of `V` is part of the statement and is not proved.

**Not checked.** No model of all the clauses of `GowdyExistence` together is constructed, in Lean or on paper.

## Next step

1. The existence of the lattice evolution `V` for the couplings `gCl`, `cCl` (`IsLatticeFlow`): the first clause of `GowdyExistence` that speaks of a finite system only.
2. `UniformTime` from the energy bound written out in `notes/ManyPoints.verify.md`, 5a.
3. `Vendor.lean` does not list the modules of this folder, but for `Defs` and `OpenaiTwo`; `sh scripts/mk_roots.sh` adds them. Not one of this module's files.

## Build and axioms

`check.sh Vendor.Whole.Dec24.GravityLaw.Root`: `Build completed successfully (16871 jobs).` The other modules named in the folder were built first, each `Build completed successfully`.
`check.sh Vendor/Whole/Dec24/GravityLaw/Axioms/Root.lean`:

```
'RH.GravityLaw.Root.root' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.RootI' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.KerrPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.rootI_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.OpenInputs.waveLimits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_complete_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.evolution_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.horizon_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.RootII' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.RootII.gowdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.CircleExistence.continuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.ClassicalLimit.of_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_wavy_in_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.GowdyField.weyl_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.GowdyField.Clauses.decoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.CircleTheory.Reconstructs.realTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.lat_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.frozen_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gowdy_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gowdy_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gowdy_decouples' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.bareGowdy_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_separating' depends on axioms: [propext, Classical.choice, Quot.sound]
```
