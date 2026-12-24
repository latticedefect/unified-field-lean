# Root: notes

Files: `Root.lean` (`root`), `Root/{Path, Kerr, OpenInputs, Theory, Wave, Lattice, Circle, Complete, Waves}.lean`, `Axioms/Root.lean`,
`scratch/Root/squeeze.py` with `squeeze.out`, `scratch/Root/axioms.out`. Namespace `RH.GravityLaw.Root`.

| File | What it holds |
|---|---|
| `Path` | `RootI`, 40 conjuncts, each the statement (`type_of%`) of a theorem of a module or of `Root` |
| `Kerr` | `horizon_radius`; `KerrPath`, 35 conjuncts |
| `OpenInputs` | `WaveEdge`, `OpenInputs` (9 fields), `rootI_conditional`, `OpenInputs.waveLimits` |
| `Theory` | `CircleExistence`, `GowdyExistence`, `RootII`; what follows from them; `total_flux_zero`, `const_vacuum` |
| `Wave` | definitions of the quantised Gowdy wave map: `IsLatticeFlow`, `gRen`, `Renormalised`, `GowdyField` (with the propagator `U`), `GowdyField.IsLimit`, `GowdyField.Clauses`, `ClassicalLimit` |
| `Lattice` | the couplings of the Gowdy metric (`gowdy_eps`, `gowdy_rate`, `gRen_eps`, `gRen_decouples`, `gRen_one`, `renormalised_one`), the frozen evolution, observables that distinguish the points of the table |
| `Circle` | `CircleTheory`: Hilbert space and unitary evolution for a kernel of correlations; the lattice theories have it |
| `Complete` | one evolution of the module `Evolution` on all of `L²` of the table, with all the properties of `wheelerDeWitt_evolution` |
| `Waves` | `eigen_waves`, `wdw_waves`: every solution with the wall condition is made of Hecke waves |

## Read and searched

Read: `notes/Root.md`, `notes/Root.verify.md`, the checker's report, the eight files of `Root/` as they stood, and for the repairs the Lean of
`ManyPoints/{Lattice,Clauses,Continuum}.lean`, `Gowdy/{Ricci,Solution,Null,Metric}.lean` (`FieldEquations`, `LambdaEquations`, `flux`,
`gowdy_isVacuum_iff`, `IsGowdySolution`, `hasDerivAt_theta`), `WaveBasis.lean`, `WaveBasis/{Laplacian,Basis}.lean` (`IsTableFn`,
`lap_coeff`, `finite_im_le`, `wave_spectral_theorem`), `DeWittWave/Separation.lean` (`separation`, `RadialEq`), `DeWittWave.lean`
(`exists_wdw_solutions`), `Evolution.lean` (`wheelerDeWitt_evolution`, `energy_spectrum`), `Bogoliubov.lean`, `Bogoliubov/{Modes,Planck}.lean`,
`WaveRamanujan/{Zeros,Erh}.lean` (`DedekindFactor`), `BianchiNine.lean` (`Recollapse`) and `notes/BianchiNine.md`.

Searches, `rg --no-ignore --hidden -i -l` over `*.lean *.md *.sage *.py *.tex` of the whole folder (`.lake/packages` left out of the listing):
`unitary.?(propagator|implementab)` (only the files of this module), `momentum constraint|total.?flux` (`docs/DERIVATION_CHAIN_CLEAN.md`,
`READ_BILLIARD.md`, a de Sitter reading note, Yang–Mills and `CentreFlux` Lean about other fluxes; none states the Gowdy constraint),
`eigen_waves|wdw_waves|every.*eigenfunction.*hecke` (`dag/STATE.md`, `Dec22/QuaternionRung/HeckeOperator.lean`, about a quaternion algebra,
and this module), `recollapse|lin.?wald` (`BianchiNine`, `Friedmann` and their notes, `scratch/BianchiNine/recollapse.py`, one FLT file
where the word is a coincidence). Earlier searches of the module are those of its first notes: `gns|gelfand.?naimark|reconstruct`,
`time.?dependent|propagator|dyson`, `coherent state|classical limit|egorov`, `gowdy|asymptotic.?velocity`, `JointExistence`,
`corichi|mena.?marug|pierri`.

Reused by import: every module of the folder named in `Path`, `Kerr`, `OpenInputs`; `Dec21/BilliardBound` (`tile`, `W`, `upper`, `H`).

## Targets

| # | Lean | Status |
|---|---|---|
| 1 | `RootI` | proved, no hypothesis |
| 1, conditional clauses | `rootI_conditional` | proved under `RamanujanPetersson`, `WaveZerosOnLine`, `WaveEdge`, `LimitsAreArea`, `NoEscape`, `Recollapse`, `∀ T, ContinuumCore T`; these seven not closed |
| 2 | `OpenInputs` | stated; its nine fields are not closed |
| 3 | `RootII` | stated as a `Prop`, not proved; restated to the full target (below) |
| 4 | `KerrPath` | proved, no hypothesis |

## What was repaired

| checker's defect | repair |
|---|---|
| no conjunct says every Wheeler–DeWitt solution with the wall condition is made of Hecke waves | `eigen_waves` (an eigenfunction of the Laplacian with `IsTableFn` is, in any Hilbert basis of Hecke waves, a finite combination of the waves of its eigenvalue: finitely many `j`, the other coefficients `0`, the class equal to the finite sum) and `wdw_waves` (a separated solution `R(s)ψ(z)` on the nappe with `ψ` `IsTableFn`: `R` solves the radial equation of some `μ` and `ψ` is that finite combination); both conjuncts of `RootI` |
| `evolution_complete` and `wheelerDeWitt_evolution` are two families | `evolution_complete` now states, for the one family with `F.space = ⊤`, every clause of `wheelerDeWitt_evolution` (gap, spectrum, Wheeler–DeWitt, Klein–Gordon conservation and positivity, Born); `wheelerDeWitt_evolution` and `energy_spectrum` are no longer separate conjuncts |
| the unitary evolution and the classical limit are in different theories | `GowdyField` has a propagator `U τ σ`; `IsLimit.evolution`: its matrix elements are limits of those of the lattice evolutions `V`; `Clauses`: `U τ τ = 1`, `U τ σ U σ ρ = U τ ρ`, strong continuity, `heisenberg : W τ v h = U 0 τ * W 0 v h * U τ 0`. `GowdyExistence` asks one `Q ħ` to have these and the classical limit |
| `LambdaEquations` and the periodic flux missing | `ClassicalLimit` quantifies over Gowdy metrics `gowdy P P' λ` with `IsVacuum` on `base⁻¹' late T0`, `P`, `P'` `C³`, `λ` `C²`, all three `L`-periodic: all of Einstein's equations of the metric. `total_flux_zero`: for such a metric `∫₀ᴸ flux dθ = 0` at every time. `ClassicalLimit.of_fieldEquations`: the field equations with a periodic `λ` solving the `λ` equations give the hypothesis. `const_vacuum`: constant `P`, `Q`, `λ` give a vacuum metric with all the hypotheses |
| only solutions inside the open table | the tile hypothesis is gone: the point `z = (P', e^(−P))` is anywhere in the half-plane; `f v : Obs` is invariant under the reflection group, so `f_v(z)` is its value at the folded point, and solutions that meet the walls are included |
| decoupling not a clause | `Clauses.decoupling` is a clause (fields with supports at distance `d > 0` commute after some time); `Clauses.decoupling_of_causal` shows it follows from `causal`. At each number of points `gRen_decouples`: for every renormalisation `Z > 0` the eigenvalues tend to those of independent billiards |
| couplings and insertions free at `ħ > 0` | `BareGowdy` is replaced by `gRen Z ħ n τ = √(ħ Z ħ n) e^(τ/2)`, lapse exactly `cCl = e^(−τ)`, insertions not depending on the time, and `Renormalised Z A f`: `Z > 0`, `Z → 1` and `A ħ n v → f v` as `ħ → 0`, uniformly in `n` (and `v`, the point). `gRen_eps`: the coupling of neighbours is `e^(−2τ)/(ħZ)²`. `renormalised_one`, `gRen_one`: `Z = 1`, `A = f` meet the clause and give the classical coupling |
| `DedekindFactor` not a field while `Root.lean` says "all" | `Root.lean` and the docstring of `OpenInputs` now say: the statements the folder's theorems take as a hypothesis about every wave, metric or theory. `DedekindFactor ψ` is a property of one wave; `waveZerosOnLine_of_dedekindFactor` takes it for every wave, which is not made a field (for every wave it would say that the `L`-function of every Hecke wave of the table divides a Dedekind zeta function) |
| docstrings `Path:20,32,43,54-55`, `Root.lean:6`, `Theory:6,19,67`, `Kerr:14,48` | rewritten: the quantum part takes the DeWitt wave operator with the walls as the quantisation of the constraint; "inside the light cone of the DeWitt form (`dewitt < 0`)"; one evolution; `CircleExistence.continuum`; "the Gowdy metric", with `λ` fixed by `P`, `Q`; `KerrPath` covers the quantities it lists; the Planck law is for packets in the retarded time, which are not shown to solve the wave equation of `kerrBL` |

## What `RootII` says now

For every Hilbert basis `T` of Hecke waves: `CircleExistence T` (unchanged) and `GowdyExistence T`: on every circle there are observables `f`
that distinguish the points of the table, a renormalisation `Z` and insertions `A` with `Renormalised Z A f`, and lattice evolutions `V ħ n`
with `IsLatticeFlow` for the couplings `gRen Z ħ`, `cCl ħ` (the Hamiltonian of the Gowdy wave map at each time); for every sequence of lattices
a family `Q ħ` such that for every `ħ > 0` along a further subsequence the correlations of all products of insertions and the matrix
elements of `V` converge to those of `Q ħ` (`IsLimit`), and `Q ħ` has `Clauses` (dense states, continuity, the propagator and the Heisenberg
relation, rotations, the light cones `|e^(−τ) − e^(−σ)|`, no smaller cone, decoupling); and `ClassicalLimit L f Q` over all vacuum Gowdy
metrics periodic on the circle.

`RootII.gowdy` derives from it the continuum theory of `ManyPoints` and, for each `Q ħ`, its clauses and `weyl_add`.

**On the Heisenberg clause.** The first notes left out a unitary evolution of the limit, from the free field `φ_ττ = e^(−2τ) φ_θθ`: with the
modes `H_0^(2)(k e^(−τ))` `∑(r_k − 1)²` diverges (`squeeze.out`), so the laws of that field at two times are mutually singular. The checker found that for the field
times `e^(−τ/2)` the same sum settles (`0.03225`). The fields here are bounded functions `f_v(z)` of the point of the table, smeared
along the circle, not the linear field, and no rescaling of them is in the statement. The clause asks that the evolution of the limit
be unitary as the target asks; whether it holds is part of `RootII`. Nothing here proves or refutes it.

**Not checked.** No model of all the clauses of `GowdyExistence` together is constructed, in Lean or on paper. `const_vacuum` gives a metric for
`ClassicalLimit` that does not depend on `θ`; a vacuum metric that depends on `θ` needs `λ` for `exists_wavy_in_table`'s `P = −τ + f(τ) cos θ`,
`Q = ¼`: by hand `λ = −2f cos θ − f f′ sin²θ + ∫₀^τ (1 + f′²)`, using `f″ = −e^(−2τ) f`; not in Lean.

## Open, the exact statements

The fields of `OpenInputs`, each with its module:

- `WaveRamanujan.RamanujanPetersson`, `WaveRamanujan.WaveZerosOnLine`, `Root.WaveEdge` (`∀ ψ s lam, HeckeWave ψ s lam → ∀ w, w.re = 3/2 →
  mellin (gx ψ) w ≠ 0`), `WaveRamanujan.SymSqEntire`;
- `ClassicalLimit.LimitsAreArea`, `ClassicalLimit.NoEscape`;
- `BianchiNine.Recollapse` (`∀ b t₀, (∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀)) → IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀)) →
  ∃ t₁ < t₀, 0 < ∑ i, deriv (b i) t₁`);
- `ManyPoints.ContinuumCore T` for every `T`;
- `Root.RootII`.

None of them was proved in this run.

## Next step

1. `Recollapse`, by the argument written in `notes/BianchiNine.md` (next step there).
2. In Lean, `λ` for the wavy solution, so that `ClassicalLimit` is shown to speak of a vacuum metric that depends on `θ`.
3. The existence of the lattice evolution `V` for the couplings `gRen Z`, `cCl` (`IsLatticeFlow` with a time-dependent Hamiltonian).

## Build and axioms

`check.sh Vendor.Whole.Dec24.GravityLaw.Root`: `Build completed successfully (16872 jobs).`
`check.sh Vendor/Whole/Dec24/GravityLaw/Axioms/Root.lean`:

```
'RH.GravityLaw.Root.root' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.RootI' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.KerrPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.rootI_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.OpenInputs.waveLimits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_complete_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.evolution_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.eigen_waves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.wdw_waves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.horizon_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.RootII' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.RootII.gowdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.CircleExistence.continuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.ClassicalLimit.of_fieldEquations' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.total_flux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.const_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_wavy_in_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.GowdyField.weyl_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.GowdyField.Clauses.decoupling_of_causal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.CircleTheory.Reconstructs.realTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.lat_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.frozen_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gowdy_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gowdy_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gowdy_decouples' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gRen_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.renormalised_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gRen_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.gRen_decouples' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_separating' depends on axioms: [propext, Classical.choice, Quot.sound]
```
