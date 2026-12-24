# Root: notes

Files: `Root.lean` (`root`), `Root/{Path, Kerr, OpenInputs, Theory, Wave, Lattice, Circle, Complete, Waves, Recollapse, SkewOde, Galerkin,
Propagator, LatticeDomain, LatticeFlow}.lean`, `Axioms/Root.lean`, `compute/sage/gravity_law/Root/axioms.out`. Namespace `RH.GravityLaw.Root`. The new files are
modules of the build through `Root.lean` (`Path` imports `Recollapse` and `LatticeFlow`; `Lattice` imports `LatticeDomain`); `Vendor.lean` is
not mine to edit.

| File | What it holds |
|---|---|
| `Path` | `RootI`, 45 conjuncts, each the statement (`type_of%`) of a theorem of a module or of `Root` |
| `Kerr` | `horizon_radius`; `KerrPath`, 35 conjuncts |
| `OpenInputs` | `WaveEdge`, `OpenInputs` (8 fields), `rootI_conditional`, `OpenInputs.waveLimits` |
| `Recollapse` | `recollapse : BianchiNine.Recollapse`; `every_vacuum_approaches` |
| `SkewOde` | `u' = A(t)u` with `A` bounded, norm-continuous and skew: norm conserved, uniqueness, existence on `[−T, T]` (Picard–Lindelöf on the field cut off by the retraction onto a ball) |
| `Galerkin` | `Sys`: a closed form with eigenbasis, a bounded positive coupling form, a `C¹` coupling `ε(t)`, a rate and a shift; the finite equations on the first `N` eigenvectors; energy bound and Hölder bound uniform in `N`; the tail keeps its norm |
| `Propagator` | `Sys.exists_flow`: the limit along an ultrafilter is a unitary propagator, strongly continuous, solving the weak Schrödinger equation of `r(t)(h(t) − l(t))` on the common domain |
| `LatticeDomain` | `coup_exists` (the coupling maps the form domain boundedly into `L²`), `ham_dom` (the domain of `ham_0` lies in the domain at every coupling, `ham_ε f = ham_0 f + εc`), `repr_ham`, `ham_of_coef` |
| `LatticeFlow` | `exists_latticeFlow`, `exists_gowdyFlow`, `gRen_rate`, `freeFlow`, `freeFlow_waves`, `flow_decouples` |
| `Theory` | `CircleExistence`, `GowdyExistence`, `RootII`; `IsLimit.evolution`, `Clauses.commute_late`, `weyl_add`, `RootII.gowdy`, `total_flux_zero`, `const_vacuum`, `wavy_vacuum_in_table` |
| `Wave` | `IsLatticeFlow`, `gRen`, `Renormalised`, `GowdyField` (spaces `H τ`, fields `φ τ`, evolution `U τ σ`, Heisenberg field `W`), `IsLimit`, `Clauses`, `ClassicalLimit` |
| `Lattice` | couplings of the Gowdy metric, `frozen_flow`, `exists_separating` |
| `Circle`, `Complete`, `Waves` | as before (`CircleTheory`; one complete family of `Evolution`; `eigen_waves`, `wdw_waves`) |

## Read and searched

Read: `notes/Root.md`, `notes/Root.verify.md` and the checker's report; all of `Root/`; `ManyPoints/{FormOperator, Eigenvalues, Perturbation,
Coupling, Coupled, Lattice}.lean`; `Evolution/Diagonal.lean`; `BianchiNine.lean`, `BianchiNine/{Vacuum, Flow, Existence}.lean`, `notes/BianchiNine.md`;
`Gowdy/Example.lean`; `WaveBasis/Laplacian.lean` (`IsTableFn`); `notes/WaveRamanujan.md`; Mathlib `Analysis/ODE/{PicardLindelof, ExistUnique}`.

Searches, `rg --no-ignore --hidden -i` over the Lean of the whole folder, then `*.md *.sage *.py *.tex`:
`recollapse|lin.?wald` (`BianchiNine`, `Friedmann` and notes; the only statement is `BianchiNine.Recollapse`, no proof);
`IsPicardLindelof|ODE_solution` (used in `BianchiNine/Existence.lean`, `Friedmann/Solutions.lean`, `Dec22/HartnollAdelic/BesselUnique.lean` and the
Yang–Mills trees for finite-dimensional equations; none for an operator equation on a Hilbert space);
`ODE.picard|ordered.?exponential|timeOrdered|propagator|dyson` (Yang–Mills plaquette files about other objects; no time-dependent unitary
propagator); `rankin|unfolding` (the Rankin–Selberg files of `Dec22/HartnollAdelic`, `Dec18/TurokCmHartnollMp`, `Nov03/Rankin.lean`; none gives
`L(1 + it) ≠ 0` for the waves). Earlier searches of the module are those of its first notes.

Reused by import: every module of the folder named in `Path`, `Kerr`, `OpenInputs`; `ManyPoints` (`FormEmb`, `Spectral`, `pert`, `op`,
`mem_op_iff`, `coupOp`, `memLp_height`, `ham`, `lamN_bounds`, `eigB`, `ham_zero_waveBasis`); `Evolution` (`flow`, `gen_of_coef`,
`hasDerivAt_flow`); `BianchiNine` (`Recollapse`, `wallForce_*`, `wallPot_eq`, `bianchiNine_gauge_isVacuum_iff`, `approach`,
`singular_of_recollapse`, `sumB`, `expan`, `pot`); `Gowdy` (`wavyP`, `wavyL`, `partial_wavyL`, `gowdy_isVacuum_iff`).

## Targets

| # | Lean | Status |
|---|---|---|
| 1 | `RootI` | proved, no hypothesis (45 conjuncts) |
| 1, conditional clauses | `rootI_conditional` | proved under `RamanujanPetersson`, `WaveZerosOnLine`, `WaveEdge`, `LimitsAreArea`, `NoEscape`, `∀ T, ContinuumCore T`; these six not closed |
| 2 | `OpenInputs` | stated, 8 fields, none closed (`Recollapse` removed: proved) |
| 3 | `RootII` | corrected (below) and stated; not closed |
| 4 | `KerrPath` | proved, no hypothesis |
| — | `recollapse : BianchiNine.Recollapse` | proved, no hypothesis (was an open input) |
| — | `exists_gowdyFlow`, `flow_decouples` | proved, no hypothesis |

## What was repaired

| checker's defect | repair |
|---|---|
| `ClassicalLimit` asks for the folded solution across walls, which the lattice coupling `dist(z_i, z_{i+1})` does not follow | corrected: `ClassicalLimit` asks the limit only on intervals `[τ₀, τ₁]` during which all points `(P', e^(−P))` lie in one copy `g⁻¹(tile)` of the table (hypothesis `∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt … ∈ tile`). There the folded and the unfolded solution differ by one element of `W`, the lattice coupling is the distance of the solution, and the numerical failure (test A: a wall crossed between neighbours) is outside the clause. `wavy_vacuum_in_table`: the θ-dependent vacuum metric `wavyP (−1)`, `P' = ¼`, `λ = wavyL (−1)` meets every hypothesis on every `[τ₀, τ₁]` with `τ₀ > 2π`, so the clause is not empty |
| `IsLimit.evolution` with a unitary `U` on a fixed space forces `⟪vac, V(τ,0) vac⟫` away from `0`, false in the free analogue | corrected: `GowdyField` has a space `H τ` for every time, fields `φ τ` on it, the evolution `U τ σ : H σ ≃ H τ`, and the Heisenberg field `W τ = U 0 τ ∘ φ τ ∘ U τ 0` on `H 0`. `IsLimit` is now the convergence of the correlations of products of insertions at any times, each `V 0 τ e^{iΦ} V τ 0` on the lattice; this asks no overlap of states of two times. `IsLimit.evolution` (theorem): matrix elements of `V τ σ` between states carried to `σ` and `τ` converge to those of `U τ σ` |
| `decoupling` follows from `causal` | replaced. `commute_late` is the old statement, a theorem. The clause `decoupling` now says: for every `d > 0` there is `T0` such that for `τ, σ ≥ T0` every bounded `S` that commutes with all fields at times within any `δ` of `σ` whose supports are within `d` of that of `h` commutes with `W τ v h`: each arc evolves by itself. Added `time_slice` (the insertions near any time are cyclic). At the lattice, the statement that the evolution tends to independent billiards is proved: `flow_decouples` |
| no Lean theorem gives `V` for `gRen`, `cCl` | `exists_gowdyFlow`: for every `Z` with `ħZ > 0`, every `L > 0` and every number of points there is `V` with `IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V` (from `Sys.exists_flow`, `ham_dom`). `IsLatticeFlow.schrodinger` now quantifies over the domain of the uncoupled Hamiltonian, which `ham_dom` shows lies in the domain at every coupling (the old core is in it) |
| `OpenInputs.whole_metric` carries those problems | carries the corrected `RootII` |
| docstrings `Wave:191-193`, `Theory:19-20` (walls) | rewritten: one copy of the table, with the reason |
| docstring `Lattice:15` | rewritten; the evolution is in `LatticeFlow` |
| docstrings `Theory:16-17`, `Wave:93` ("vanishes") | now `Z → 1` and `A → f` |
| docstrings `Path:53-54`, `Waves:7-12` ("wall condition and finite energy") | now say `IsTableFn` and what it contains |
| notes: `λ` of the wavy solution "not in Lean" | it is `Gowdy.wavyL`; used in `wavy_vacuum_in_table` |

## Proved this pass

* `recollapse`. Read toward `t → −∞` (`s = −t`) a solution with `∑ b' ≤ 0` everywhere is `Back b v a` on `s > a` with expansion `P ≥ 0`.
  `expan_pos`: `P e^(−S)` decreases, so `P = 0` at one time gives `P = 0` after, then all velocities and forces vanish, impossible.
  `ratio_small`: `P e^(−2S/3)` decreases to below any `κ`. `window`/`no_tie`: when it is below `1/40000` the two smallest `bᵢ` are never equal
  (with `x₁ = x₂ = m ≤ x₀` the scale factors move by at most `1/100` during `1/m` while `b₀'' ≤ −m²/4`). So one axis is the smallest for
  all late times (intermediate value), and `not_min` excludes that: with `c = b₀ + b₁`, `p = c'`, `p' ≤ −e^(S + b₂)`; `p > 0`;
  `log p + 2C e^(c/2)` decreases (`C` from the constraint) and `e^(K − c) ≤ p²/2`; as `c → ∞` these contradict.
  `every_vacuum_approaches`: every vacuum Bianchi IX metric on `t < t₀` has volume `→ 0`, a time of growth and blow-up limits.
* `exists_gowdyFlow`, through `SkewOde`, `Galerkin`, `Propagator`, `LatticeDomain`, `exists_latticeFlow`.
* `flow_decouples`: for every evolution with the Gowdy couplings and every state `x`, `‖V(τ + s, τ) x − freeFlow s x‖ ≤ η` for all `τ ≥ T0`,
  `s ≥ 0`; on the domain the squared distance is at most `K e^(−2τ)`. `freeFlow_waves`: the free evolution multiplies a product of Hecke
  waves by `exp(−iρs(∑ s_{J i}(1 − s_{J i}) − λ_0))`.

## What `RootII` says now

For every Hilbert basis `T` of Hecke waves: `CircleExistence T` (unchanged) and `GowdyExistence T`: on every circle there are `f` with
`Separating`, `Z`, `A` with `Renormalised Z A f`, and `V ħ n` with `IsLatticeFlow` for `gRen Z ħ`, `cCl ħ`; for every sequence of lattices a
family `Q ħ` such that for every `ħ > 0` along a further subsequence the correlations of all products of insertions at all times converge
to those of `Q ħ` (`IsLimit`), and `Q ħ` has `Clauses` (dense states; `U τ τ = 1`, `U τ σ U σ ρ = U τ ρ`; continuity in time and in the test
function; time slice; rotations; the light cones `|e^(−τ) − e^(−σ)|`; no smaller cone; decoupling of the arcs); and `ClassicalLimit L f Q`
over all vacuum Gowdy metrics periodic on the circle, on intervals where their points stay in one copy of the table.

What the finite theories need is proved: `exists_separating`, `renormalised_one`, `exists_gowdyFlow` (so the first three conjuncts of
`GowdyExistence` hold with `Z = 1`, `A = f`), and `flow_decouples`. The spaces `H τ` for `τ ≠ 0` enter the clauses only through `W`; a
theory with `H τ = H 0` and `U = 1` is allowed when its `W` has the clauses.

## Open, the exact statements

The fields of `OpenInputs`:

- `WaveRamanujan.RamanujanPetersson := ∀ ψ s lam, HeckeWave ψ s lam → ∀ p, p.Prime → (lam p).re ^ 2 ≤ 4 * p`;
- `WaveRamanujan.WaveZerosOnLine := ∀ ψ s lam, HeckeWave ψ s lam → ∀ w, 1/2 < w.re → w.re < 3/2 → mellin (gx ψ) w = 0 → w.re = 1`;
- `Root.WaveEdge := ∀ ψ s lam, HeckeWave ψ s lam → ∀ w, w.re = 3/2 → mellin (gx ψ) w ≠ 0`;
- `WaveRamanujan.SymSqEntire` (see `notes/WaveRamanujan.md`);
- `ClassicalLimit.LimitsAreArea`, `ClassicalLimit.NoEscape`;
- `ManyPoints.ContinuumCore T` for every `T`;
- `Root.RootII`.

None of them was proved in this run.

## Next step

1. `RootII`, the finite-`n` part being done: the convergence along subsequences of the correlations of `latState` for the Gowdy couplings,
   uniformly in the number of points (the time-dependent analogue of `ManyPoints.Compactness`, using the Hölder bound of `Galerkin` and
   `flow_decouples`).
2. `WaveEdge`, from the Rankin–Selberg series with its simple pole (`wave_L_inputs`) and `L(Sym²)` on `σ > 1` (`symSq_extend`).

## Build and axioms

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Root`: `Build completed successfully (16878 jobs).`
`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/Root.lean`:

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
'RH.GravityLaw.Root.GowdyField.Clauses.commute_late' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.GowdyField.IsLimit.evolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.wavy_vacuum_in_table' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'RH.GravityLaw.Root.recollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.every_vacuum_approaches' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.Sys.exists_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.coup_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.ham_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_latticeFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.exists_gowdyFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.freeFlow_waves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Root.flow_decouples' depends on axioms: [propext, Classical.choice, Quot.sound]
```
