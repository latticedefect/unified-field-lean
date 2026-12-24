# Root: verification, second pass

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Read in full: `Root.lean`, the nine files of `Root/`, `Axioms/Root.lean`, `notes/Root.md`, `Defs.lean`. Read for the statements they use:
`ManyPoints/{Lattice,Continuum,Coupling}.lean`, `Gowdy/{Ricci,Solution,Example}.lean`, `WaveBasis`, `DeWittWave/Separation.lean`, `HeckeWave`, `Bogoliubov.lean`. The other conjuncts were judged by
their statements in part and by their own `*.verify.md`; their proofs were not read.

## Compile, constructs, axioms

- `check.sh Vendor.Whole.Dec24.GravityLaw.Root`: `Build completed successfully (16872 jobs).` (replayed from the build record).
- `check.sh …/Axioms/Root.lean`: 30 lines, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`: none.

## Targets

| # | Lean | Verdict |
|---|---|---|
| 1 | `RootI` (`Root/Path.lean:66`) | ok |
| 1b | `rootI_conditional` (`Root/OpenInputs.lean:75`) | conditional, as the target asks, on seven Props |
| 2 | `OpenInputs` (`Root/OpenInputs.lean:38`) | ok as a list; its field `whole_metric` is `RootII`, see 3 |
| 3 | `RootII` (`Root/Theory.lean:75`) | **weakened** (nearest label: a stated Prop, not proved, two of whose clauses do not fit the lattice theory they are about) |
| 4 | `KerrPath` (`Root/Kerr.lean:56`) | ok |

**1.** The two gaps of the first pass are closed: `eigen_waves`, `wdw_waves` (`Root/Waves.lean:29,67`) and one family in `evolution_complete` (`Root/Complete.lean:47`). `IsWaveBasis` is inhabited by
`exists_waveBasis`; `Re s = ½` is not a field of `HeckeWave`, so `HeckeWave.half` is a theorem.

**3.** Repaired since the first pass: `λ` and its equations, one theory with both a propagator and a classical limit, couplings fixed. What is wrong now:

1. *The classical limit at the walls.* `ClassicalLimit` (`Root/Wave.lean:195`) no longer asks that the solution stays in the table, and asks for the folded solution. The lattice couples neighbours by
   `gap = dist (z i) (z (i+1))` between points of the tile (`ManyPoints/Coupling.lean:33`), not by the distance between orbits of the reflection group. Where a solution crosses a wall at some `θ`, its fold has a
   kink there, and this coupling pulls the kink straight. Test A below: started on the folded data the classical chain leaves the folded solution by an amount that does not shrink with the number of points
   (control away from the walls: error to 0). The metric is in the range of the clause: `wavyP 0`, `wavyL 0` (`Gowdy/Example.lean:217`), and the same `λ` with `Q = ¼`. So the clause asks of these
   lattices a limit that their classical motion does not have. This is numerical evidence, not a proof of `¬ RootII`.
2. *The propagator in a fixed Hilbert space.* `IsLimit.evolution` (`Root/Wave.lean:137`) makes `U τ σ` the limit of the matrix elements of `V`, and `Clauses` makes `U` unitary and strongly continuous with
   `U 0 0 = 1`, so `⟪vac, V(τ,0) vac⟫` must stay away from `0` for small `τ` as `n → ∞`. Test B: in the free analogue it tends to `0` at every fixed `τ > 0`. The answer in `notes/Root.md` ("on bounded
   observables, not on the linear field") does not meet this: `evolution` speaks of `V` itself, whatever the insertions, and a rescaling of the field is not available in the clause. For the interacting lattice nothing is proved.
3. *Decoupling.* `Clauses.decoupling` (`:170`) follows from `causal` (`Clauses.decoupling_of_causal`), so it adds nothing. That the evolution of the limit tends to that of independent billiards is not stated;
   `gRen_decouples` says it for the eigenvalues at each fixed number of points.
4. No Lean theorem gives a `V` for the couplings `gRen`, `cCl` that `RootII` uses; `frozen_flow` is for couplings constant in time.

No clause is `True`, `WaveSystem ℕ` is inhabited, and the hypotheses of `ClassicalLimit` can be met. No contradiction was derived in Lean.

**4.** Unchanged. The Planck law is for packets in the retarded time, now said in the docstring. `temperature_right`, `temperature_left` give `β²` inside a family.

## Numbers: `scratch/Root/verify/pass2.py`, `pass2.out` (floating point, quick tests)

- A. `P = f(τ) cos θ`, `Q = 0`: on `x = 0` with `u = log y` the lattice is a flat chain `u ≥ 0` with a hard wall. From `τ = 0`: at `τ = 0.25` sup error 1.12, 1.16, 1.18, 1.19, 1.20 and L¹ error 0.5326 at
  every size for `N = 200 … 3200`; control `P + 10`: 8e-6 to 3e-8.
- B. `|⟪vac₀, V(τ,0) vac₀⟫|` for the free modes `φ″ + e^(−2τ) w² φ = 0`, `n + 1 = 41, 161, 641, 2561`: 0.985, 0.907, 0.671, 0.202 at `τ = 0.1`; 0.546, 0.087, 5e-5, 6e-18 at `τ = 0.5`.
- The first pass's `check.py` (ingoing Kerr `g^{rr}`, `gowdy_rate`, `gowdy_eps`, the wavy mode) still applies; these statements did not change.

## Docstrings and notes that say more than the Lean

- `Root/Wave.lean:191-193`, `Root/Theory.lean:19-20`: "solutions that meet the walls are included" as the classical limit; see 3.1.
- `Root/Lattice.lean:15`: the clauses of `RootII` about the finite theories "can be met"; the flow is shown only for frozen couplings.
- `Root/Theory.lean:16-17`, `Root/Wave.lean:93`: the renormalisation "vanishes"; the statement is `Z → 1` and `A → f`.
- `Root/Path.lean:53-54`, `Root/Waves.lean:7-12`: "wall condition and finite energy"; `IsTableFn` also asks smoothness of every order on the whole half-plane and a square-integrable Laplacian.
- `notes/Root.md` ("Not checked", "Next step" 2): `λ` for the wavy solution "not in Lean"; `wavyL`, `wavy_isVacuum` (`Gowdy/Example.lean:133,217`) give it for `Q = 0`, every `v`.
