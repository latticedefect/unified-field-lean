# Root: verification, third pass

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Read in full: `Root.lean`, the fifteen files of `Root/`, `Axioms/Root.lean`, `notes/Root.md`, `Defs.lean`. Read for the statements they use:
`ManyPoints/{Lattice,Coupling,Compactness}.lean`, `BianchiNine.lean`, `WaveRamanujan/Zeros.lean`, `Bogoliubov.lean`, `KerrWave.lean` (in part). The other conjuncts of `RootI` and `KerrPath` were judged
from their own `*.verify.md` and the earlier passes; their proofs were not read again.

## Compile, constructs, axioms

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Root`: `Build completed successfully (16878 jobs).`
- `scripts/lean_queue.sh …/Axioms/Root.lean`: 42 lines, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`: none.

## Targets

| # | Lean | Verdict |
|---|---|---|
| 1 | `RootI` (`Root/Path.lean:70`) | ok, 45 conjuncts, no hypothesis |
| 1b | `rootI_conditional` (`Root/OpenInputs.lean:71`) | conditional, as the target asks, on six Props |
| 2 | `OpenInputs` (`Root/OpenInputs.lean:37`) | ok as a list of 8 fields; `whole_metric` is `RootII`, see 3; `DedekindFactor` is left out, and the docstring says so |
| 3 | `RootII` (`Root/Theory.lean:78`) | **weakened** (a stated Prop, not proved; its evolution clause has no content) |
| 4 | `KerrPath` (`Root/Kerr.lean:56`) | ok, 35 conjuncts, no hypothesis |
| — | `recollapse`, `every_vacuum_approaches` (`Root/Recollapse.lean:622,651`) | ok; the hypotheses are met by `BianchiNine.exists_unequal` |
| — | `exists_gowdyFlow`, `flow_decouples` (`Root/LatticeFlow.lean:72,242`) | ok; `ħ Z > 0`, `L > 0` only; finite number of points |

## Target 3, what is wrong now

1. **The unitary evolution of the Gowdy field says nothing.** `H τ`, `φ τ`, `U τ σ` enter `IsLimit`, `Clauses` and `ClassicalLimit` only through `W τ = U 0 τ ∘ φ τ ∘ U τ 0` (`Root/Wave.lean:139`), and
   the clauses on `U` itself are `U τ τ = 1` and the composition law (`:174-175`). Nothing ties `φ τ` to `φ 0` or `U` to a Hamiltonian. Proved in Lean, `compute/sage/gravity_law/Root/verify/Frozen.lean`: for any `Q` the field `frozen Q` with
   `H τ = H 0`, `U = 1`, `φ = W` has the same `Clauses`, `IsLimit` and `ClassicalLimit` (`frozen_clauses`, `frozen_isLimit`, `frozen_classical`), and `GowdyExistence` implies the same statement with every `Q ħ` of
   this form (`gowdyExistence_frozen`; standard axioms). So the target's "with its unitary evolution" is met by the identity. `IsLimit.evolution` (`Root/Theory.lean:124`) is `IsLimit` for `w, w'` rewritten: its
   right side is `⟪state w, state w'⟫`. The dynamics that `RootII` does contain is in the time dependence of `W`. `CircleExistence` is not affected: there `U` is tied to the Euclidean evolution. `notes/Root.md` mentions the
   case `U = 1`; the docstrings do not.
2. **`Renormalised` forbids the factor that the fields need (numerical evidence in an analogue, not a proof).** `Renormalised` (`Root/Wave.lean:106-109`) asks `A ħ n v → f v` and `Z ħ n → 1` uniformly in `n`, while `Q ħ` is
   the limit `n → ∞` at fixed `ħ`. Test C: same lattice Hamiltonian at `τ = 0`, target a circle in place of the table, `f = cos u`. The variance of one point grows like `(ħ/2π) log n`, and `⟪vac, Φ(1)² vac⟫` falls like
   `n^(−ħ/2π)`. There the smeared field tends to `0` for every `ħ > 0`, so its exponential becomes `1`: `signal` fails, and the `ħ → 0` limit is `0`, not `f(z(τ,θ))`. An `A` within `ε` of `f` changes the field by at most `Lε sup|h|`.
   A factor of `A` that grows with `n` is what the analogue needs, and the clause excludes it. For the table nothing is proved either way.
3. **Decoupling.** The new clause (`Root/Wave.lean:188`) is not a formal consequence of `causal` that I could find; it says each arc is determined by the fields of its neighbourhood. That the evolution of the limit becomes that
   of independent billiards is a theorem at each finite number of points (`flow_decouples`), with a time `T0` that depends on `n`; for the continuum field it is not stated.

Repaired since the second pass: the classical limit is restricted to one copy of the table and `wavy_vacuum_in_table` meets its hypotheses; the decoupling clause is no longer the light cones restated; the lattice evolution for the Gowdy
couplings exists. No clause is `True`. No contradiction was derived in Lean from `RootII`.

## Numbers: `compute/sage/gravity_law/Root/verify/pass3.py`, `pass3.out`

`ħ = 1`, `N = 64, 1024, 16384, 262144, 4194304`: `⟪Φ²⟫` over its classical value `0.512, 0.329, 0.212, 0.136, 0.088`; fitted power `−0.15915`, `−ħ/2π = −0.15915`. `ħ = 0.5`: `0.713 … 0.295`, power `−0.07958`. `ħ = 0.1`: `0.934 … 0.783`, power `−0.01592`.

## Docstrings that say more than the Lean

- `Root/Theory.lean:17-18, 63-64, 76-77, 122-123`, `Root/Wave.lean:32-35`: a unitary evolution "that is the limit of the lattice evolutions", "they are what `U τ σ` is"; any `U` with the composition law, the identity included, will do.
- `Root/Theory.lean:289-290`, `Root/OpenInputs.lean:54-57`: "with a unitary evolution" as part of the content; see 1.
