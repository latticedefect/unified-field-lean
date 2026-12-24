# Root: verification

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Read in full: `Root.lean`, the eight files of `Root/`, `Axioms/Root.lean`, `notes/Root.md`, `Defs.lean`. Read for the statements they use:
`ManyPoints/{Lattice,Clauses,Continuum}.lean`, parts of `Gowdy`, `Evolution`, `WaveRamanujan`, `Horizon`, and the statements of the conjuncts of `RootI` and `KerrPath`, except `HeckeWave.half` and the
data behind `oddTraceData`. The proofs of the other modules were not read; their own `*.verify.md` were used for them.

## Compile, constructs, axioms

- `check.sh Vendor.Whole.Dec24.GravityLaw.Root`: `Build completed successfully (16871 jobs).` (replayed from the build record).
- `check.sh …/Axioms/Root.lean`: 23 lines, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`, `opaque`: only the `#print axioms` lines.

## Targets

| # | Lean | Verdict |
|---|---|---|
| 1 | `RootI` (`Root/Path.lean:61`) | ok |
| 1b | `rootI_conditional` (`Root/OpenInputs.lean:73`) | conditional, as the target asks, on seven Props |
| 2 | `OpenInputs` (`Root/OpenInputs.lean:37`) | ok; `DedekindFactor` is left out, with the reason given |
| 3 | `RootII` (`Root/Theory.lean:69`) | **weakened** (a stated Prop, not proved) |
| 4 | `KerrPath` (`Root/Kerr.lean:52`), `horizon_radius` (`:26`) | ok |

**1.** 40 conjuncts, each `type_of%` of a theorem without a named Prop. Not a chain: `evolution_complete` and `wheelerDeWitt_evolution` each say "there is a family", and no conjunct says it is the same one.
That every solution with the wall condition is made of Hecke waves is not a conjunct: `exists_wdw_solutions` gives solutions, `exists_waveBasis` completeness in `L²`, `separation` the products.
For eigenfunctions with `IsTableFn` it follows on paper from the first conjunct of `wave_spectral_theorem`.

**3.** What the target asks and `RootII` does not say:

1. The two parts are about different theories. `CircleExistence` (`Theory.lean:50`) has the Hilbert space with a unitary group, its own `g`, `A`, and no classical limit. `GowdyExistence` (`:60`) has the
   classical limit and no unitary evolution of the limit. No clause joins them, so no one theory in `RootII` has both. The omission in the second part is disclosed (`Theory.lean:24-27`).
   The reason given holds for the free field and the field as written: my run gives `∑ (r_k−1)²` = 26.2, 291, 2948 for `k ≤ 10, 100, 1000`. For the same field multiplied by `e^(−τ/2)` the sum settles:
   0.032091, 0.032252, 0.032252. So the obstruction found is to the unscaled field, and this test does not exclude a clause with a rescaling. Nothing is shown for the interacting field.
2. The classical limit is that of the field equations for `(P, Q)` only. Module `Gowdy`'s vacuum equations are `FieldEquations ∧ LambdaEquations` (`Gowdy/Ricci.lean:47,51,182`). `λ` and its equations do not occur in
   `RootII`, nor does their consequence for a metric periodic in `θ`, `∮ (P_θ P_τ + e^{2P} Q_θ Q_τ) dθ = 0`. The title "the whole metric" is `P` and `Q`.
3. The classical limit covers solutions while their point is in the open table (`Wave.lean:174`), so none that meets a wall.
4. Decoupling is not a clause; it is derived (`Clauses.decoupling`, `Theory.lean:124`) as commutation outside the light cones. That the limit theory tends to independent billiards is not stated; `gowdy_decouples` says it at
   each number of points for the eigenvalues with the couplings `gCl`, which `RootII` does not require at `ħ > 0`.
5. At `ħ > 0` the couplings `g ħ n`, `c ħ n` and the insertions `A` are free as `n → ∞`; `BareGowdy` (`Wave.lean:87`) fixes only the limit `ħ → 0` at each `n`. The field number `v` is tied to `f v` only through
   `ClassicalLimit`. `GowdyField.Clauses` has no clause like `Interacting` or `Clustering`.

No clause is `True`; `WaveSystem ℕ` is inhabited (`ManyPoints/Continuum.lean`, `exists_waveSystem`), and `ClassicalLimit` speaks of solutions that exist (`exists_wavy_in_table`). I found no contradiction among the clauses, and no model of them.

**4.** The conjuncts are about `kerrBL`, `kerrIn` and the operators of `Defs.lean`. The Planck law is for `packet`, with no conjunct saying that packets solve the wave equation of `kerrBL`. `temperature_right`, `temperature_left` give `β²` inside a family.

## Numbers

`scratch/Root/verify/check.py`, `check.out` (quick test, 30 digits): `g^{rr} = Δ/Σ` in ingoing Kerr at five points; the kinetic and gradient coefficients of `gowdy_rate`, `gowdy_eps` against the lattice of
`½∫(π² + e^(−2τ) z_θ²)` at two; `f'' + e^(−2τ) f = 0` for the mode of `exists_wavy_in_table` at three. All agree. The sign of `IsLatticeFlow.schrodinger` is that of `i ∂ₜ x = H x` (by hand).

## Docstrings that say more than the Lean

- `Root/Theory.lean:19` names `RootII.continuum`; no such declaration exists (`CircleExistence.continuum`, `RootII.gowdy` do).
- `Root/Theory.lean:6`, `:67`: "the whole metric": see 3.2.
- `Root.lean:6`: "quantum gravity from Einstein's equations"; `Root/Path.lean:20`, `:32`: "derived from the vacuum equations". The choice of the DeWitt wave operator, with the walls as a boundary condition, is not derived; the note says so for the operator, the docstrings do not.
- `Root/Path.lean:43`: "inside the table"; the statement is `dewitt < 0`, inside the light cone.
- `Root/Path.lean:54-55`: one evolution with all the properties; the Lean has two existence statements.
- `Root/Kerr.lean:14`: "every quantity of the record's hole is a consequence of the metric"; the conjuncts treat those listed.
- `Root/Kerr.lean:48`: "the outgoing modes … have the mean number"; the statement is a limit of packets.
- `Root.lean:11-12`: "the list of all the statements the folder leaves open"; `DedekindFactor` is not in it (`Root/OpenInputs.lean:12-14` says so).
