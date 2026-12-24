# ManyPoints: verification, second pass

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Outputs: `scratch/ManyPoints/verify/` (`build2.out`, `axioms2.out`, `triviality.py`, `triviality.out`;
`build.out`, `axioms.out`, `numeric.*` are from the first pass). Definitions, statements and the proofs of `Clauses`, `Continuum`, `Lattice`, `Vacuum`, `Coupled`, `Coupling`,
`Geometry`, `HeckeState`, `StateSymmetry`, `Obstruction`, `Shift`, `WaveProducts`, `FreeEvolution` were read. For the other files the statements were read, not the proofs.

**Build.** `check.sh Vendor.Whole.Dec24.GravityLaw.ManyPoints`: "Build completed successfully (10974 jobs).", exit 0.
`check.sh .../Axioms/ManyPoints.lean`: 108 lines, all `[propext, Classical.choice, Quot.sound]`, exit 0.
**Forbidden constructs** (`sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`): none.

| Target | Verdict | Where |
|---|---|---|
| 1 products of waves | ok | `ManyPoints/WaveProducts.lean:121,129,141,153,159`; hypothesis removed by `Continuum.lean:39` |
| 2 uncoupled evolution | ok | `ManyPoints/FreeEvolution.lean:48,51,61,102,114,120` |
| 3 coupled operator | ok, for `ε ≥ 0` | `ManyPoints/Coupled.lean:128,133,171,259,320,349,363,372,379,385,390`; simple lowest eigenvalue `GroundState.lean:550` |
| 4 symmetry | ok | `ManyPoints/StateSymmetry.lean:102,114,127,487,614`, `ManyPoints.lean:66` |
| 5a uniform clauses | ok | `ManyPoints/Lattice.lean:233,270`, `Continuum.lean:51,96,112,165` |
| 5b the continuum theory | **vacuous: the stated Prop is false** | `ManyPoints/Continuum.lean:226,239,243`, `Clauses.lean:101` |

The defects of the first pass in targets 3 and 4 are repaired: `ham_core` has no extra hypothesis, and target 4 is decided for `ham` on `L²(tileᴺ)`.

## Target 5: `ContinuumExistence T` and `ContinuumRemaining T` are false for every `T`

`continuumExistence_iff` is an equivalence of two false statements. The argument below is on paper; it is not in Lean.

Claim: for `L > 0` no kernel `K` satisfies `KernelAxioms L K`, `TimeContinuous K`, `SpaceContinuous K`, `TranslationInvariant K` and `SpeedOne L K`.
`ContinuumRemaining T` at `L = 1`, `p = id` gives one (`KernelAxioms` by `KernelAxioms.of_tendsto`).

1. `K` is the Gram kernel of a Hilbert space. The evolution is symmetric, a semigroup, bounded on each word, hence a contraction (`‖T_t x‖² ≤ ‖x‖ ‖T_{2t} x‖`, iterated), and
   strongly continuous at `0` by `TimeContinuous`. So `T_t = e^{−tH}`, `H ≥ 0`. By `RealTime.unique` the `Φ` of `SpeedOne` is `Φ(iτ) = ⟪v_x, e^{−iτH} v_y⟫`.
2. Fix `f`, `v_x = [field x f]`. `‖v_x‖ = ‖v‖` and `ω(τ) = ‖(e^{−iτH} − 1) v_x‖` do not depend on `x`, and `ω(τ) → 0`. `SpaceContinuous` (with `w' = []`) makes
   `⟪v_0, T_t v_x⟫` continuous in `x`; `T_t v_x → v_x` uniformly in `x`; so `x ↦ v_x` is norm-continuous.
3. `⟪v_x, v_y⟫` is real (`field_symmetric`, `field_commute`, `hermitian`), so `|Im ⟪v_x, e^{−iτH} v_y⟫| ≤ ‖v‖ ω(τ)`. By the first half of `SpeedOne` it is `0` for `|τ| < |x − y|`.
4. `u = ∫_0^δ v_x dx`, `δ < L/2`, `μ` its spectral measure for `H`. Then `S(τ) = ∫ sin(Eτ) dμ = −∬ Im ⟪v_x, e^{−iτH} v_y⟫`, over pairs with `|x − y| ≤ |τ|`, an area at most
   `2δ|τ|`. So `|S(τ)| ≤ 2δ|τ| ‖v‖ ω(τ)` and `S(τ)/τ → 0`.
5. `1 − e^{−tE} = (2/π) ∫_0^∞ sin(Eτ) t²/(τ(τ² + t²)) dτ` (checked in `triviality.out`). So `(1/t) ∫ (1 − e^{−tE}) dμ = (2/π) ∫_0^∞ (S(τ)/τ) t/(τ² + t²) dτ → 0`
   as `t → 0`. The left side increases to `∫ E dμ`. So `∫ E dμ = 0` and `H u = 0`.
6. `u/δ → v_0` and `ker H` is closed, so `H v_x = 0` for every `x` and `f`. Then `Φ(iτ) = ⟪v_x, v_y⟫` is real for every pair of observables, and the second half of `SpeedOne`
   (some `Im Φ(iτ) ≠ 0`) fails.

`Interacting` fails too: `connTwo K f t 0` does not depend on `t`, against `Interacting.moves` (`Clauses.lean:170`).

The reason is that `Letter.field x f` (`Lattice.lean`) is a bounded operator at a sharp point of space with no smearing and no renormalisation. A local bounded field at a point is
trivial. `triviality.out` shows this for mode weights `p^{−1−α}` at speed `1`: at `α = 0` the commutator vanishes inside the distance and the norm grows with the cut-off (`7.49` to
`13.48`); at `α = 1/4, 1/2` the norm settles and the commutator inside the distance is not `0` (`0.095`, `0.176`). `speed.py` tests the case `α = 0`, whose vectors have infinite norm
at a point, so it is not a field of the kind `Obs` allows. The model, `Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean`, smears its correlations with test functions (`tensorTest`).

A repair has to change the fields (smeared in space, or in space and time, or rescaled with `n`), not only the clauses.

## Target 4, what is not decided
Nothing is proved about the diagonal `T_p` on the state space (`heckeAll`) at `ε = 0` for `N ≥ 2`. The target is about the coupled operator, so this does not change the verdict.
On states the diagonal action of `W` is multiplication by `χ(g)^N` (`StateSymmetry.lean:102`), so its commutation carries no further information.

## Docstrings that say more than the Lean
- `Continuum.lean:17-21,234-238` and `Clauses.lean:21`: `ContinuumExistence` is presented as the continuum theory; the clauses contradict each other.
- `Continuum.lean:19`: "not proved here" leaves open that it could be; it is false.
- `Symmetry.lean:163`: "commute with the coupled operator" is about the differential expression `hamH` on `ℍᴺ`; for `ham` it is false (`heckeAll_not_commutes`). The header says so, the
  theorem's own docstring does not.
