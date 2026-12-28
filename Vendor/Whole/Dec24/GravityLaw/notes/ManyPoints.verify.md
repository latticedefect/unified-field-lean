# ManyPoints: verification, third pass

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Outputs: `compute/sage/gravity_law/ManyPoints/verify/` (`build3.out`, `axioms3.out`, `pass3.py`, `pass3.out`). The second pass is kept
below; its paper argument is about definitions that are no longer in the module.

**Build.** `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.ManyPoints`: "Build completed successfully (10979 jobs).", exit 0. `scripts/lean_queue.sh .../Axioms/ManyPoints.lean`: 144 lines, all
`[propext, Classical.choice, Quot.sound]`, exit 0. **Forbidden constructs**: none.

| Target | Verdict | Where |
|---|---|---|
| 1 products of waves | ok | `ManyPoints/WaveProducts.lean:121,129,141,151,153,159`; `Continuum.lean`, `exists_waveSystem` |
| 2 uncoupled evolution | ok | `ManyPoints/FreeEvolution.lean` |
| 3 coupled operator | ok, for `ε ≥ 0` | `ManyPoints/Coupled.lean:128,133,171,259,320,349,363,372,379,385,390` |
| 4 symmetry | ok | `ManyPoints/StateSymmetry.lean:102,114,127`, `heckeOne_not_commutes`, `ManyPoints/HeckeZero.lean:143,257,263` |
| 5a clauses uniform in `N` | **weakened**: continuity in time is missing | `ManyPoints/Compactness.lean:41,380` |
| 5b the clause list | ok; the contradiction of the second pass is gone | `ManyPoints/Continuum.lean`, `ContinuumExistence`; `ManyPoints/FreeSpeed.lean:372` |
| 5c existence of the theory (not asked by the target) | conditional on `ContinuumCore T` | `ManyPoints/Compactness.lean:380,386` |

## 5a. `UniformTime` is a hypothesis, and the finite theories give it (paper argument, not in Lean)

Since 2026-12-28 this argument is in Lean: `Vendor/Whole/Dec28/CircleTime/WordEnergy.lean`, `uniformTime_of_normalised`, for insertions of class `C¹` on the table with `g_n · slope ≤ C`.

`Compactness.lean:41` defines `UniformTime`, `:380` puts it into the open Prop `ContinuumCore`. For `C²` insertions with `g_n ‖∇A_{n,v}‖ ≤ G_v` at every `n` (hyperbolic gradient; and
second derivatives bounded at each `n`, so that the form domain is kept) it follows from the finite theories:

1. `H_n = scaleL · (ham − λ_0) ≥ 0`, `E(x) = ⟪x, H_n x⟫` on the form domain. For `Φ = smear L A n v h`, `|∇(e^{iΦ}x)|² = |∇x|² + |x|²|∇Φ|² + (term odd in Φ)`, and the coupling commutes
   with `e^{iΦ}`. So `E(e^{iΦ}x) + E(e^{−iΦ}x) = 2E(x) + 2 (g²/2a) ∫ |∇Φ|² |x|²`, and both terms on the left are `≥ 0`.
2. `|∇Φ|² = ∑_i a² h(x_i)² |∇A(z_i)|² ≤ (n+1) a² ‖h‖² ‖∇A‖²`, `a = L/(n+1)`. So `(g²/2a)|∇Φ|² ≤ L ‖h‖² G_v²/2`, with no `n` in it.
3. The vacuum has `E = 0`, `heat` does not raise `E`, each `weyl` letter gives `E ↦ ≤ 2E + L‖h‖²G_v²`. So `E(word w) ≤ C_w` for every `n`.
4. `|⟪w, (e^{−tH} − 1) w⟫| ≤ t E(w) ≤ t C_w`: this is `UniformTime`, hence `TimeContinuous` for every limit.

`pass3.out` C computes `E` on a toy target (an interval with Dirichlet walls) for `N = 1, 2, 3`: `1.05, 1.04, 0.99` for one exponential, `1.32, 1.07, 0.99` for two, against the bounds
`4.5` and `2E + 9`. With `uniformField_of_bounded` this gives, for insertions bounded with their gradients and bounded `g`, convergence of all words along a subsequence and limits with
`KernelAxioms`, `TimeContinuous`, `FieldContinuous`, `TranslationInvariant`, with no open Prop. The module states none of this; `notes/ManyPoints.md:143` lists the energy bound as the next step.

## 5b. What the clauses say
- `clauses_consistent` was read with its proof: a massless free field; `comm_exponent` was checked numerically with sign and factor (`pass3.out` B, 10 digits).
- `Interacting` (`Clauses.lean:208`) only refuses finitely many free fields. On paper, a sum of free fields with infinitely many algebraically independent masses `m_j ≥ 1` and summable weights has every other
  clause and `Interacting`, because the energies of finitely many fields lie in a field of finite transcendence degree. So the full list is consistent, and `Interacting` does not mean
  interaction. (`pass3.out` D: its commutator vanishes inside the distance.)
- `uniformField_of_bounded` cannot serve `ContinuumCore` for all the fields: with `TimeContinuous`, `TranslationInvariant` and the first half of `SpeedOne`, a field with uniformly bounded insertions has
  `H Φ(h)Ω = 0` (argument of the second pass, applied to `Φ(h)Ω = ∑ ĥ(k) e_k`, `∑ ‖e_k‖² < ∞`); `Clustering` makes `Φ(h)Ω` a multiple of `Ω`; then it commutes with everything in the vacuum. The second half of
  `SpeedOne` needs two insertions with unbounded norms. Paper argument. Since 2026-12-28 in Lean for insertions of slope at most `C/g_n` with `g_n ≥ c > 0`, bounded or not:
  `Vendor/Whole/Dec28/CircleTime/SlopeRefused.lean`, `refused_along`, `not_coreAt_of_slope`.

## Docstrings that say more than the Lean
- `FreeSpeed.lean:13-14`: "the clause `Interacting` separates the wave map from the free one": nothing about the wave map is proved.
- `Continuum.lean:265-266`: "signals travel with speed one and no slower": `SpeedOne` (`Clauses.lean:126`) is only the vacuum expectation of one commutator, not the commutator in every state.

## Other
- `Vendor.lean` does not import the module, so the library build from that root does not name it.

---

# ManyPoints: verification, second pass

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Outputs: `compute/sage/gravity_law/ManyPoints/verify/` (`build2.out`, `axioms2.out`, `triviality.py`, `triviality.out`;
`build.out`, `axioms.out`, `numeric.*` are from the first pass). Definitions, statements and the proofs of `Clauses`, `Continuum`, `Lattice`, `Vacuum`, `Coupled`, `Coupling`,
`Geometry`, `HeckeState`, `StateSymmetry`, `Obstruction`, `Shift`, `WaveProducts`, `FreeEvolution` were read. For the other files the statements were read, not the proofs.

**Build.** `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.ManyPoints`: "Build completed successfully (10974 jobs).", exit 0.
`scripts/lean_queue.sh .../Axioms/ManyPoints.lean`: 108 lines, all `[propext, Classical.choice, Quot.sound]`, exit 0.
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
