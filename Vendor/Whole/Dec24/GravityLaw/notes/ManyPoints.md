# ManyPoints: the quantum theory of more than one point of space

Namespace `RH.GravityLaw.ManyPoints`. Main file `ManyPoints.lean` (`many_points`), axioms `Axioms/ManyPoints.lean`. In `ManyPoints/`:

| File | What it holds |
|---|---|
| `FormOperator` | the self-adjoint operator of a closed form on a Hilbert space (abstract) |
| `Eigenvalues` | eigenbasis of a compact embedding, eigenvalues in increasing order, comparison of eigenvalues of two forms (abstract) |
| `Perturbation` | a form plus `ε` times a relatively bounded one: bounds, continuity, limit (abstract) |
| `Product` | `HN N`, products of states, the product basis, tensor products of unitaries |
| `Slices` | Fubini for one point, Green's identity and the energy bounds on the tile, `d(z,w)² ≤ 2 (Im z)² + 2 (Im w)²` |
| `Geometry` | the core, the hyperbolic gradient and Laplacian at each point, Green's identity for `N` points, the form domain |
| `WaveProducts` | products of Hecke waves |
| `Coupling`, `Coupled` | the coupling, the Hamiltonian `ham T N hε`, its spectrum |
| `FreeEvolution` | the evolution of uncoupled points |
| `Moebius`, `Symmetry`, `Obstruction`, `Shift` | symmetries |
| `Lattice`, `Continuum` | correlations of the lattice theory, limits, the continuum target |

## Searched

`rg --no-ignore --hidden -i`. Over `*.lean` without the Lake packages: `BilliardBound`; `LinearPMap`, `compact resolvent`,
`Friedrichs`, `closed form`, `sesquilinear form`; `MinMax`, `minimax`, `Courant`, `Rellich`, `IsCompactOperator`; `LaxMilgram`,
`IsCoercive`; `HilbertBasis`; `hypLap` / `Lh` / `lapE` with a composition or `smul`. Over `*.lean` and over `*.md`, `*.sage`,
`*.py`, `*.tex`: `many points`, `multi-particle`, `N-point`; `tensor product ... L2/Hilbert`; `IsClosable`, `form domain`,
`relatively bounded`; `wave map`, `sigma model`; `min-max`, `Courant`. The second set was run after the Lean was written.
Matching files were listed; the ones opened are those below. The remaining matches were seen by name only, so this is not a
claim that nothing related is on disk.

## Reused

- `Vendor/Whole/Dec21/BilliardBound/`: `tile`, `W`, `H`, `Walls`, `energy_bound`, `mass_bound`, `green`, `lintegral_tile(_grad)`,
  `heckeOp`, `gen`, `uu_gen`, `ext`.
- `Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean`, `WaveCount.lean`: `HeckeWave`, `Pop_bump_linearIndependent`.
- `Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeTau.lean`: `up`, `down`, `gam_smul`, `up_S`, `jbar`.
- `WeylLaw/Waves.lean`, `WeylLaw/Upper.lean` (`card_le_upper`: finitely many waves below an energy).
- `WaveBasis.lean` (`exists_waveBasis`). It removes the hypothesis: `exists_waveSystem`.
- `Evolution/Diagonal.lean`: `flow`, `gen`, `diag`.
- The proof of `exists_eigenbasis` is that of `Vendor/Whole/Dec23/TransferOperator/KernelTrace.lean`, over `ℂ`.
- The form of the continuum target follows `Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean`.

## Targets

1. **Products of waves. Proved, no hypothesis.** `WaveSystem.lap_sum_waveF`, `waveF_wall`, `waveF_orthogonal`, `heckeAt_waveF`,
   `waveBasis` with `waveBasis_ae`. A `WaveSystem` is a basis of Hecke waves; `exists_waveSystem` gives one.
2. **Evolution of uncoupled points. Proved, no hypothesis.** `manyFlow` is defined as the tensor product of the one-point groups;
   `manyFlow_prodVec`, `manyFlow_waveBasis`, `manyFlow_add`, `continuous_manyFlow`, `manyFlow_generator`. `γ_j` is `|Im s_j|`.
3. **The coupled operator. Proved, no hypothesis**, for `ε ≥ 0`. `ham_form_closed`, `ham_lower_bound`, `ham_isSelfAdjoint`, `ham_core`,
   `ham_resolvent_compact`, `exists_ham_eigenbasis`, `lamN_continuousOn`, `lamN_tendsto_zero`, `lamN_decoupling`.
   - The form domain is the closure of the core (`C²` functions on `ℍᴺ`, zero on the walls, square-integrable with gradient and
     Laplacians) for the energy norm.
   - The coupling is unbounded (it grows at the cusp) but `∫ (∑ d²)|u|² ≤ (1/π²) ∑ ‖∇_i u‖²` (`coupOp_le`), so
     `λ_n(0) ≤ λ_n(ε) ≤ (1 + ε/π²) λ_n(0)` for every `n` and every `N` (`lamN_bounds`).
   - `ham_core` identifies the operator with `∑ −y_i²Δ_i + ε ∑ d²` on core functions for which `(∑ d²) F` is in `L²`.
4. **Symmetry. Answered; the statement depends on the space of functions.** `hamH` is the coupled operator as a differential
   expression on `C²` functions of `ℍᴺ`; `lapAt_eq_lapH` ties its Laplacians to those of `ham`.
   - The diagonal action of `W` commutes with `hamH` (`hamH_W`), and so do the diagonal Hecke operators (`hamH_heckeDiag`); these
     preserve the functions odd for the diagonal action (`heckeDiag_odd`).
   - They do not act on the state space `L²(tileᴺ)`: its functions, extended to `ℍᴺ`, are odd in each point separately, and the
     diagonal `T_3` does not preserve that (`heckeDiag_not_oddEach`, `N = 2`). So no conserved diagonal Hecke operator of `ham` on
     `HN N` is claimed.
   - `W` at one point moves the coupling (`coupling_moved`), and `T_2` at one point does not commute with the coupling even after it is
     made invariant at each point (`heckeH_not_comm`, `N = 2`). The last two examples use functions supported on orbits: they are
     statements about functions, not about classes in `L²`.
   - What commutes with `ham` on the state space is translation along the circle: `ham_translation`, `ham_perm`.
5. **Continuum. Stated; the uniform clauses proved, the target itself open.** `ContinuumExistence T`. The lattice Hamiltonian is
   `(g²/2a) ham (g⁻⁴)`, `a = L/(n+1)`; correlations are a kernel on words in Euclidean evolutions and `W`-invariant observables.
   - Proved at every number of points: `latK_axioms` (14 clauses, `KernelAxioms`) and a bound independent of it, `norm_latK_le`.
   - `KernelAxioms.of_tendsto`, `exists_limit` (all words, along a filter finer than `n → ∞`), `exists_limit_countable` (a
     subsequence, on a countable set of words): for any couplings. These limits may be trivial; nothing proved excludes it.
   - `continuumExistence_iff : ContinuumExistence T ↔ ContinuumRemaining T`.
   - **Where it stops: `ContinuumRemaining T`**: for each `L > 0` couplings `g` such that every sequence of lattices has a subsequence
     converging for all words at once, with `TimeContinuous`, `SpaceContinuous`, `TranslationInvariant`, `Isotropic`, `Interacting`,
     `Clustering`. None of these six is proved, and `ContinuumRemaining` is not known here to be true.

## Choices and corrections

- `Isotropic` was first the ratio of the connected two-point functions in time and in space. For bounded observables both tend to the
  variance, so that ratio tends to `1` whatever the speed. It now compares the falls from the value at coincident points.
- Neighbours are `finRotate N`. For `N = 1` the coupling is `0`; for `N = 2` each pair is counted twice, as in the task's formula.
- `lamAt` at a negative coupling is defined as its value at `0`; every statement about it is for `ε ≥ 0`.

## Next step

`ContinuumRemaining`, one clause at a time. `TranslationInvariant` starts from `ham_translation` and needs the lowest eigenvalue of `ham`
to be simple, which is not proved here. `TimeContinuous` needs a bound on the energy of `word`, uniform in `n`.

## Build and axioms

`check.sh Vendor.Whole.Dec24.GravityLaw.ManyPoints`: "Build completed successfully (10964 jobs)." Output of
`check.sh Vendor/Whole/Dec24/GravityLaw/Axioms/ManyPoints.lean`:

```
'RH.GravityLaw.ManyPoints.orthonormal_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.prodBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.inner_prodVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.eq_zero_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.tensorU_prodVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.tensorU_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.WaveSystem.lap_sum_waveF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.WaveSystem.waveF_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.WaveSystem.waveF_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.WaveSystem.heckeAt_waveF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.WaveSystem.waveBasis_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.WaveSystem.finite_evN' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.manyFlow_prodVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.manyFlow_waveBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.manyFlow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.manyFlow_eq_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.continuous_manyFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.manyFlow_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.op_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.mem_op_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.Spectral.le_of_form_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.Spectral.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.green_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.embN_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.coupling_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.inner_coupOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.coupOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_form_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_resolvent_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_resolvent_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_ham_eigenbasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_zero_waveBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_decoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.hypLap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lap1_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.hamH_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.hamH_heckeDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeDiag_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.coupling_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeH_not_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeDiag_not_oddEach' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_waveSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_axioms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.norm_latK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.KernelAxioms.of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_limit_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_nonconstant_obs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.continuumExistence_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.vacuum_energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.many_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```
