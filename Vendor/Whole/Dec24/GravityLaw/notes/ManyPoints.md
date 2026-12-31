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
| `Moebius`, `Symmetry`, `Shift` | symmetries of the differential expression on `ℍᴺ`; translation of the circle |
| `Bumps` | `C²` functions with compact support in the open table are in the core |
| `HeckeState`, `StateSymmetry`, `Obstruction` | `W` and the Hecke operators on the state space `L²(tileᴺ)`, and which commute with `ham` |
| `GreenTwo`, `Modulus` | Green's identity for two functions; the modulus of a state does not have more energy |
| `MinPrinciple`, `GroundOne`, `GroundState` | the strong minimum principle on the table; the state of lowest energy is unique |
| `Lattice`, `Vacuum` | correlations of the lattice theory; independence of the vacuum chosen, lattice translation, decay at the rate of the gap |
| `Clauses`, `Continuum` | the clauses of the continuum theory; limits; the continuum target |
| `HeckeZero` | the diagonal Hecke operators at zero coupling |
| `FreeFourier`, `FreeModel`, `FreeSpeed` | a free field with every clause of the target except `Interacting`: the clauses do not contradict each other |
| `Compactness` | two uniform bounds give convergence of all correlations, continuity and rotation invariance |

## Searched

`rg --no-ignore --hidden -i`. Over `*.lean` without the Lake packages: `BilliardBound`; `LinearPMap`, `compact resolvent`,
`Friedrichs`, `closed form`, `sesquilinear form`; `MinMax`, `minimax`, `Courant`, `Rellich`, `IsCompactOperator`; `LaxMilgram`,
`IsCoercive`; `HilbertBasis`; `hypLap` / `Lh` / `lapE` with a composition or `smul`. Over `*.lean` and over `*.md`, `*.sage`,
`*.py`, `*.tex`: `many points`, `multi-particle`, `N-point`; `tensor product ... L2/Hilbert`; `IsClosable`, `form domain`,
`relatively bounded`; `wave map`, `sigma model`; `min-max`, `Courant`. The second set was run after the Lean was written.
Matching files were listed; the ones opened are those below. The remaining matches were seen by name only, so this is not a
claim that nothing related is on disk.

For the second pass, over `*.lean` in the whole folder with `--no-ignore --hidden` and the Lake packages included:
`superharmonic|subharmonic|maximum principle|min_principle|ground state|Perron|Beurling.Deny|positivity.improving|positivity.preserving|Faris|lowest eigenvalue`.
Opened by their matching lines: `Vendor/Whole/Nov12/GroundStateDoor.lean`, `intake/raw/ym_gap_wick_2026-12-14/YMGap/CubeVacuum.lean`
(Perron–Frobenius for finite real matrices), `Gowdy/Bounds.lean` (a maximum principle for the Gowdy equations),
`SelbergZerosFull.lean` (Perron's formula). None was used. Only the first 80 matching files were listed, the others among them were seen
by name only, and this second pass did not cover `*.md`, `*.sage`, `*.py`, `*.tex`: it is not a claim that nothing related is on disk. A search for a Hecke operator
on `L²` (`Vendor`, `Ports`, `intake`, `Theorems`, `Definitions`) led to `BilliardBound/HeckeOperator.lean`, which is used.

Third pass, over `*.lean` in the whole folder with `--no-ignore --hidden`, Lake packages excluded from the list:
`weyl operator|exponential vector|fock space|coherent state|canonical commutation|weyl relation|free field|gaussian field|klein.?gordon`
and `posSemidef.*exp|hadamard.*PosSemidef|schur product`. Opened: `Bogoliubov/Fock.lean` (an algebraic Fock space of polynomials, no
exponentials of fields), `Evolution/KleinGordon.lean` (the Klein–Gordon form of the one-point theory), the head of
`.lake/ym_gap/YM/TraceExtension/Wick/Refute.lean`; `Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean` was read again. None is a Weyl
system on the circle; the kernel is written with Mathlib's `posSemidef_gram`, `PosSemidef.hadamard`, `fourierBasis`. The other
matches (the oscillator files of `Ports/GrhCompact/Lib/Weil/Fock` among them) were seen by name only.

## Reused

- `BilliardBound/HeckeOperator.lean` (`Hop`, `E_Hop`), `HeckeCount.lean` (`lintegral_comp_le`), `HeckeCoset.lean` (`rgen`,
  `heckeOp_eq_sum`), `Green.lean` (the slices; its proof is followed for two functions), `Operator.lean` (`odd_walls`).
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
   - `ham_core`: on every function of the core the operator is `∑ −y_i²Δ_i + ε ∑ d²`. The earlier hypothesis that `(∑ d²) F` is in `L²` is
     now proved (`memLp_coupling_core`, from `d(z, w)² ≤ 8 (Im z + Im w)` on the table).
4. **Symmetry. Proved, no hypothesis, on the state space `HN N = L²(tileᴺ)`** (`many_points_symmetry`). `Commutes T N hε S` says that `S`
   maps the domain of `ham` to itself and commutes with it.
   - `W`, diagonal action: commutes at every coupling (`diagW_commutes`); on extensions of states it is multiplication by `χ(g)^N`.
   - `T_p` at one point (`heckeOne`, equal to the tree's `Hop p` on one factor): commutes at `ε = 0` (`heckeOne_commutes_zero`) and, for `N = 1`,
     at every `ε` (`heckeOne_commutes_one`). For `N ≥ 2`, every prime `p` and every `ε > 0` it does not (`heckeOne_not_commutes`).
   - The diagonal `T_p` restricted to the table (`heckeAll`): for `N ≥ 2` and every prime it commutes at no coupling `ε ≥ 0`
     (`heckeAll_never_commutes`; zero coupling: `heckeAll_not_commutes_zero`). For `N = 1` it is `T_p` and commutes at every coupling
     (`heckeAll_commutes_one`).
   - The diagonal `T_3` of the extension of a state need not be the extension of any state, almost everywhere (`heckeDiag_not_state`).
   - `hamH_W`, `hamH_heckeDiag` are kept: they are about the differential expression on `C²` functions of `ℍᴺ` with the unfolded distance.
   - `ham_translation`, `ham_perm`: translation along the circle commutes with `ham`.
5. **Continuum. The target was corrected: the clause list of the earlier passes contradicted itself.**
   - Proved at every number of points, for every choice of couplings and insertions: `latK_axioms` (13 clauses, the bound `|K| ≤ 1` among
     them); the correlations do not depend on the vacuum chosen (`latK_vacuum`, `heat_unique`); lattice translation (`latK_translation_int`);
     decay at the rate of the gap (`latK_clustering`); `lat_time_continuous`, `lat_field_continuous`, `lat_clustering`, `exists_realTime`.
   - Limits: `exists_limit`, `exists_limit_countable`, `exists_limit_translation` (they may be trivial; nothing proved excludes it).
   - The clauses are consistent: `clauses_consistent` gives, on every circle, a kernel with all of `KernelAxioms` and `TimeContinuous`,
     `FieldContinuous`, `TranslationInvariant`, `SpeedOne`, `Clustering`. It is a free field, and `freeK_free` says that `Interacting` refuses it.
   - Under two bounds uniform in the number of points, `UniformTime` and `UniformField`, a subsequence converges for **all** words
     (`exists_subseq_converges`) and every limit is continuous in time and in the test functions and invariant under **every** rotation
     (`limit_time`, `limit_field`, `limit_translation`). `uniformField_of_bounded`: bounded insertions give the second bound.
     `limit_clustering`: if `scaleL · (λ_1 − λ_0) ≥ γ > 0` at every `n`, limits have `Clustering`, at the rate `γ`.
   - `continuumExistence_iff : ContinuumExistence T ↔ ContinuumRemaining T`; `continuumExistence_of_core : ContinuumCore T → ContinuumExistence T`.
   - **Where it stops: `ContinuumCore T`** (`Compactness.lean`): for each `L > 0`, couplings `g n > 0` and insertions `A n v` with
     `UniformTime` and `UniformField` such that every limit along a sequence of lattices satisfies `SpeedOne`, `Interacting` and `Clustering`.
     It is sufficient; that it is necessary is not claimed. **Proved 2026-12-30**, for every `T`: `RH.GravityLaw.FreeString.continuumCore` (`Vendor/Whole/Dec30/FreeString/`).

## Repairs of this pass

| Defect | Repair |
|---|---|
| the clauses contradict each other (paper proof in `ManyPoints.verify.md`) | the fields changed. `Letter.field x f`, a bounded function at a sharp point, is replaced by `Letter.weyl v h = e^{iΦ_v(h)}`, `Φ_v(h) = ∑_i a h(x_i) A_{n,v}(z_i)`, with `h` a smooth test function on the circle and an insertion `A n v` that may depend on the number of points, as `insertion N p v` does in `ChallengeSpec.lean`. The exponentials are unitary whatever the size of the insertion, so the uniform bound is kept while the fields may be rescaled |
| `continuumExistence_iff` between two false statements | the same theorem for the corrected target; `clauses_consistent` shows the clauses other than `Interacting` hold together |
| `SpeedOne` for sharp fields | for the commutator of two exponentials of smeared fields and the distance of the supports; `SpeedOne.rescale` still fixes the speed |
| `SpaceContinuous` | replaced by `FieldContinuous` (`e^{iΦ_v(h)} → 1` as finitely many derivatives of `h` tend to `0`) |
| `FreeTwoPoint` was about sharp fields | `FreeSpectrum`: the energies in all correlations are those of finitely many free fields, massless ones valued in a flat torus included |
| `speed.py` tested a field of infinite norm | rewritten for smeared fields: the norm converges with the cut-off, the commutator vanishes inside the distance at speed one (`speed.out`) |
| docstring of `hamH_heckeDiag` | says it is about the differential expression and not about `ham` |
| diagonal `T_p` at `ε = 0` undecided | `heckeAll_not_commutes_zero` |
| docstrings of `Clauses`, `Continuum`, `Lattice` | rewritten |

The contradiction of the old list is a paper argument of the checker and is not formalised in Lean; the old definitions are gone.

How `heckeAll_not_commutes_zero` goes: an operator that commutes takes a product of waves to a finite combination of products, which vanishes
when one point is on a wall. So `∑_k ψ(α_k w) ∏_j ψ_{J j}(α_k z_j) = 0` for `w` on the unit circle and all products, hence for all states of the
other points; a state supported above height `4` isolates the term `ψ(p w)`, and the lowest wave has no zero in the table.

How `clauses_consistent` goes: the massless field through its derivative, one-quantum states `i √|k| ĥ(k)`, words applied to the vacuum are
numbers times exponential vectors. The commutator is governed by `∫ h(x)(f'(x − τ) − f'(x + τ)) dx` (`comm_exponent`).

## Choices and corrections

- `SpeedOne` is about vacuum expectations of the commutator, not the commutator as an operator.
- `Interacting` is the negation of `FreeSpectrum`. That every function of free fields has correlations of the form `FreeSpectrum` is the
  reason for the definition and is not a theorem here; `freeK_free` proves it for one free field. No kernel with `Interacting` and the other
  clauses together is constructed in Lean.
- The insertions are free: any sequence of bounded `W`-invariant functions of the value at one point. The Hamiltonian is always `ham`.
- Neighbours are `finRotate N`. For `N = 1` the coupling is `0`; for `N = 2` each pair is counted twice, as in the task's formula.
- `lamAt` at a negative coupling is defined as its value at `0`; every statement about it is for `ε ≥ 0`.

## Next step

`ContinuumCore`: `UniformTime` asks for a bound on the energy of `word`, uniform in `n` (proved 2026-12-28 for insertions of slope at most `C/g_n`: `Vendor/Whole/Dec28/CircleTime/`); by `limit_clustering`, `Clustering` follows from a lower
bound, uniform in `n`, of `scaleL · (λ_1 − λ_0)`, which `lamN_gap` gives as positive at each `n`; then `SpeedOne` and `Interacting` for the limits.
`Vendor.lean` does not list this module; it is not one of this module's files.

## Build and axioms

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.ManyPoints`: "Build completed successfully (10979 jobs)." Output of
`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/ManyPoints.lean` (144 lines):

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
'RH.GravityLaw.ManyPoints.memLp_coupling_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ham_bump' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_bump' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.extN_oddEach' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.extN_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeOne_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeOne_prodVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeOne_waveBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.commutes_iff_res' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.diagW_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeOne_commutes_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeOne_commutes_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.not_commutes_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeOne_not_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_not_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeDiag_not_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.green_two_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.mem_form_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.abs_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.conj_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.zero_on_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.isGround_iff_ham' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lowest_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ground_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.res_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.res_comm_ind' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.cross_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ground_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.ground_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lamN_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heat_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.vac_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_clusters' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_time_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.RealTime.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.SpeedOne.rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.Interacting.moves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lat_time_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lat_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_realTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_translation_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_limit_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.many_points_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.many_points_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.smear_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.latK_field_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.limit_field_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.lat_field_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.VacCommute.rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.fc_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.bump_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exp_gram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_axioms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_realTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.comm_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.comm_apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_speed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.freeK_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.clauses_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_waveBasis_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_not_commutes_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_never_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.heckeAll_commutes_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.many_points_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.uniformField_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_countable_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.word_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.exists_subseq_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.limit_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.limit_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.limit_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.continuumExistence_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ManyPoints.limit_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
```
