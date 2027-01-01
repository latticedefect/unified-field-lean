# Thesis chapter 11 (quantum mechanics from the Brandt matrix): the physics in its mathematics

Source: `latticedefect/new-physics`, `thesis_final/11_qm_brandt_arithmetic/chapter.md` (3,561 lines, blob `80db8f80`), read whole
2026-12-30. Each section gives the chapter's mathematics with what it means physically, then what the tree has proved about it,
then what is still only a reading. Lean names are evidence and come last in each section. The tree was searched twice with
`lean_tree_search` and `lean_local_search`, by formula and by physical name; every file cited was opened. "Not found" means not
found by those searches.

**The object.** At the prime 167 there are 15 supersingular elliptic curves over `𝔽̄₁₆₇`: these are the cells. A 2-isogeny is a
flip from one cell to another, and every cell has exactly `q + 1 = 3` of them. `B = B₂(167)` counts the flips: `B_ij` is the
number from `i` to `j`. Physically it is a particle hopping on 15 sites with three exits from each. Frobenius `j ↦ j¹⁶⁷` permutes
the cells. It fixes 11 of them and swaps two pairs, `(a, a′)` and `(b, b′)`.

---

## 11.1 The flip is the Hamiltonian

**The energy.** `L = 3I − B` is the graph Laplacian. The energy of a state is how much it differs from its neighbours, so the
constant state has energy zero. The chapter calls the constant state the photon, protected by the Ward identity `B𝟙 = 3·𝟙`, which
says every cell has three exits.

**Why probability is conserved.** `B` is not symmetric, because two cells (the curves with `j = 1728` and `j = 0`) have extra
automorphisms and count with weights 2 and 3. Weighted by those masses it is symmetric: `BᵀG = GB`. That is detailed balance:
the mass-weighted flow from `i` to `j` equals the flow from `j` to `i`. Detailed balance makes `e^{−iLt}` unitary in the mass
metric, so total probability is conserved. No spectral bound is needed for this.

**What a mode is.** Write each eigenvalue as `λ = 2^s + 2^{1−s}`. On the infinite 3-regular tree, which the graph covers, the
eigenfunction falls off with distance `d` like `2^{−sd}` and `2^{−(1−s)d}`. The sphere of radius `d` holds `~2^d` points, so the
mass on a sphere goes like `2^{(1 − 2 Re s) d}`:
- `Re s = ½`: the mass per sphere stays the same. The mode is a travelling wave (the principal series).
- Real `s ≠ ½`: the mass per sphere grows with distance. The mode lies outside the band, an exceptional eigenvalue (the
  complementary series).
- `s = 0, 1`: the constant state.

Deligne's bound puts all 14 non-constant modes on `Re s = ½`. Physically, nothing is bound below the band except the vacuum.

**Mass and momentum.** On `Re s = ½`, with `s = ½ + it`,
`3 − λ = (√2 − 1)² + 2√2 (1 − cos(t log 2))`.
That is a lattice dispersion relation: a rest energy `(√2 − 1)²` plus a kinetic term in the momentum `t log 2`. The mass gap is
the bottom of the band, `(√q − 1)²`.

**A black hole.** `λ(s)` is also the temperature of the Schwarzschild black hole in AdS₅: `2πRT = 2ρ + 1/ρ` with `ρ = r₊/R = 2^{s−1}`.
The Hecke quadratic `1 − λt + 2t² = 0` is the horizon equation, and its two roots are the large and the small hole at the same
temperature.
- The travelling waves (`Re s = ½`) are temperatures below the coldest black hole. The horizons are complex, so no hole forms.
- The Ramanujan edge `2√2` is that lowest temperature.
- The photon `λ = 3` is the Hawking–Page point.
- `s > 1`, above Hawking–Page, is where the chapter puts the muon and the tau.

**Proved in the tree.**
- The black-hole dictionary holds in every dimension, as a theorem. In `AdS_{d+1}`, with `q = d/(d − 2)`:
  - the horizon equation is the Hecke factor;
  - `s ↔ 1 − s` swaps the small and the large hole;
  - the coldest hole sits at the Ramanujan edge `2√q`;
  - Hawking–Page is the photon `q + 1`;
  - the window between the two temperatures is the gap floor `(√q − 1)²`;
  - `q` is a whole number only for AdS₅ (`q = 2`) and AdS₄ (`q = 3`).

  The chapter calls this an identification; it is proved. (`RH.HorizonHecke`, `Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean`:
  `horizon_is_hecke_factor`, `hecke_exchange`, `hecke_min`, `hecke_one`, `window_eq_gap_floor`, `degree_int`.)
- `Re s = ½` is a statement about light cones. In the coordinates `u = p^{s−½}`, `v = p^{½−s}`, shifting `Re s` is a Lorentz
  boost. `Re s = ½` holds exactly when the eigenvalue is real with `λ² ≤ 4p`: the rest frame, inside the light cone.
  (`Vendor/Whole/Nov16/LightCone.lean`: `re_half_iff_confined`, `rest_frame`.)
- The vacuum is a boost, `q + 1 = 2√q cosh η` with `η = ½ log q`. A matter mode is a rotation, `λ = 2√q cos θ`. The gap is the lag
  between them, `2√q (cosh η − cos θ) ≥ (√q − 1)²`. (`RH.BoostRotation`: `vacuum_eq`, `angle_of_ramanujan`, `gap_eq`, `gap_ge`.)
- The dispersion relation, for every `q`. (`RH.Physics.dispersion`, `Vendor/Whole/Dec29/RHPhysics/RHPhysics.lean`.)
- The conserved quantity behind "mass per sphere stays the same" holds on the tree for every eigenvalue:
  `q s_k² − λ s_k s_{k+1} + s_{k+1}² = q^{k−1}((q + 1)² − λ²) s₀²`. (`sphere_energy`, `Vendor/Whole/Dec26/QUE/HeckeTree.lean`.)
- Mass-weighted symmetry of `B₂(167)`, checked by the kernel. (`RH.TurokLetter.massForm167_symm`.)

**Reading only.** That the muon and tau are black holes of definite radius. That the 14 `t_k` are "end-of-time energies". The
chapter itself says these are the Satake parameters at the place 2, not Hartnoll and Yang's archimedean ones.

---

## 11.2 Complex amplitudes and the Born rule

**Where `i` enters.** `⟨j | e^{−iLt} | i⟩` is complex, and its phase is energy times time. The complex numbers come with the
first-order unitary time law. The chapter says plainly that this is an input, not derived.

**The Born rule as a round trip.** `|U_fi|² = (U†)_if · U_fi`: the amplitude to go from `i` to `f`, times the amplitude to come
back along the reversed path. A probability is a closed walk, and unitarity makes the closed walks from `i` sum to 1.

**Why the square.**
- Suppose the weight of an amplitude depends only on its size and multiplies over independent steps (`f(rs) = f(r) f(s)`), and an
  even two-way split, amplitude `1/√2`, must give ½. Then `f(r) = r²`.
- More generally, any additive probability on projectors is `tr ρP` (Gleason).
- On the golden branch the square is a Jacobian: `|d(Mⁿz)/dz| = φ^{−2n} = |uₙ|²`. The amplitude is a half-density.

**The round trip on the golden pair.** Over `2n` steps the round-trip weight on the Frobenius-odd plane is the Lucas number
`L₂ₙ = Tr φ²ⁿ`. The chapter matches it with the height of the mass ladder's rung `n`.

**Three normalisations, one row sum.**
- `P = B/3` is a Markov chain: the chance of each flip, summing to 1 by the Ward row sum. That is classical probability.
- Unitarity makes the Born weights sum to 1. That is quantum probability.
- `P_s^{2k} = (P_s^k)ᵀ P_s^k ≥ 0` holds only in the mass metric. That is Euclidean reflection positivity.

These rest on different hypotheses. The chapter is careful that the row sum alone does not choose the square.

**Ghosts.** Use the energy form `xᵀSy` itself as an inner product. Eight directions have positive norm and seven negative. The
eight are the eigenvalues of `B` above zero: 3, 2.64, 2.41, 1.86, 1.60, 1.56, 0.62, 0.47. The seven negative-norm directions are
ghosts, as in Turok's four-derivative gravity. The evolution commutes with `sign S`, so a positive-norm state never evolves into
a ghost while it moves freely. A general local interaction can mix them.

**Proved in the tree.**
- Unitary evolution conserves the Born probabilities, for any finite unitary.
  (`born_conservation`, `intake/raw/thesis_lean_framework/Framework/QuantumMechanics/BornRule.lean`.)
- For every reversible walk:
  - the Born weights are the pairing in which the step is self-adjoint;
  - one step's quadratic loss is `½ Σ c_ij (u_i − u_j)²`;
  - entropy is dissipated at least as fast as that loss. So a gap is a rate of entropy production.

  (`Vendor/Nov17/WalkEntropy.lean`.)
- Inertia `(8, 7)` at 167, by a kernel certificate: the Frobenius-even part is `(7, 6)` and the golden plane `(1, 1)`.
  (`RH.TurokLetter.inertia_eight_seven`.)
- Turok's theory itself (`RH.GhostField`, `Vendor/Whole/Dec28/GhostField/GhostField.lean`):
  - the φ⁴ field is his perfect square;
  - the shift symmetry is a boost, with a conserved current;
  - a Krein form of `n` modes has exactly `n` ghosts;
  - Born probabilities with the Krein adjoint are nonnegative for ghost-even observables and under Bateman and Turok's weak
    ghost symmetry, and can be negative without it.
- For a self-adjoint involution, fixed states are orthogonal to odd ones, and any evolution that commutes with it keeps parity.
  (`Vendor/Oct31/FixedOdd.lean`.)
- For the Wheeler–DeWitt waves: a unitary group, its Schrödinger equation, and `|U(τ)f|²` a probability at every time.
  (`Vendor/Whole/Dec24/GravityLaw/Evolution.lean`.)
- Lucas traces of the Fibonacci matrix. (`trace_golden_pow`, `Vendor/Whole/Oct30/Lucas.lean`.) The golden block is minus that
  matrix, so its traces are `(−1)ᵏ Lₖ`; this is not stated.

**Not found.** The uniqueness of the square.

**Reading only.** That these are nature's amplitudes. That the seven ghosts are Turok's.

---

## 11.3 The qubit, q = 2

**The qubit.** The golden sector is two-dimensional, and all 2×2 matrices act on it. That is a qubit made from the Brandt
matrix. The whole 15-dimensional space is not one.

**Matter rotates, light boosts.** Each mode carries the Hecke recurrence `a_{n+1} = λ aₙ − q a_{n−1}`, with transfer matrix
`A = [[λ, −q], [1, 0]]`. It keeps the form `M = [[1, −λ/2], [−λ/2, q]]` in the sense `AᵀMA = qM`.
- `M` is positive exactly when `λ² < 4q`. So for a tempered mode, `A/√q` is a rotation: the Ramanujan bound says matter's
  transfer is a rotation.
- At the photon, `λ = q + 1`, the form is indefinite, with null vectors `(1, 1)` and `(q, 1)`. Light's transfer is a boost along
  a light cone, not a rotation.

**Proved in the tree.** All of it, with the photon's determinant `−(q − 1)²/4 < 0`. (`YangMills.WilsonPencil`:
`transfer_metric`, `det_metric_nonneg_iff`, `vacuum_metric`, `vacuum_metric_neg`, `Vendor/Whole/Nov15/YmKreinPencil/WilsonPencil.lean`.)
The same split, matter as a rotation and the vacuum as a boost, is `RH.BoostRotation`.

**Reading only.** That the modulus `1/√2` of the Hecke roots is a quantum amplitude.

---

## 11.4 ħ, spin ½, and where the golden ratio comes from

**ħ.** One flip is one full turn, and ħ is action per radian. That is a choice of units, not a value.

**Spin ½.** Spin ½ needs a representation in which a turn by `2π` is `−1`, a double cover. The chapter is clear that neither
the isogeny degree 2 nor `√2` supplies one.

**The golden ratio is one edge.** Vectors odd under Frobenius vanish on the 11 fixed cells, so they live on the four moved cells.
Those four form a path `a – b – b′ – a′`, and the hopping on them is
`B|_odd = [[0, 1], [1, −1]]`, so `B² + B = 1` and the eigenvalues are `1/φ` and `−φ`.
The `−1` is the single edge `b – b′`, which joins a curve to its own Frobenius conjugate. Remove it and the matrix is
`[[0, 1], [1, 0]]`, with eigenvalues `±1` and no `φ`. Physically, the states that change sign under Frobenius can only mix through
one defect edge, where a curve is 2-isogenous to its own Galois conjugate.

**The odd sector is the sector of central zeros.** At each of the five levels computed, the Frobenius-odd sector is exactly the
newforms with `a_p = −1`, that is root number `−1`: their L-function is forced to vanish at the centre by its own symmetry. Its
trace is a class number, `Tr(B₂ U) = ½ h(ℚ(√−2p))`. That counts the cells 2-isogenous to their conjugate, which are the curves
with an endomorphism of degree `2p`. At 167, `h = 12` against four self-loops leaves exactly one conjugate edge. So the trace is
`−1`, and the eigenvalues are `1/φ` and `−φ`.

**The Hecke ladder on the golden plane.**
- `T₃ = −1 − T₂`: the two golden eigenvalues swapped, the chapter's quark transition.
- `T₅ = −1`, `T₇ = T₂ − 2`, `T₁₁ = 0`, `T₁₃ = −3 − T₂`.
- `B₂ + B₃ − B₅` kills exactly the golden plane. The 3-, 4- and 6-regular steps (cubic, quartic and hexagonal coordination)
  cancel on it.
- Among the golden levels below 1000, this happens at 167 only.

**Proved in the tree.**
- At 167, by the kernel: the `−1` space of Frobenius is exactly the golden span, and `B` acts on it by the golden block.
  (`RH.Connect.BrandtGolden.frob_minus_space`, `brandt_on_golden`.) An odd vector is zero on every fixed cell, and `B₂`, `B₃` keep
  odd vectors odd. (`YangMills.Flip167.flipOdd_fixed`, `flipOdd_step_two`, `flipOdd_step_three`.)
- On the actual matrices, `B₃ = −1 − B₂` on every odd vector. (`YangMills.Flip167.two_three_conjugate`.)
- The golden plane has root number `−1`, given the hypothesis `CuspidalFrobAL` that Atkin–Lehner is minus Frobenius on cusp
  forms (`golden_in_AL_plus`). The tree proves that Atkin–Lehner commutes with Frobenius on the function field
  (`atkinLehnerAut_frobeniusGeomLevel`, `Vendor/Whole/Dec14/OggShtuka/OggAtkinLehner.lean`), and the forced central zero for
  Eichler's level-2 forms (`Vendor/Whole/Dec26/EichlerW2/RootNumber.lean`).
- **A route to spin the chapter does not take.** Gluing `k` times at one prime, Hecke at `pᵏ`, sends a matter mode to `√q^k χ_k(θ)`:
  the character of spin `k/2` of `SU(2)`, at the rotation angle `θ` of the mode. In the tree, spin is the Hecke angle, and gluing
  builds higher spin. (`RH.BoostRotation.heckePow_rotation`.)

**Not proved.**
- The class-number trace: the tree has it only as arithmetic on the input numbers (`odd_sector_census`).
- `T₅`, `T₇`, `T₁₁`, `T₁₃` on the golden plane: they appear only as given values.
- The selection of 167, which needs `B₅(167)`; the tree has no `B₅`.

**Reading only.** That `U₁₆₇ = −1` is spin ½ and the Galois swap is charge conjugation. The chapter sets these beside the binary
icosahedral group, whose two-dimensional representations over `ℚ(√5)` have the centre acting as `−1`, and builds no map.

---

## 11.5 Path integral, measurement, entanglement

**The path integral.** `tr e^{−iLt} = e^{−3it} Σ (it)ᵏ/k! tr Bᵏ` is a sum over closed walks weighted by their length.
`1/det(1 − uB) = ∏ (1 − u^{|γ|})^{−1}`, over prime closed walks, is the partition function of a gas of primitive flip-orbits whose
energy is their length: the graph's Euler product. The change of variable `u = t/(1 + 2t²)` turns it into the Hecke determinant
`det(1 − tB + 2t²)`. Physically `u` is inverse temperature and `t` a horizon radius: two horizons, `t` and `1/2t`, have the same
temperature. The sign is fermionic.

**Measurement.** Atkin–Lehner `W` is a `±1` observable, with projectors `P± = (1 ± W)/2`.
- Coupling a two-state pointer by `U = P₊ ⊗ 1 + P₋ ⊗ X` writes the sector into the pointer.
- Forgetting the pointer leaves `ρ ↦ ½(ρ + WρW)`: coherence between the two sectors is gone.
- Monitoring weakly for a time gives `½(1 + r)ρ + ½(1 − r)WρW` with `r = e^{−2γt}`.

That is decoherence with an explicit apparatus. It does not pick the outcome. (Joined to the fringes, the paths and the mean over time 2027-01-01: `RH.SchrodingerJoin.seen`, `all_paths`, `time_is_snap`, join 835.)

**The measurement is Frobenius, and it is trivial exactly at the Monster primes** (join 425, 2026-12-30; Tom: "Measurement =
Frobenius. Write the link: collapse is the uniformiser shift, trivial exactly at the Monster primes").
- In the tree the chapter's `W` is not a reading. It is the supersingular genus's operator at its own prime, `RH.OggShtuka.Tp`.
  By construction of the genus, that operator is Frobenius `j ↦ j^p` on the curves (`Tp_apply`). Frobenius is an involution of
  the supersingular places at every level prime to `p`, by the Fermat tree's theorems with no hypothesis, so `Tp² = 1`
  (`Tp_sq_eq_one`). Under the Čerednik–Drinfeld data it is also the class set shifted by a uniformiser `π` of the definite
  algebra at `p`, with `π·π = p·u` (`frob_involution_of_cerednikDrinfeld`). So the collapse is Frobenius on the curves, and the
  shift by the uniformiser at the ramified prime on the quaternions.
- The readout's algebra holds for any `W` with `W² = 1`:
  - `½(ρ + WρW) = P₊ρP₊ + P₋ρP₋`, and reading out twice is reading out once;
  - the readout keeps each outcome's block and erases exactly the cross block;
  - a state survives exactly when it commutes with `W`;
  - monitoring composes as `D_r D_s = D_{rs}`.

  (`RH.MeasurementFrobenius` in `Vendor/Whole/Dec30/MeasurementFrobenius/Readout.lean`: `readout_eq_proj`, `readout_readout`,
  `pPlus_readout_pMinus`, `readout_eq_self_iff`, `monitor_monitor`.)
- The readout changes no state at all exactly when `W = 1`, for a `W` that is the matrix of a map of a finite set
  (`readout_trivial_iff`). With `W = Tp` this is exactly "Frobenius fixes every supersingular place"
  (`readout_trivial_iff_flipTrivial`).
- With Ogg's theorem, proved in the tree with no hypothesis (`RH.OggTheorem.ogg`): **at level 1 the measurement changes nothing
  exactly when `p` divides the Monster's order** (`readout_trivial_iff_monster`, `readout_trivial_iff_dvd_monsterOrder`). It
  destroys coherence exactly off the 15 Monster primes (`decoheres_iff_not_monster`), and so at 167 (`decoheres_167`).
  (`Vendor/Whole/Dec30/MeasurementFrobenius/MeasurementFrobenius.lean`.)

What this says physically. The measurement's `+1` outcome is spanned by two kinds of state: the curves defined over `𝔽_p` (the
places Frobenius fixes), and the sums `e_x + e_{x^p}` over the pairs of conjugate curves. Its `−1` outcome is spanned by the
differences `e_x − e_{x^p}`: the odd sector. Its dimension is the genus of `X₀(p)⁺`, and its forms have root number `−1`, so a
forced central zero. Both are checked for `p ≤ 9999` (STATE, Ogg shtuka row) and neither is proved. At the Monster primes every supersingular curve is defined over
`𝔽_p`, so nothing is ever in the `−1` outcome and measuring changes nothing. Off them, measuring erases the coherence between the
two outcomes. At 167, on the tree's 15-cell literal, the odd sector is the golden pair
(`frob_minus_space`). That the literal `frob167` is `Tp` at 167 is not proved (`Vendor/Nov01/Bridge167.lean`).

**Who sees what.** The 11 cells fixed by Frobenius see only 13 of the 15 eigenforms, because the two golden modes vanish there.
A cell defined over `𝔽₁₆₇` cannot see the odd states; a cell defined only over `𝔽₁₆₇²` sees them all.

**Entanglement.** Inside the golden plane, `Z = (2A + 1)/√5` and `X = JZ` are a Pauli pair built from `B` itself.
- On two cells, `2 − Z⊗Z − X⊗X` has the Bell state as its only ground state. Penalising a mismatch of both Brandt channels between
  neighbours forces maximal entanglement; the ground state is the identity map carried from one cell to the next.
- CHSH gives `2√2`. Any deterministic completion must be global, not Bell-local.
- The three cube axes, projected across `[111]`, form a tight frame that gives the two channels equal weight, and `S₃` symmetry
  forces equal stiffness.

**Colour.** The rule "never the same colour twice, otherwise equal chance" is the walk `P₁₁₁ − ½Q₁₁₁`. A colour imbalance costs
`½ Σ (r − g)²`. A defect that persists over `N` cells costs `Nκ`, which is a candidate for linear confinement. At a prime `p` the
`A₂` lattice has `6(1 + χ₃(p))` points of norm `p`: one hexagon at 3, two when `p ≡ 1 mod 3`, none when `p ≡ 2 mod 3`. So 167,
197 and 263 have none and 349 has two.

**Uncertainty.** Robertson's ½ comes from positivity. A finite space cannot carry `[X, P] = iħ`, because a commutator has trace
zero.

**Proved in the tree.**
- The closed-walk form `tr Bᵏ = Σ_{d∣k} d π_d`, and the change of variable, for any matrix. Also: every 2-isogeny determinant has
  period `2πi/log 2`, so no tower of them converges to `ζ`. The path integral of one prime stays at that prime.
  (`intake/raw/openai_bridge/lean/OAI/Bridge/BowenLanford.lean`: `trace_pow_eq_sum_orbits`, `change_of_variable`,
  `zeta_not_periodic`.) That `π_d ≥ 0` is not proved.
- Two horizons at one temperature. (`RH.HorizonHecke.hecke_exchange`.)
- Why the fixed cells cannot see the golden modes: the golden vectors vanish there. (`flipOdd_fixed`.)
- Bell pairs and teleportation (`RH.CircuitPrice`, `Vendor/Whole/Dec29/CircuitPrice/`):
  - Hadamard and a controlled NOT make a Bell pair from the vacuum;
  - the pair costs exactly one wire, and one-qubit gates never make one;
  - teleportation and the entanglement swap run as circuits.

  Tsirelson's bound holds in any ordered `*`-ring (Mathlib, `Algebra/Star/CHSH.lean`).
- The `A₂` shell count `6 Σ_{d∣N} χ₃(d)`, and the split of the shells by colour. (`RH.TwinObjects.hex_card`, `shell_quark`.)
- An exact uncertainty identity with the constant ¼ for the Gaussian state of a time-dependent oscillator:
  `var · (p² + q²) = drift² + ¼`. (`HeatWave.uncertainty`, `Vendor/Whole/Dec25/RootIILimit/HeatWave.lean`.)

**Not found.** The pointer coupling `P₊ ⊗ 1 + P₋ ⊗ X` itself, as a tensor product (its reduced channel is now in Lean, above).
The golden Pauli pair built from `B₂(167)`. The Ward square and its Bell ground state. The colour-walk matrix.

**Reading only.** That the Frobenius readout is a physical measurement; the operator itself is proved to be Frobenius and the
uniformiser shift. That `Tp` is the classical Fricke involution on cusp forms (`CuspidalFrobAL` stays a hypothesis). That
entanglement is a shared path. That the world is deterministic (Tom's "the marble rolls because it was pushed").

---

## 11.6 Time, relativity, fields, gravity

**Time from colour.** The three colours sit at 120° about `[111]`, and time is the projected shadow of that rotation.
- **Proved:** a spinning black hole is a time crystal. Looked at three times a turn, one plane of the hole takes the positions
  `0, 2π/3, 4π/3`, the layers `A, B, C` of a close packing. Reversing the spin gives the stack `A, C, B`: the handedness of the
  stack is the direction of the spin. (`RH.AbcStacking` `time_crystal`, `spin_stacks`, `mirror_spin`,
  `Vendor/Whole/Dec25/AbcStacking/TimeCrystal.lean`.)

**Special relativity.** A particle has 3 flips per step. If `n_s` go into moving and `n_int` into ticking, with
`n_s² + n_int² = 9`, then `n_int = 3/γ`. Separately, the 12 FCC neighbours satisfy `Σ n̂ n̂ᵀ = 4·1`, so the lattice looks round to
second order.
- **Proved, in Hecke form:** the vacuum moves at velocity `tanh η = (q − 1)/(q + 1)`, and the decay per step is at most
  `sech η = 1/γ`. Rapidities add, velocities compose by Einstein's law, and no dimension reaches light. (`RH.BoostRotation`:
  `tanh_rapidity`, `decay_le_time_dilation`, `tanh_add_eq`, `velocity_lt_light`.)
- **Not found:** the FCC tight frame as a matrix identity. The thesis file has only `3·4/12 = 1`.

**Schrödinger.** Averaging over neighbours is a diffusion, not quantum evolution. The Hamiltonian `(3ħ²/ma²) L_FCC` gives
`−ħ²∇²/2m`, and so does the slow envelope of the Klein–Gordon equation.
- **On the FCC lattice: proved 2027-01-01** (`RH.SchrodingerJoin.lattice_follows` in any potential, `hop_to_schrodinger` with the error, join 819); from Dirac's equation at low speed, `dirac_to_schrodinger`. The tree also has Schrödinger's equation for the Wheeler–DeWitt waves,
  the Gowdy lattice, one oscillator mode. The Klein–Gordon envelope is not written.

**Maxwell.**
- Potentials live on edges and vertices, with `E = dΦ − Ȧ` and `B = dA`. Because `d₁d₀ = 0`, Gauss's law is kept for all time.
- Two transverse waves travel at `c² = κ/χ`. Three optical modes sit at frequency `1/a` and leave the continuum.
- On a closed space Gauss's law forces total charge zero, so physical states are singlets. Projecting onto singlets is an
  integral over the gauge holonomy round the time circle: the mechanism of the Hawking–Page transition at weak coupling.

**Proved in the tree:**
- Gauss's law on the Wilson transfer kernel: integrating the time link is averaging over the gauge group, which is that holonomy
  integral. (`SliceGaussLaw` `heat_eq_gauge_average`, `heat_repaint_left/right`, `Vendor/Whole/Nov17/YmGapNewer/SliceGaussLaw.lean`;
  `no_net_flux`, `Vendor/Whole/Dec25/WeakCoupling/WallTwist.lean`.)
- Light has exactly two polarisations, of helicity `±1`. (`Photon k`, `mem_photonPolarisations_iff`,
  `Vendor/Whole/Dec24/GravityLaw/Linearised/Polarisation.lean`.)
- Maxwell's equations from twistors. (`RH.DiracTwistor.maxwell_iff`.)
- `d₁d₀ = 0` on the cubic lattice mod 2. (`grad_closed`, `.lake/ym_gap/YMGap/CycleCount.lean`.)

**Not found:** the FCC cochain complex itself.

**Curvature.** `φ² − q` is `+1/φ` at `q = 2` and `−1/φ²` at `q = 3`, and crosses zero at `q = φ²`. The chapter reads the change of
sign as the Euclidean-to-Lorentzian flip.

The Ollivier–Ricci curvature (optimal transport between neighbouring walk laws):
- it is negative on average at `q = 2`, changes sign at `q = 7`, and is positive on every edge from `q = 13`;
- the fixed points of the normalised flow are exactly the weightings with one curvature on every edge, a discrete vacuum
  Einstein equation with a cosmological constant;
- the flow reaches one on a twelve-cell core, with `κ* = −0.2176`, the sign of anti-de Sitter.

- **Proved:** on any finite edge set, the normalised step fixes the weights exactly when the curvature is the same on every edge,
  and each step is the unique minimiser of cost plus relative entropy. (`RH.ChemicalPotential.lawStep_fixed_iff`,
  `lawStep_unique_min`, `Vendor/Whole/Dec23/ChemicalPotential/RicciStep.lean`.)
- **Sage, not Lean:** the value `κ*`, the core, and the sign changes at 7 and 13.

**Newton and the graviton.** The lattice Green's function falls off like `1/r`.
- **Proved:** the weak field of the vacuum equations is spin 2 with two polarisations, and slow geodesics in a point mass's field
  accelerate by `−εM x/r³`, Newton's law. The graviton's helicity `±2` polarisations are the squares of the photon's `±1`, the
  double copy. (`Vendor/Whole/Dec24/GravityLaw/Linearised.lean`, `Linearised/Newton.lean` `inverse_square_law`,
  `Linearised/Helicity.lean`.)
- **Reading only:** the chapter's double copy of walk counts (`20 → 25`, `18 → 36`) and `α_G = φ^{−214}·25/27`.

**Energy flow.** For the lattice wave each cell's energy changes only by what flows across its edges: `ėᵢ = −Σⱼ Jᵢⱼ` with
`Jᵢⱼ = −Jⱼᵢ`.
- **Not found for this action.** Nearby: the energy current of the Gowdy lattice is bounded by the energy density
  (`current_le`, `Vendor/Whole/Dec25/RootIILimit/ConeCurrent.lean`).

**The golden sector ignores its boundary.** Whether the shed cells `{0, 11, 12}` are cut, pinned to zero or integrated out, the
fluctuations of the golden plane are the same, with trace `(2ε + 27)/(ε² + 27ε + 121)`.
- **Proved:** only `tr (3 − A)² = 27`. (`RH.TurokLetter.golden_trace_H_sq`.)

---

## How quantum mechanics follows from the flip

The quantum rules, each read off one arithmetic fact about supersingular curves and their quaternion orders. For each step: the
fact, what it gives physically, what the tree proves, and what is still only a reading.

1. **Every flip can be undone, so evolution is unitary.** A 2-isogeny `φ: E → E′` has a dual `φ̂: E′ → E` with `φ̂φ = [2]`.
   Counting flips both ways, weighted by automorphisms, gives Eichler's balance `wᵢ Bᵢⱼ = wⱼ Bⱼᵢ`: detailed balance. In the
   mass metric the hop is self-adjoint, so `e^{−iLt}` is unitary and total probability is conserved. Each curve has exactly
   `q + 1` flips (the Ward row sum), so the constant state is conserved: that is the photon.
   - **Proved:** at 167 by the kernel (`RH.TurokLetter.massForm167_symm`); for every reversible walk, the stationary weights are
     the pairing that makes the step self-adjoint, and entropy decreases (`Vendor/Nov17/WalkEntropy.lean`); unitarity gives Born
     probabilities summing to 1 (`born_conservation`); a real spectrum gives a unitary Cayley step (thesis `CayleyLossless.lean`).
     At general levels balance is part of the tree's half-step families (`HalfStepFamily`, `ramanujan_ssGenus`, on the Fermat
     tree's hypotheses).
2. **The probability is a norm, so it is a square, and it is positive because the algebra is definite.** A path between two curves
   is an element `b` of a quaternion ideal (Deuring). The reversed path is its conjugate `b̄`, the dual isogeny, and the round trip
   is `b̄b = nrd(b)`, the degree. The Brandt matrix counts these steps. In the Fermat tree it counts the index-`ℓ` neighbours of a
   class, through `primeHeckeSet`: adelic `h` with `h` and `ℓh⁻¹` integral and neither `h⁻¹` nor `ℓ⁻¹h` integral. Classically
   these are the elements of reduced norm `ℓ` up to units; the tree does not state it in that form. So "probability = amplitude ×
   reversed amplitude" is the reduced norm of the quaternion algebra, a quadratic form. It is positive because the algebra is ramified at infinity (`IsDefiniteRamifiedExactlyAt`: `a < 0`, `b < 0`).
   - **Proved:** the definitions and definiteness (Fermat tree); `nrd(b) = b b̄` (Mathlib).
   - **Reading:** that `b` is the physical amplitude. Not in the tree: that the square is the only consistent rule (the chapter's
     multiplicative and Gleason arguments).
3. **A mode is a travelling wave, and a mass is the bottom of the band.** Each mode has a parameter `s` with `λ = 2ˢ + 2^{1−s}`,
   and all of them sit on `Re s = ½`: none is bound. `3 − λ = (√2 − 1)² + 2√2(1 − cos(t log 2))` is a rest energy plus a kinetic
   term.
   - **Proved:** `LightCone.re_half_iff_confined`, `RH.Physics.dispersion`, `RH.BoostRotation`.
   - **Off the line and back** (join 437, `Vendor/Whole/Dec30/HalfBoost/HalfBoost.lean`). The Wick rotation `t → −iσ` takes a
     mode to real `s = ½ + σ`, where the horizon equation has two real roots (`hecke_cosh`, `RH.Hysteresis.double_well`). For
     `½ < s < 1` the hole is a well above thermal AdS and the confined phase is still a well, so the mode can fall back to the
     line. On the Kerr rung `D = 4s` the boost share is `κ₋ = 1 − 1/(2s)`. It passes `½` exactly at `s = 1`, the photon rung,
     where the hole becomes the stable phase, the Polyakov loop goes tachyonic and the confined well is gone
     (`half_boost_threshold`, `threshold_s`, `at_threshold`). The twist share falls past the threshold (`twist_lt_iff`), so it is
     boost, not spin, that keeps a mode off the line. Every cusp mode stays on the line (`cusp_one_well_167`); the chapter's muon
     and tau sit past the threshold only through its identification `x = m/m_e`.
   - **The photon's 1/3** (join 457, `Vendor/Whole/Dec30/HotHole/HotHole.lean`). With `ε = M` and `p = −F` on the boundary,
     `p/ε = tanh η · tanh(log ρ)` (`eos_eq_tanh_mul`): zero at the photon point, rising to `tanh η = 1/(d − 1)` as the hole
     gets hot, with `p ∝ T^d` (`eos_hot`, `stefan_boltzmann`). The photon point's speed `tanh η` (`photon_speed`) is that limit
     (`hot_hole_is_photon_speed`): light's equation of state, `1/3` in `AdS₅`. It is also the hole's sound speed at the photon
     point (join 463, `SoundSpeed.lean`): `c_s² = tanh η · tanh(η + log ρ)` (`soundSq_tanh`), the photon point's speed times the
     body's (`soundSq_s`), `0` on the line, `tanh η` at `s = 1` (`sound_speed_photon`), `→ 1/√(d − 1)` hot, the relativistic value.
4. **Measuring is forgetting which Galois conjugate you are on.** The measurement is Frobenius `j ↦ j^p`, an involution of the
   supersingular curves. Its readout `ρ ↦ ½(ρ + σρσ)` averages each state with its Galois conjugate. That erases exactly the
   coherence between the curves over `𝔽_p` (with the even pair states) and the odd states. Under Čerednik–Drinfeld it is the
   shift by the uniformiser at the ramified prime. By Ogg it changes nothing exactly at the 15 Monster primes.
   - **Proved:** join 425, `RH.MeasurementFrobenius`: `Tp_sq_eq_one` at every level prime to `p` (from the Fermat tree's
     Frobenius involution, no hypothesis), `measurement_level_one`, `decoheres_iff_not_monster`.
   - **Not derived:** which outcome a single run gives.
5. **Who can see what.** A curve defined over `𝔽_p` cannot see the odd states, which vanish on it. Only the curves over `𝔽_{p²}`
   see everything.
   - **Proved:** `YangMills.Flip167.flipOdd_fixed` (at 167); `RH.OggShtuka.exists_flipOdd_iff` (every level).
6. **The qubit is the odd sector.** At 167 the odd sector is two-dimensional, and the hop there is the golden block
   `[[0, −1], [−1, −1]]`. Its centred energy `Z = (2A + 1)/√5` and the Galois swap `X = JZ` are an anticommuting Pauli pair. The
   whole qubit sits inside the `−1` outcome of the measurement, so measuring does not touch its internal coherence. Spin `k/2`
   appears as Hecke at `pᵏ` on a matter mode.
   - **Proved:** `frob_minus_space`, `brandt_on_golden`; `heckePow_rotation`; the Pauli pair and `readout_of_minus` in
     `Vendor/Whole/Dec30/MeasurementFrobenius/GoldenBell.lean`.
   - **One dimension up is the swap** (join 434, `HeckeGalois.lean`). The odd plane carries the whole Hecke tower at 2
     (`tower_goldenR`): `T_{2^k}` acts there by Hecke's recursion in `A`. Then `T₄ = A² − 2 = −1 − A = X A X` (`T4_eq_conj`,
     `T4_brandt` on `B₂(167)` itself), and `T₈ = −√5 Z` (`T8_eq_Z`). On the golden eigenvector `A v = φ⁻¹ v`, with
     `φ⁻¹ = 2√2 cos θ`, `T_{2^k} v = √2ᵏ χ_k(θ) v`, where `χ_k` is the `SU(2)` character of dimension `k + 1`
     (`golden_resonance`). One angle is read in every dimension, and the step from spin ½ to spin 1 is the qubit's own Pauli
     `X`. Reading it as quantum fluctuation is Tom's interpretation; the theorems are the statement about the tower.
   - **Uncertainty, geometrically** (join 434, `Uncertainty.lean`). Two symmetric involutions that anticommute behave like
     perpendicular unit vectors: `(aZ + bX)² = a² + b²`. So for every unit state `⟨Z⟩² + ⟨X⟩² ≤ 1`
     (`anticomm_uncertainty`), `ΔZ² + ΔX² ≥ 1` (`uncertainty_sum`), and `ΔZ² ΔX² ≥ ⟨Z⟩²⟨X⟩²` (`uncertainty_product`). A
     definite `Z` forces `⟨X⟩ = 0` (`definite_unbiased`). On the golden qubit every real state lies exactly on the circle
     (`golden_circle`), and the eigenvector of definite flip energy is blind to the swap (`golden_energy_unbiased`). Since the
     swap is what one power of 2 up does, a definite energy at `T₂` says nothing about the conjugate reading at `T₄`.
     Not here: `Δx Δp ≥ ħ/2`, since `[x, p] = iħ` has no finite-dimensional solution.
7. **Entanglement is forced by matching.** On two golden qubits, the energy that penalises a mismatch of both channels,
   `2 − Z⊗Z − X⊗X`, has the Bell state as its only ground state. That state gives CHSH `2√2`, Tsirelson's maximum. Bell pairs and
   teleportation also run as circuits on the tree's priced tensors.
   - **Proved:** `H_ker`, `H_nonneg`, `chsh_golden` (`GoldenBell.lean`); `RH.CircuitPrice`; Mathlib's
     `tsirelson_inequality`.
   - **Reading:** that two cells compose by the tensor product and that a physical bond carries this energy.
8. **Which levels have this.** The qubit needs a two-dimensional odd sector, the genus of `X₀(p)⁺` equal to 2. That is
   `67, 73, 103, 107, 167, 191`, a classical list, checked and not in Lean. The golden polynomial `x² + x − 1` occurs there at
   107, 167 and 191. The measurement needs `p` off the Monster's primes.

Not explained from the arithmetic: why amplitudes are complex numbers (the first-order time law is an input), and the
selection of a single outcome.

## What it adds up to

Chapter 11 reads one object, the Hecke operator at a prime, three ways:
- as a hopping Hamiltonian, which gives the quantum mechanics;
- as the temperature of a horizon, which gives the black hole;
- as a boost against a rotation, which gives relativity.

The tree proves that the three readings are the same equations (`HorizonHecke`, `LightCone`, `BoostRotation`, `WilsonPencil`):
- the vacuum mode is at once the constant state, the Hawking–Page hole and a boost;
- a matter mode is at once a travelling wave, a temperature too cold for a hole, and a rotation;
- the mass gap is at once the bottom of the band, the window between the two temperatures, and the lag between the boost and the
  rotation.

The quantum structure the chapter builds on top is mostly finite linear algebra that holds for any such matrix. The tree has
much of it in a general form: unitarity, the Born sum, the Krein form, Gauss's law, Bell pairs, the two polarisations of light,
the Ricci fixed points.

What is particular to 167 is the Frobenius-odd sector:
- the golden ratio from one conjugate edge;
- root number `−1`;
- a trace that counts curves with an endomorphism of degree `2p`;
- the cancellation of the cubic, quartic and hexagonal steps.

That is where the open theorems are. The class-number trace is Deuring and Eichler's count with `√−2p` in place of `√−p`. The tree
proves the `√−p` count (`j_frob_iff_containsSqrtNeg`, `deuringCount_proved`, `DeuringEichlerCount`), so that is the join that
would prove it.
