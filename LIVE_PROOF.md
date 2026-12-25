# LIVE PROOF

> **What we are proving now** (Tom, 2026-12-24: "its physics and qunatum gravity we are proving maybe YM gap", "Rebuild
> it"). RH and GRH are proved, and BSD's rank statement (2026-12-25), so they are inputs here, not targets. This page is the live proof of the two targets, written as
> RH's live path was: the target statement, then each link from what is proved to it, with its Lean name if proved and what it
> needs if open.
> - §1: quantum gravity at one point of space (Root I), Hartnoll–Yang as a theorem.
> - §2: the Yang–Mills mass gap.
> - §3: quantum gravity for the whole metric (Root II), and where the two targets meet.
> - §4: the proved inputs, each with what it feeds; the standing facts; the open arithmetic.
> - §5: the register of negatives, tests and corrections, by date.
>
> The detailed sources:
> - gravity: `intake/raw/plans_2026-12-24/quantum_gravity_needs/NEEDS.md` (the item numbers A1–C7 are its), with each module's
>   brief and independent check in `Vendor/Whole/Dec24/GravityLaw/notes/` (`<Module>.md`, `<Module>.verify.md`);
> - Yang–Mills: `dag/YM_MAP.md` §8;
> - everything else: `dag/STATE.md`, and the dag read as physics and as mathematics, `dag/plans/2026-12-23_physics_maths_diagnostic.md`.
>
> Earlier versions: `git show e0773f86b:LIVE_PROOF.md` (this morning's, ordered by subject) and `git show 71320df8a:LIVE_PROOF.md`
> (the RH-era file, 5,371 lines; section and line references to LIVE_PROOF in older files are to that one).

## 1. Quantum gravity, Root I: the singularity's quantum states are Hecke waves

**The target, to be written as a Lean `Prop`** (NEEDS.md §2; no declaration states it yet, searched over every `.lean` on
2026-12-24). The quantisation of Einstein's vacuum equations near a spacelike singularity, in the spatially homogeneous case,
is the Laplacian on `L²` of the modular table with zero on the walls. It is self-adjoint, with a complete orthonormal basis of
Hecke waves on `Re s = ½` counted by Weyl's law, and its high-energy states follow the classical bounces. Written in the shape of
OpenAI's `JointExistence` (there exists a theory with these properties), it is the first statement in the record with a law of
gravity on one side and Hecke `L`-functions on the other.

**The chain.** Links are in `Vendor/Whole/Dec24/GravityLaw/` (namespace `RH.GravityLaw`). That run is going on in another
session, and its files are being edited. A status here is the verifier's word in `notes/<Module>.verify.md` as of 2026-12-24:
build ok, `[propext, Classical.choice, Quot.sound]`, no `sorry`, unless the row says otherwise. Only `Defs` and `OpenaiTwo` are
in `Vendor.lean` so far; the other modules are built through the run's `check.sh`.

| link | statement | status | Lean |
|---|---|---|---|
| A1 | Einstein's equations as a Lean statement: Christoffel symbols, Riemann, Ricci, Einstein tensor for a metric on an open set of `ℝⁿ`, and `Ric = Λg` | **proved** (coordinates, no manifold) | `Defs.lean` (`christoffel`, `ricci`, `IsVacuum`, `EinsteinEquation`, for `Fin n`; OpenAI's `OAI.SmoothLocal.Geometry` at `n = 2` by `rfl`), `Covariance` (`equations_coordinate_free`), `Identities` (both Bianchi identities, `covDiv_einstein`) |
| A2 | Kerr and Myers–Perry solve the vacuum equations | **proved** | `kerr_isVacuum` (all real `M, a`), `kerrBL_isVacuum`, `schwarzschild_isVacuum`, `kretschmann_kerr`; `mpMetric_isVacuum` (every `n`); AdS holes and BTZ are Einstein (`isEinstein_hole`, `isEinstein_btz`) |
| B1 | From the equations to the table: Kasner, the DeWitt form, the walls, and a bounce `u ↦ u − 1` | **in part** | proved: `kasner_isVacuum_iff` (`∑p = ∑p² = 1`), `bianchiOne_gauge_free_iff` (Bianchi I solutions are the null lines of the DeWitt form), `isVacuum_iff_taub` and `bounce_bkl` (Bianchi II: one wall, a bounce is the reflection taking `kasner u` to `kasner (u − 1)`). On disk and unchecked: `BianchiNine` (`bianchiNine_gauge_isVacuum_iff`, the three walls; `closure_eq_W`, the reflections generate the table's group) |
| B2 | The classical flow: the billiard flow, its ergodicity, and the solutions follow it | **in part** | proved: `gauss_ergodic`, `gauss_mixing`, `billiardFlow_ergodic`, `returnMap_conjugate`. Unchecked: `flow_approach` (`BianchiNine`) |
| B3 | Wheeler–DeWitt: the quantised constraint, its time variable, the table as its spatial part | **in part** | `wdwOp` (`DeWittWave`) is defined as the wave operator of the DeWitt metric; `polar_form_hypLap`, `separation`, `exists_wdw_solutions`, `isWheelerDeWitt_iff`. The curvature walls are derived from the potential: `quantum_walls`, `dirichlet_walls` (`QuantumWalls`): the solutions with `wallPot` on the whole half-plane tend to the ones with zero on the walls, slice by slice, in the sector odd under the relabellings. Taken: the ordering, that sector (it gives the two symmetry walls). Not stated: the full wave equation in `s` follows the Dirichlet evolution at late times |
| B4 | Completeness: the Dirichlet Laplacian on `L²(tile)` is self-adjoint, the Hecke waves are a complete basis, Weyl's law | **proved** | `lapOp_essentially_selfAdjoint`, `exists_waveBasis`, `waves_span`, `tendsto_im`, `weyl_law` (`N(T)/T² → 1/24`), `weyl_remainder` (error `≤ 23·T^{5/3}`), `table_weyl_law` (`WaveBasis`, `WeylLaw`). The even sector with Eisenstein series is not stated |
| B5 | Evolution: a conserved positive inner product and a unitary evolution | **in part** | `kg_const`, `kg_pos`, `U_group`, `energy_isSelfAdjoint`, `born_probability`, `wheelerDeWitt_evolution` (`Evolution`). Its state space is the span of one chosen sequence, not yet `exists_waveBasis`'s basis; `generator² = hypLap − ¼` only on finite combinations |
| B6 | The classical limit: equidistribution, or a trace formula over the closed orbits, or Mayer's determinant | **open** | proved: `mayerOp_nuclear`, `hasProd_mayer_selberg`, `detPlus_wave` (the odd `s_j` are zeros of `detPlus`). Open: `MayerMeromorphic`, `OddTraceFormula`, `QuantumUniqueErgodicity` (stated as `Prop`s, `ClassicalLimit`) |
| B7 | The waves' arithmetic | **in part** | `multiplicityOne`, `symTrivial_one_wave`, `unterberger84_iff_ramanujan` (`WaveRamanujan`). Open: `RamanujanPetersson` for the waves (a hypothesis of `wave_adelic_rp`, `hy_level_waves`), `WaveZerosOnLine` (implied by the prime-sum bound `WavePrimeSum`: `RH.WavePrimeDoor.waveZerosOnLine_of_primeSum`), `SymSqEntire`; `DedekindFactor` supplied for no wave |

**What stands between the tree and one Lean statement of Root I:**
1. The statement itself: a `JointExistence`-shaped definition of Root I.
2. Check `BianchiNine` (`bianchiNine_gauge_isVacuum_iff`, `closure_eq_W`, `flow_approach`): the three-wall reduction and its
   relabelling onto the table.
3. The quantisation link: **proved** slice by slice, `QuantumWalls.quantum_walls` (`notes/QuantumWalls.md`): from the constraint
   `dewitt(b′) + wallPot b = 0`, quantised, to the Laplacian with zero on the walls, as the limit of the real potential. Left: the same for
   the evolution in `s`.
4. Joins inside the run: `exists_waveBasis` into `Evolution`'s state space; `Evolution`'s generator to `WaveBasis`'s operator;
   `energy² = lapOpOdd − ¼` as an operator identity.
5. The classical-limit clause: `QuantumUniqueErgodicity` or `OddTraceFormula` (B6).
6. The modules into `Vendor.lean`.

## 2. The Yang–Mills mass gap

**The target** is `JointExistenceWithGap`: OpenAI's `JointExistence` (`Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean:186`; their
theorem, submission of 2026-10-28) with `HasMassGap Δ` added (ym_gap, `YMGap/MassGap.lean:202`, in `.lake/ym_gap` and
`intake/raw/ym_gap_wick_2026-12-14/`, not built at our pin). Existence is theirs. The gap is open, at weak coupling, in four
dimensions.

**The chain:**

| link | statement | status | Lean |
|---|---|---|---|
| 1 | The tree's 4D Wilson lattice is OpenAI's Wilson law at `SU(n+1)`: configurations, Haar measure, action, partition function, expectations, gauge | **proved** | `RH.OpenaiLawBridge` (`Vendor/Whole/Dec24/OpenaiLawBridge/`): `measurePreserving_configEquiv`, `wilsonAction_eq`, `wilsonPartitionFunction_eq`, `gibbs_preserving_law`, `wilsonExpectation_eq_public` |
| 2 | The tree's transfer kernel is OpenAI's slice heat kernel; reflection positivity | **proved** | `heat_leafEquiv`, `kin_leafEquiv`, `transferKernel_nnKernel`, `periodZ_eq_boxZ`, `wilsonExpectation_reflection_nonneg` (`OpenaiLawBridge/Slice.lean`) |
| 3 | `UniformGap N β`: one spectral ratio `e^{−δ}` of the transfer operator for every side `L ≥ L₀` | **proved at strong coupling** | `RH.TransferOperator.uniformGap_small` (`0 ≤ β ≤ 1/160`, ratio `40(1 − e^{−4β})` at every side), `RH.OneBox.uniformGap_strong` (`β < 1/245760`); any `β` from one box: `uniformGap_of_smallBox` |
| 4 | The gap's consequences on the lattice: exponential clustering in Euclidean time, uniform in the volume | **proved** (from 3) | `RH.TransferCluster.uniformGap_cluster`, `torus_cluster` (under `SmallBox`), `hasRatio_cluster` |
| 5 | **`SmallBox N β` at weak coupling**: one box `L₀ ≥ 2` with `1 − Z(2L₀,…)/Z(L₀,2L₀,…)² < 1/80`. Equivalently, up to factors: electric flux confined on one box (`φ < 1/80` necessary) and a gap of the flux-free states (`φ < 1/320`, `u₊ < 1/160` suffice) | **open: the open input** | `RH.OneBox.SmallBox`, `fluxFrac_le_boxDefect`, `boxDefect_le`, `smallBox_of_sectors`, `boxDefect_two_three` |
| 6 | From the lattice gap to OpenAI's family: their family runs at couplings above 650000, so the gap is needed there, as `FoldTrajectory.RatioBaseAt` at their reference coupling, and then carried down their levels (`RatioCompressionAt`, `HalfTrajectoryCompressionAt`, `DoublingBoundAt`), giving the target at connected groups (`LeeYangBase.jointExistenceWithGapConnected_of_leeYangBase`); several components need `ComponentsTerminal` | **open** | ym_gap (`.lake/ym_gap`, not built at our pin); YM_MAP §8.5 |
| 7 | OpenAI's Yang–Mills Lean at our pin, so that 1–6 and the target meet in one build | **done for links 1–2 and the target's statement** | `Ports/OpenaiYm`, library `OpenaiYmPort`: 43 modules, the import cone of `RH.OpenaiLawBridge` and `ChallengeSpec`, built at our pin (cut on 2026-12-24 from the 9,492-module `ClassClock` cone; `intake/raw/plans_2026-12-23/openai_ym_port/NOTES.md`). Link 6's ym_gap modules come in with link 6; any module of the submission (`intake/raw/yangmills_ym/`) comes in when a theorem of ours imports it |

**What is proved at the ends** (YM_MAP §8.4):
- 2D SU(2): a gap at every `β` (`YMCentre.Toy2D.toy2D_vacuum_gap_unconditional`).
- 2D: the torus and genus-`g` lattice integrals and their continuum limits (`RH.MigdalJoin.migdal_torus`,
  `RH.YangMillsTheta`).
- 4D: the flux and colour sums (`RH.CubeGlue.flux_sum`, `RH.ColourGlue.colour_sum`, `baryon`).
- 4D strong coupling in ym_gap: the infinite-volume gap for `|β| < 0.0039`, the transfer gap for `β < 0.0556`, and the area law.

**The missing link in one sentence:** a gap at one weak coupling that does not close as the volume grows (link 5 here,
`RatioBaseAt` in ym_gap), and its transport along their levels. No route in the record supplies control across the way down
from their coupling (ym_gap's `PLAN.md`), and another door does not change this.

## 3. Quantum gravity, Root II, and where the two targets meet

**The target** (NEEDS.md §2): a quantum theory of the whole metric in 3 + 1 dimensions, whose classical limit is Einstein's
equations, with Newton's constant fixed by the theory. Outside status, searched on 2026-12-24: no Lean statement and no
published construction in four dimensions.

| link | statement | status | Lean |
|---|---|---|---|
| A3 | Horizon quantities from the metric: Killing horizon, `κ`, area, first law | **in part** | `tendsto_surfaceGravity`, `area_eq_integral`, `first_law`, `smarr`, `first_law_of_metric` (`Horizon`). `r₊` and `J = Ma` are still definitions; `M`, `J` are not Komar integrals; `κ/2π` is not derived |
| A4 | Dynamics on the hole: the wave equation of Kerr, its separation, geodesics | **in part** | `separation`, `cas_cms_eq_nearOp`, `casimir_eq_neg_lap_iff` (`KerrWave`); `photonOrbit_iff_BL`, `carter_const`, `isco` (`KerrGeodesic`). The near-region Casimir comes out as `−s(1−s)`, not `s(1−s)`: on `Re s = ½` no integer azimuthal number, so no periodic eigenfunction, and no boundary condition selects `s` |
| C1 | More than one point of space: the points coupled through the constraint's gradient terms, decoupling near the singularity | **in part** | `ham_isSelfAdjoint`, `lamN_decoupling` (`ManyPoints`, with the coupling `ε∑d²` chosen, not derived); Gowdy derived from Einstein's equations (`gowdy_isVacuum_iff`, `asymptotic_velocity`, `points_decouple`) |
| C2 | The construction: a state space and dynamics for the metric | **open** | `continuumExistence_iff` (`ManyPoints`) restates it (`ContinuumExistence ↔ ContinuumRemaining`); the verifier found the `Isotropic` clause rejects a speed-1 field and `Interacting` admits free fields |
| C3 | The classical limit is Einstein's equations, with Newton's constant determined | **open** (classical part proved) | `einstein_dust_iff_poisson`, `newton_acceleration` (`Linearised`): Newton from the weak field, with `κ = 8πG` put in |
| C4 | The weak field: a massless spin-2 field with two polarisations | **proved classically** | `first_order_ricci`, `planeWave_null_or_gauge`, `finrank_graviton`, `spin_two` (`Linearised`); nothing quantised |
| C5 | Entropy from a count: `exp(A/4)` states | **open** | `entropy_of_action` (`AdsHole`) is the Euclidean action, not a count |
| C6 | Hawking radiation from a quantum field on the hole | **in part** | `hawking_radiation`, `hawking_limit`, `bogoliubov_normalisation` (`Bogoliubov`): the two Bogoliubov relations derived for one null coordinate in 1+1 dimensions, not the 4D field on `kerrBL` |
| C7 | Matter and the unification: Yang–Mills on a dynamical metric, and a Brandt or Hecke object carried into a 4D theory | **open** | OpenAI's `JointExistence` is on flat `EuclideanSpace ℝ (Fin 4)`; no theorem maps a Brandt object into a 4D gauge theory (YM_MAP) |

Also in the run, not tied to one item: `Friedmann` (Einstein's equations for FLRW ⇔ the Friedmann equations, `einstein_iff`;
bounces, de Sitter, the sheet swap `a ↦ 1/a`), `TwoDim` (the half-plane is Einstein, its geodesics, `waveOpC = −hypLap`, the
tile's area `π/6`), `AdsHole` (Hawking–Page from the action, `hawkingPage_action`; the AdS temperature joined to the tree's Hecke
factor, `hecke_horizon_of_einstein`).

**Where the targets meet.** Three places, each a link of both chains:
- **Ramanujan.** The arithmetic built for the shtukas (§4) is B7 for the gravity waves (`RamanujanPetersson`) and the
  spectral gap of the Brandt walks on the Yang–Mills side.
- **The class model.** The Brandt walks have a gap from Ramanujan. The step from the walks to the `ℤ⁴` lattice (`ClassDefect`)
  is open, and it is the one place a Brandt object could meet link 5 of §2.
- **C7.** Yang–Mills on a dynamical metric is the statement in which the two targets are one.

## 4. The proved inputs, and what each feeds

All in Lean, standard axioms.
- **RH, GRH, ERH.**
  - `RH.riemann_hypothesis` and `RH.generalized_riemann_hypothesis` (`lake build FinalCheck`): RH from OpenAI's ERH as ported
    (`RH.OpenAIERH.riemannHypothesis`), GRH from grh-compact's `New.grh`.
  - Alpöge's ERH on the tree's statements, by `rfl` (`RH.AlpogePortErh.erh`), and his Artin holomorphy and Dedekind's
    conjecture (`RH.AlpogePortTargets`); the two proofs on one shtuka (`RH.ProofStitch`).
  - Feeds: the waves' `L`-functions (B7: `DedekindFactor`, `WaveZerosOnLine`), every RH-equivalent door's hypothesis
    (`RH.TieOutFill`), Weil positivity at every level for `ζ`, `ℚ(i)`, `ℚ(√−3)`, `ℚ(√5)` (`RH.FieldWeilLevels`).
- **The shtuka, Ogg and Deuring line** (`RH.OggShtuka`).
  - Deuring both ways at every prime.
  - The reduction criterion an iff for `j = 8000, 287496, 54000`, and inert for `1728, 0, −3375, 16581375`.
  - `RH.ClosedPolynomial.hasse_8000`.
  - 14 of the 24 FLT inputs (`RH.FltInputs`), and Ramanujan at every prime level on its FLT inputs
    (`RH.FLTRamanujan.Levels.ramanujan_every_level`).
  - Feeds: Ramanujan for the Brandt walks (§3), and Hartnoll–Yang's level-`p` model.
- **Hartnoll's arithmetic.** BKL's four other CM epochs are points of the level-`p` model at their inert primes (`cmEpoch_end`,
  `cm28Epoch_end`). The Schwarzschild epoch and the flux corner are the algebras `(−1, −p)` and `(−3, −p)`. Feeds: the
  billiard's arithmetic, at a prime.
- **The inversion path** (`RH.InversionPath`). One inversion `r ↦ a²/r` carries:
  - the code chain's hole to Kerr's;
  - Turok's turning points to a hole's horizons;
  - the sheet swap at 167 to an edge of `brandt167`.
  The Frey curve is the sheet-swap quotient (`frey_is_sheet_quotient`), with abc, Beal and Schanuel on it. Feeds: the Kerr side
  of A3–A4 and the arithmetic of the holes.
- **Yang–Mills existence.** OpenAI's `JointExistence` (§2).
- **BSD, the rank statement** (`RH.DensityFunctional.weakBSD_rat`, `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean`). For
  every elliptic curve over `ℚ` the order of `L(E, s)` at `1` is the rank of `E(ℚ)`: OpenAI's `weakBSD`, its whole cone of 14,697
  modules compiled here. Mordell–Weil is Stoll's (`RH.MordellWeil`). From it (`WeakBSDApplied.lean`):
  - `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite (`curveL_one_ne_zero_iff_finite`, `curveL_one_eq_zero_iff`);
  - the parity of the rank: the sign of `Λ(2 − s) = w Λ(s)` is `(−1)^rank` (`sign_eq_neg_one_pow_rank`), so sign `−1` gives a point
    of infinite order (`exists_infinite_order_of_sign`);
  - with OpenAI's `EllipticRank.arithmetic`, every zero of `L(E, s)` with `Re s > 0` is on `Re s = 1` (`curveL_zero_re_eq_one`);
  - the theorems of `RH.BsdRank` and `RankJoins` that took `WeakBSD` as a hypothesis, without it; `L(E, 1) ≠ 0` for the Fermat cubic
    `y² = x³ − 432` (`curveL_fermatCubic_one_ne_zero`).
  - Feeds: the rank on the densities, `−rank E(ℚ)` as the residue of the excess (`rank_density_curve_unconditional`).

**Standing facts:**
- Three thesis axioms prove `False` (`deligne_bound`, `gramPoint_exists_unique`, `lee_yang_circle_theorem`;
  `intake/raw/thesis_lean_framework/rh_proof/lean/RHProof/`), so every theorem that uses them is vacuous.
- `RH.Euler.not_eulerProduct_converges` makes the Euler-product doors vacuous.
- `Ceiling`, `TeethFit`, `TeethContour`, `FieldWall` (`intake/raw/openai_bridge/lean/OAI/Bridge/`) still carry the retracted
  long-row penalty.
- `TowerProbe.visible_zero_le`'s `0 ≤ β` fails for the far-left zeros; `Qlevel` is centred at `Re s = 1`.
- No limit of Hecke stages or of coupled prime ferromagnets reaches `ξ` (`stages_not_tendsto_xi`,
  `coupled_primon_stages_not_tendsto_xi`).
- Distinct prime Brandt levels are not a Hecke-compatible tower; the `T₂` joins are `17 → 113`, `19 → 37`, `23 → 67`, `23 → 199`,
  `31 → 211`, and the tower that works is `167·N` (§5, 2026-11-06 and 11-07).
- No Gram of level vectors reproduces the Weil form, quadratic or linear (§5, 2026-11-14).

**The open arithmetic:**
- The split direction of Deuring for `D = −7`: the other half of `RH.ClosedPolynomial.hasse_3375` (`sorry`), and so of
  `ssRootsTwo_eq_coins`. It needs `ω² − ω + 2 = 0` or `α₇ ∘ α₇ = [−7]`, a certificate like `cm8_alpha_sq`
  (`Vendor/Whole/Dec23/DeuringBridge/CMSplit.lean`).
- The ten open FLT inputs (`intake/raw/plans_2026-12-23/flt_inputs/MISSING.md`): Deuring and the Čerednik–Drinfeld matching, the
  width balance, Eichler–Shimura, the toric part, Weil for `X_H` mod `ℓ`, the reductions mod `ℓ`.
- Rank 16: `DeligneDelta`, `DeligneBound`, `LehmerTau`, `CountCL`, `WardBalanced16` are hypotheses where used. `ShellInertia` is
  proved; an extension unramified at the shells is open, and Gross–Koblitz is not in Lean.
  - The rank-16 gap needs only `WardBalanced16` at `p` and one `D16⁺`-neighbour of `E8 ⊕ E8`: spectrum `{0, 691 t(p)}`
    (`RH.D16Rung.massGap16_of_ward`). `CountCL` fixes its value (`countCL_iff_gap`) and is `CLSpectrum` under `WardBalanced16`
    (`clSpectrum_iff_countCL`).
  - The row sums of `WardBalanced16` are proved for `E8 ⊕ E8` and `D16⁺` at every odd `p`: `d16Neighbours p` isotropic lines
    (`RH.D16Rung.kneserCount_e8e8`, `kneserCount_d16p`).
  - The counts are defined from the lattices (`RH.D16Rung.genusNbr`: lines of `L_i/pL_i` by whether their neighbour is
    isometric to `E8 ⊕ E8`), with row sums `d16Neighbours p` (`ward_rows_genusNbr`). `E8 ⊕ E8` has a `D16⁺`-neighbour at every
    odd `p` (`exists_d16_neighbour`), so the walk `rank16 genusNbr` has a positive gap and unique vacuum at every odd prime
    with no hypothesis (`massGap_lattices`). At `p = 2` too, from the lattices (`RH.D16Rung.TwoNeighbours`): each has `32895`
    singular lines in `L/2L`, and `D16⁺` is a 2-neighbour of `E8 ⊕ E8`; so the walk of the lattices' own counts has a positive
    gap and unique vacuum at every prime (`massGap_lattices_every_prime`). The first row at 2 is exact from the lattice:
    `14670` lines give `E8 ⊕ E8`, `18225` give `D16⁺` (`RH.D16Rung.count2_certH`), so `τ(2) = −24` from a count of lattices
    (`tau_two_of_lattice`). The second row is exact too: `12870` lines of `D16⁺/2` give `E8 ⊕ E8`, `20025` give `D16⁺`
    (`RH.D16Rung.count2_certD`), so the whole measured table is the lattices' own (`latNbr_two`) and `rank16 genusNbr` carries
    the lattices' counts at every prime (`rank16_nbr_eq_latNbr`). Reciprocity is proved at every prime for the lattices,
    `N_p(E, D) |Aut D| = N_p(D, E) |Aut E|`, by double counting under the isometry group, with the Aut ratio `405 : 286`
    from the table at 2 (`RH.D16Rung.recip_lattices`, `nbCount_balanced`); with Witt's classification (`WittRank16`, cited)
    it gives `WardBalanced16 genusNbr` and the gap `691 t(p)` at every prime (`wardBalanced16_lattices`,
    `massGap_lattices_691`). Witt holds for every lattice with a frame of sixteen orthogonal roots, by 2-neighbour steps
    from `E8 ⊕ E8` (`RH.D16Rung.inG_of_rootFrame`). Witt's classification is proved (`RH.WittSixteen.wittRank16`), so
    reciprocity at every odd `p` and `WardBalanced16 genusNbr` hold with no hypothesis; the root side's identifications
    have a second proof from frames (`RH.D16Rung.identifyE8E8_frames`, `identifyD16_frames`). Open: `CountCL` at odd `p`.
- Other open nodes: `Ogg`, `OggCurves`, `XiIsLeeYangLimit`, Connes–Consani N1 and N2, `jacobi_throat`, `KappaOne`,
  `ClassSetHeckeLaws`. Deuring's CM window `CMWindow.LevelOf.cm_window` is an input field (exact in Sage). `L(η)` zero-free right
  of ½ from ERH through `ζ_H = ζ_K · L(η)²` is not stated.

## 5. Register (by date)

The rule: a negative, a test or a correction goes in here the day it happens, with its receipt or Lean name; an entry comes
out when a later theorem, receipt or notes file overtakes it. Tags: **NEG** refuted or false as stated; **TEST** a numerical
test and its number; **COND** conditional on an unproved input; **FIX** an error found and corrected; **DECISION** a choice
made; **PROVED** in Lean. The receipt's `RESULTS.md` has the numbers and controls of each run.

### 2026-10-27
- NEG (`h88_os`, receipt `compute/receipts/2026-10-27_h88_os`, hint H88; entered 2026-12-24, and H88's status in
  `dag/plans/2026-10-26_hints_register.md` set the same day): the truncated form `Q^(2.5)` is not reflection-positive under `w ↦ −w`.
  - On the one-sided spans tested (34 cases at six levels) every case is indefinite.
  - Nor is it reflection-positive by construction: the archimedean term is a negative crossing kernel, and each prime-power term
    and the dual remainder is indefinite.
  - The limit `Q_η` has inertia (7, 0, 9) on `(log 46)/2`, and the cone of reflection-positive forms is closed, so no
    reflection-positive finite form (a Wilson action or another) converges to `Q_η` on that span.

### 2026-11-03
- READING, the archimedean ladder (no Lean). At rung `D` the kernel is `Re ψ(D/4 + it) − log π`, with floor `k_D(0) = −5.37,
  −3.11, −1.72, −0.72, +0.11, +0.56` at `D = 1, 2, 4, 8, 16, 24`, crossing 0 at `D ≈ 14.51`. Exactly,
  `k_{D+4} = k_D + (D/4)/((D/4)² + t²)`. So Weil's negative low end is the first few `Γ(s/2)` poles (the trivial zeros), each an
  explicit positive-definite piece. This is not a positivity: `W₁ = W_up − Σ(those pieces)`, with the primes unchanged.
- READING, Tom's mechanism (his words, then the exact reading in the record):
  - "the wick rotation and flip is the photon": the flip at `i` (Fricke `S`, order 2) is the photon. Weil's archimedean kernel
    is the (2,3,n) cusp-limit kernel minus the order-2 term (`archKernel_eq_cont_sub_order_two`).
  - "D gives you the spin axes … spin planes is (D−1)/2 and you can have half": rung `D` has zeros on `Re w = ½` and on
    `Re w = (D−1)/2`, with midpoint `D/4` (`fold_door/`). An off-axis zero `β + iγ` would occupy four lines, and the midpoint
    meets it exactly at `D = 4β`.
  - "the [111] is the line but the others sit on other spin axes in higher dimensions": each rung has three axes. ½ is the photon
    line (`ζ`), `(D−1)/2` is `ζ`'s copy, and `D/4` is the cusp forms' critical line (Δ at `D = 24`, `Re 6`). The matter axis
    merges with the photon line at `D = 2`.
  - "the monster is leech": `Θ_Leech/Δ = j − 720 = ch V♮ + 24`, `196884 = 196560 + 324` (`ladder_ring/`). Every level-one form is a
    polynomial in `Θ_E8` and `E₆` (`levelOne_generated`).
  - "colour (3) imbalanced, defect, YM mass gap": the photon is the all-ones Perron–Frobenius vector, with eigenvalue 3 at
    `ℓ = 2`. Imbalance costs the gap `(√ℓ − 1)²` at every finite level. For `ζ`'s own Weil form, the photon-free ground energy
    tends to 0 (`parity_gap`): stable but gapless.
  - "the cone involutes or is produced from the arch, kerr involuting": `θ′ = archKernel/2` (`rsTheta_hasDerivAt`), and the cones
    are the thermal correlator at the complex times `2πik/n` (`ellipticKernel_imageSum_sinh`).
  - "it converts to amplitude as we go down": at `D = 2` the matter part's positivity is a sum of squared CM amplitudes
    (Gross–Waldspurger; `amplitude_split_vendored`).

### 2026-11-06
- NEG (Sage on `m8_levels.json`, exact; Tom: "Yes, check 67 → 107"): **67 → 107 does not exist**. `T₂` at 67 has eigenvalue 2 and
  the pair `(−3 ± √5)/2`, which are absent at 107. Over all 58 FillM8 levels, under the rule that each `(T₂-factor, Fricke-sign)`
  block of `q` must occur in `q′`, only `23 → 67`, `23 → 199` (and the trivial level 13) join; nothing leaves 67, 107, 167, 199.
  Distinct prime levels do not form a Hecke-compatible tower. The join list is corrected on 2026-11-07 below.
- FIX (Tom: "putting a certificate in lean is not proving it in lean"): FillM8 Parts 5–6 (levels `167·3`, `167·5`,
  `map167_501`, `map167_501T`, `map167_835`) and the 58 levels are kernel-checked certificates of Sage data. They do not prove
  that the integers are the Brandt modules, nor that degeneracy maps are Hecke-compatible in general.
  - Proved in general, with no data: `formC_pull`, `pull_hecke`, `pull_fricke`, `toCascadeLevelC`, `scaleForm`, and the
    eigenline construction of `map23_67`.
  - The level-15 run (`gen_167x15.sage`) failed: level 5 recomputed in that run does not reproduce `l167x5.json`'s `T₂`. The
    cause was not found; it is not the field modulus.

### 2026-11-07 — the Brandt joins, recomputed (Tom: "Brandt tower joins", "Also Lean intake")
- CORRECTION (to the join list of 2026-11-06; exact, from the FillM8 integer data; computed by `scripts/brandtview.py`, shown in
  `dag/viewer/brandt.html`). Under the same criterion, decided by exact division of the Fricke-sector characteristic polynomials
  of `T₂`, the joins among the 58 levels besides level 13 are `17 → 113`, `19 → 37`, `23 → 67`, `23 → 199`, `31 → 211`, not only
  the two recorded.
  - The three added joins move `λ = −1`, `λ = 0` and `x² − x − 1`, all Fricke-even. They are kernel-checked in
    `Vendor/Whole/Nov07/Joins.lean` (9 theorems, `decide +kernel`).
  - Nothing leaves 67, 107, 167 or 199. The golden pair `x² + x − 1` is Fricke-even at {23, 67, 199} and Fricke-odd at
    {107, 167, 191, 251}.
- READING (not proved): every join starts at a level whose Fricke involution fixes every class. In the data these are exactly
  Ogg's supersingular primes 11 … 71, confirmed at all 58 levels (`plans_2026-11-18/brandt_primes/NOTES.md`) and for
  `p ≤ 9999` (`2026-12-14_ogg_shtuka`). The joins use `T₂` alone: with every Hecke operator, maps between the new parts of
  distinct prime levels cannot exist (strong multiplicity one). So a bridge that needs primes beyond 2 cannot run through
  prime-level joins; the `167·N` degeneracy maps avoid this.
- NEG (`rung_two_magic`): an LP search for a `RungMagic 2` certificate (`widen_core_of_rungMagic`) finds no `ε > 0`. It gives
  `ε = −0.383, −0.281, −0.228` at `T = 40, 60, 80`. The ℓ¹ tail constraint binds at every size, so the negative is about a
  finite, non-decaying cosine sum, not about the rung.
- NEG (`golden_split`): on even photon-free windows the golden Weil form of `ζ · L(χ₅)` has a minimum that falls 3.2–3.4× per
  level from 10 to 21 (`m(21) = 1.1e−8`, still positive). The split primes 11 and 19 do not stand out, so the gap's fall is not
  driven by single primes at these levels.

### 2026-11-08
- FIX (the formalisation; `Vendor/Whole/Nov08/WindowTowerRefuted.lean`). `RH.NaturalHodgeWiring.windowRealisation_tower` cannot
  hold as written (`not_windowRealisation_tower`; the node now states its negation). The one field that fails is `weil_eq` on
  every photon-free window of level `x`. At `x = 2` a rank count gives a nonzero photon-free window with `v 2 g = 0`, where the
  form is positive.
  - Not touched: a tower realising the form on finite-dimensional visible subspaces, or one whose Brandt size depends on more
    than `x`.
  - The natural-Hodge idea stays open with that parameter changed.
- NEG (narrow, as registered; `Vendor/Whole/Nov08/JacobianSpecZ/ThetaOrbits.lean`, `jacobian_specZ/NOTES.md`). van der
  Geer–Schoof's `h⁰` does not extend from `cℤ` to the prime circles `cℤ[1/p]` with anything new.
  - The theta sum there is not summable.
  - The exhausting chain gives `h0Ar(−log c + k log p)`, so on `C_p` `h⁰` is `h0Ar` plus the period `log p`.
  - Untested: adelic theta sums with `p`-adic coset data, shift-invariant functionals of the chain, 𝕊-algebra Riemann–Roch.
- NEG (`dedekind_transfer`, narrow): for the `ℚ(i)` form, `widen_budget`'s K2 (projection monotonicity) fails at every step
  `n = 2 … 11`. K3 (gap absorption) holds at steps 2–4 (margins 1.13, 0.65, 0.35) and fails from step 5, where the split prime
  5 enters. This concerns these two inequalities on the even Legendre basis only.
- NEG (`magic_transport_untapered`): thesis script 160's transport of the dim-8 magic function, rerun without the `u < 2` taper,
  overlaps the certified minimiser 0.995 (`x = 5`) and 0.988 (`x = 13`), not ≈ 0. So the selection rule is refuted, and 160's
  near-orthogonality came from the taper.

### 2026-11-10
- NEG (proved; `Vendor/Whole/Nov10/CoupledNoGo.lean`): no sequence of coupled prime ferromagnets converges to `ξ` locally
  uniformly on `Re s > ½` (`coupled_primon_stages_not_tendsto_xi`). Every Ising weight is at most 1, so each stage is bounded on
  `σ ≥ 4`, while `ξ` is unbounded there. Not touched: the normalised t-plane form with free constants, which is
  `XiIsLeeYangLimit`, the Lee–Yang route's remaining input.

### 2026-11-12
- NEG (`born_exact`; `RH.BornPhoton`, `Vendor/Whole/Nov12/BornPhoton.lean`). With the photon at its exact angle (its term
  `2M₀²`, the Weil form's pole term), the thesis's Born witness still does not approach the Weil form. Over Brandt levels
  101 … 3001 it grows in proportion to the dimension. A Born witness from Hecke-2 eigenvalues at one prime measures their
  average under Serre's `μ₂` (not Sato–Tate), not the Weil form.
- NEG (`breathing_ladder_2`, Part A). On rung 2 (`ℚ(i)`, `x = 2 … 20`) the two claims of the breathing reading are not seen:
  zeros are not exchanged at avoided crossings (1 of 14), and nothing jumps at the split prime 13.
  - What is seen, post hoc: the ground state locks onto the zeros of `ζ_{ℚ(i)}` one by one in increasing order and keeps them,
    as on rung 1 (Connes–Consani–Moscovici). It reads the zeros and does not constrain them.
  - Part B (POS, known): Brandt Hecke angles at `p = 2 … 13` follow Serre's `p`-adic Plancherel measure rather than Sato–Tate.
- NEG (`prolate_harmonics`). The door's states are prolate in shape (correlation ≥ 0.98 with `S₀`, `S₁`), but their band is not
  the gap below `γ₁`: it rises with the level toward `(γ₁ + γ₂)/2`.
- NEG (`sturm_commutator`). The door's form commutes with the best prolate operator no better than with its primes scrambled.
  The harmonic ordering of the states does not come from a commuting second-order operator.
- NEG (`sampled_polya`). The sampled Pólya approximant with a hard window equals `Ξ/Ξ(0)` on `|t| ≤ 10` but has roots off the
  circle (36 and 60), from the truncation. A tapered window was tried later and is worse
  (`plans_2026-11-17/leeyang_opening/NOTES.md` §C1). This is about this family, not about `XiIsLeeYangLimit`.

### 2026-11-13
- NEG as registered, P positive (`2026-11-04_weil_levinson`, the entropy canary).
  - On B-spline lag translates, positivity of `ζ`'s Weil form is "every Levinson prediction error `E_k > 0`", which holds to
    `x = 54.6`.
  - Controls that change one prime lose positivity zero to seven lags after its term enters, in either direction. The entropy
    rate gives no warning before.
  - The parity of the failure: raising the prime weights fails in the even sector, lowering them in the odd sector.
- PROVED (`Vendor/Whole/Nov13/LevinsonStep/LevinsonEquiv.lean`, `OddSectorTwo.lean`, `CrossPairing.lean`).
  - Levinson's step `statPos_iff_cross`: positivity one length up is Cauchy–Schwarz between two copies.
  - `RH.LevinsonEquiv.rh_iff_statPos`: RH ⇔ the stationary Weil form is nonnegative on every compactly supported smooth function,
    even or not.
  - With the RH root, `oddPos_of_rh` and `cross_of_rh` hold.
  - `RH.CrossPairing.weilSB_of_disjoint_kernel` writes the cross term between disjoint pieces explicitly: the pole, the trivial
    zeros and the primes.

### 2026-11-14
- NEG (`linear_gram`): no Gross Gram of level vectors linear in the window reproduces the pole-free Weil form. The distance is
  `0.49 … 0.82` over 16 candidates, two spans and three levels, and a random spectrum does as well from 20021 on.
  - The 2026-10-24 negatives (`pontryagin_index` F, `gram_dual`) stand only for their quadratic recipe, whose Gram is quartic in
    the window.
  - Gross's matrices in the record: the height Gram `heightGram_posSemidef`, the Born–height door (now read off the root by
    `RH.TieOutFill`), and the Gross lattices `RH.GrossLattice`, `RH.Gross23` (`Vendor/Whole/Nov07/`), used by nothing outside
    their files.
- PROVED (`RH.PhotonPole.tendsto_photonFunctional`, `Vendor/Whole/Nov14/PhotonPole.lean`): the photon line carries the pole.
  `X^{-1/2} Σ h(log(X/n)) n^{-3/2} σ₁(n) → (π²/6) · poleMoment h`.
- PROVED (`RH.Sections`, `Vendor/Nov14/Sections.lean`, `SectionsGrassmann.lean`, `Vendor/Whole/Nov14/SectionsStep.lean`).
  - The sections of `Spec ℤ` and the Nyman–Beurling door in the record's objects (`riemannHypothesis_of_dist_xi`).
  - The Grassmann determinant over a finite set of primes inverts the Poisson-sum map (`grass_periodized`), and its error is the
    Euler error (`euler_error_le`).
  - The sealed level kernel is the Grassmann determinant's (`Ex_eq_archKernel_sub_logDeriv`) and a sum over loops (`Ex_loops`,
    2026-11-15, `Vendor/Nov15/GrassmannLoops.lean`).
- NEG (`RH.SCount`, `Vendor/Whole/Nov14/SCount.lean`; both Connes–Consani papers read): their Riemann–Roch count for `ℤ` is not
  quadratic on the square (genus 0, additive for sums of divisors). A count with quadratic growth on the primitive part is the
  missing object.
- TEST (`ward_sections`, POS): the mean-square Ward/Grassmann convergence holds in the sections door's norm, but the
  certificate is short. A height `T` costs `P ≈ e^{2T}`, so this door decides nothing the zero computations have not.
- NEG (`step_domination_v2`): the sealed stretching step is false as a form. `W_{n+1}(g) − ½W_n(g stretched)` has least value
  `−0.366, −0.665, −0.833` at `n = 2, 3, 4` (`not_domination_of_stepForm_neg`, `SectionsStep.lean`).
- NEG (`photon_inheritance`): `λ_PF(x+1) ≥ λ_full(x)` fails at `x = 2.0 … 2.3`. Forbidding the photon costs about one level.
- TEST (`photon_lock`): the photon-free minimum is `0.63937 … 0.63988` times the full form's second eigenvalue at every integer
  level 4 to 10. The two weakest directions couple to the pole as `4 : 3` to one part in a thousand.
  - Later reading (`plans_2026-11-17/zero_side_minima/NOTES.md` §4, from overlaps, no receipt): the limit is
    `q∞ = 0.641243` from `Ξ²`'s moments, not `16/25`. `16/25` is passed near `x ≈ 10.7`, and the `4 : 3` is 0.748.

### 2026-11-15
- PROVED (`RH.IharaKM`, `Vendor/Whole/Nov15/WilsonCycles/`).
  - `trace_W_pow`: the trace of a power of the edge matrix is the sum of the Wilson loops over closed reduced paths.
  - `cycle_expansion`: `u ζ′/ζ = Σ N_k u^k`, Matsuura–Ohta (2.10).
  - `RH.WalkCounts.elemList_traces`, `elemList_getLast`: Newton's identities return the determinant. The thesis's open
    `fl-equals-det-bridge` is closed (`det_of_walkCounts167` gives `−27`).
- PROVED (`Vendor/Whole/Nov15/GoldenDoor.lean`, `Vendor/Nov15/LevelJoins.lean`).
  - `goldenRH_iff_dedekind`: `GoldenRH` ⇔ the continued Dedekind zeta of `ℚ(√5)` (times `s − 1`) has no zero on `Re s > ½`.
  - `cross_iff_sectors`: Levinson's cross inequality at `log n, log (n+1)` is exactly both sectors at level `n + 1`, pole term
    included.

### 2026-11-16
- NEG (`ward_completion`): the Ward counterterm `exp(li(x^{1−s}))` adds to the level kernel exactly the photon at weight 2 plus a
  far tail, and nothing beyond the photon on photon-free windows. With the photon at its best weight, the kernel's minimum is
  still `−3.39 … −4.96` at `x = 3 … 10`.
- NEG (`grassmann_banach`): the Grassmann approximants do not meet `BanachWiden`'s hypotheses. `hpos` fails at every
  `n = 3 … 8` already from the archimedean term alone, and the errors are indefinite.

### 2026-11-17
- NEG (`RH.GrossKeatingHeight`, `Vendor/Whole/Nov17/GrossKeatingHeight.lean`; H106): Gross–Keating intersection numbers cannot
  supply the height half of the Born–height door.
  - A Gross–Keating-type statement gives the door only the sign of its coefficients. A height half exists iff
    `‖b x g‖² ≤ weilForm x g` (`heightHalf_iff`), the RH-strength inequality at `b = 0`.
  - The thesis's "Step 4 via Gross–Keating" is a vanishing at the ramified place, not a height positivity.
- NEG (`additive_overdraft`, H105; `Vendor/Whole/Nov17/PoleWeight.lean`): the thesis's per-prime-power squares overdraw at the
  window edge by about `ψ½(x) = Σ_{n<x} Λ(n) n^{−1/2}`. Entering primes as whole Euler factors refunds nothing. A completion
  of `Ex` forces its photon weight to 2, to within `10⁻⁸ … 10⁻²⁸` by level (`weilForm_ge_of_grass_completion`, even half).
- NEG (`RH.GhostParity`, `Vendor/Whole/Nov17/GhostHost.lean`; H51): Bateman–Turok's weak ghost symmetry does not transfer to the
  Weil form. Its ghost parity is reflection in the critical line, and a window's ghost part has Krein square
  `−Σ m sinhPart²`. Weak ghost symmetry of a window is `W(g) ≥ 0` itself.

### 2026-11-21
- DECISION (Tom: "no more sealing bullshit"): no freezing, sealing or statement lock; files in `Theorems/`, `Definitions/`,
  `Vendor/` are edited and retested like any file. New Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` (`CLAUDE.md`).
- PROVED (`RH.HconvCore`, `Vendor/Whole/Nov21/Hconv/`): the deficit doors' convergence is RH and nothing less
  (`hconv_iff_rh`, `hconv_iff_coin_pays`). With the RH root it holds.
- NEG (same file): a map that sees a window only at the points `log m` cannot converge to `ζ`'s deficit on level
  `4 < y < 5` (`pointValue_not_hconv`).
- NEG + TEST (`RH.LevelPencil`, `Vendor/Whole/Nov21/LevelPencil/`): the levels' pencils, traced and summed over the levels, bound
  `ζ`'s prime sum only by about `x²` (`gz_le_of_pencils`).
- TEST (`plans_2026-11-21/exponent_lower/`): the level witness in exponent form is not a lower bound of `ζ`'s deficit.
- PROVED (`RH.ExponentLadder`, `RH.ExponentLevels`, `RH.ExponentDeficit`, `RH.ExponentEveryLevel`).
  - The ladder's doubling `t ↦ t² − 2` is a law of the exponents.
  - Summed over a level, the Hecke deficit is a point count minus Weil's lower bound (`sum_deficit_eq_points`; level 167:
    `71 = 20 − (−51)`).
  - On the FLT inputs, every rung is `2ℓ^{x/2} cos(xθ)` (`rung_every_level`).
- PROVED + COND (`RH.ClosedPolynomial`, `Vendor/Whole/Nov21/ClosedPolynomial/`).
  - `Φ₂(X, X) = −(X − 8000)(X − 1728)(X + 3375)²`, and `Φ₄(X, X)`.
  - The Hasse criteria of `j = 1728` and (2026-12-24) `j = 8000` at every prime `≥ 5` (`hasse_8000` from
    `RH.OggShtuka.hasse_f8000_iff`).
  - `j = −3375`'s criterion is `sorry` for all primes. Its inert half is `RH.OggShtuka.hasse_f3375`; the split half is §1.3's
    first item.
  - Kernel-checked at the 58 certified levels (`ClosedCerts.lean`), as are the coin formulas of rungs 1 to 3.
- PROVED (`RH.HodgeKernel`, `Vendor/Whole/Nov21/HodgeKernel/`): the Weil form is the pole-free form with the kernel of `ξ` removed
  (`weilForm_eq_H0`). `HodgeIndex` and `RelPositive` are each Weil positivity (`hodgeIndex_iff_stability`), so they hold with
  the root.

### 2026-12-13 — the Weinberg angle (receipts `2026-12-13_weinberg_walk`, `…_weinberg_phi_running`, `…_neighbour_exchange_coupling`, `…_class_gauge_bridge`)
- NEG + TEST: the thesis's `sin²θ_W = Tr(B₂(167)³)/147 = 34/147` does not run with the shtuka's dimension. The closed 3-hop
  count on `B₂(N)` takes 17 values with no drift in `N`, and 34 occurs at `N = 103, 167, 223, 271`.
- TEST + NEG: `φ⁻³ = 0.236068` is not a measured `sin²θ_W`. The alternating series `φ⁻³ − φ⁻¹¹ + φ⁻¹⁹ − ⋯ = φ/7 = 0.2311477`
  misses the Z pole by 2.4σ, below the running curve at leading log.
- TEST + NEG: the rank-16 genus's exchange flux runs 0.2293 (`p = 2`) → 0.2426, covering the measured running, but no prime
  matches.
- TEST + NEG: the one-link SU(2) coupling `β*(q)` with `r1(β*) = sech(½ log q)` is inside the Lean bounds
  (`RH.ClassGaugeBridge.couplingStar_bounds`), but `β*(2)` is not the deconfinement crossover.

### 2026-12-14
- TEST + NEG (`multi_tag`, `deep_occupation`): tags add only for separated factors (`RH.TensorPhysics.local_le_shifted_tags`).
  One phase raised to the `n`-th power carries one tag. It fails the `n`-tag test at depth wherever its slope is below `n d_p`,
  except at `(p, n) = (2, 2), (2, 4)`, where `θ^{2^j}` has slope exactly `2^j d_p`.
- TEST (`paired_rows`, POS): OpenAI's separation identity holds (`RH.TensorPhysics.separate_phases`). The pairing costs a carry
  count, the base-`p` digit sum (`pair_coeff_valuation`), so Lemma r:pairrows's constant is `c/2`.
  - Alpöge's side: his lifted period rows (`LinkS`) are the archimedean twin, with their shape proved over ℤ (`LiftAux`).
    `lift_on_windows` is open. His tree is at `Ports/AlpogeZeros`.
- NEG (`proof_stitch`, read the same day): the matter seam, grh-compact's `sphericalCompat_std` to `UnitaryHolonomy5040`, is not
  a definitions match. His theorem is for `U(n)` over a CM field containing `μ₅₀₄₀`, which cannot start from `ℚ(√−D)`.
  Gross–Koblitz holds numerically with OpenAI's `π` (`p ≤ 13`) and is not in Lean.
- TEST + NEG (`hecke_angle_law`): the one-link Wilson law equals the Hecke edge at spin ½ only, by construction; it falls below
  it by 0.28 % to 75 % at `k = 2 … 6`. The Hecke angle law is SU(2) Haar with one adjoint letter (`plancherel_ne_wilson`).
- TEST + NEG (`lepton_invariant_gaps`): 216 fixed rules on the Hecke gaps at the thesis's levels (197, 263, 349) give no lepton
  ratio within 1 %. Under Ramanujan two gaps at `q` differ by at most `coth²(η/2)` (34 at `q = 2`), below `m_μ/m_e`.
- PROVED + NEG (`RH.ShellDoor`, `Vendor/Whole/Dec14/ShellDoor/`): at most one twist mod 5040 is unramified at the shells 2, 3, 5,
  7, and the tear `ρ ⊗ χ₋₃` is ramified at 3. Fields containing `ζ₅₀₄₀` cannot fix the twist however they overlap. `ShellInertia`
  was proved later (`RH.ShellInertia.shellInertia_of_mem`, `Vendor/Whole/Dec15/ShellInertia/`).
- TEST (`moonshine_levels`, MIXED): the flip at level `N` is Aricheta's count (270 of 270 pairs). At all 64 genus-zero levels
  `N ≤ 120`, the rationality primes are those whose Fricke element commutes with the Monster's class of order `N`. NEG as
  proposed: the label `X₀(N)⁺ ↔ NA` fails at 16, 28 and 33.

### 2026-12-21
- NEG (`one_class_bound`): E8's one class, used term by term, gives only `|λ_p| ≤ N_p` (`|τ(p)| ≤ p⁴(p³ + 1)`) at the octavian
  rung, weaker than `RH.HeckeTau.tau_isBigO`. `T_p` acts through the rotations to E8's `N_p` Kneser neighbours, not on a point.
  - TEST: at `p = 3, 5`, `λ_p = p⁵ + p⁴ + p² + p + τ(p)²/p⁸` exactly.
  - The Ramanujan window is reached only through cancellation between neighbours, of size `p³ = √N_p`.
  - Not shown: that no other use of the one class gives more.

### 2026-12-24
- FIX (said in another session today, "the rank-16 mass gap depends on its `CLSpectrum` hypothesis"): the gap's existence does not.
  With Kneser's count and reciprocity at `p` the spectrum is `{0, 691 t(p)}`, positive exactly when `E8 ⊕ E8` has a
  `p`-neighbour in the class of `D16⁺` (`RH.D16Rung.massGap16_of_ward`). `CLSpectrum`, equivalently `CountCL`, gives its value
  `(1 + p + p² + p³)(1 + p¹¹ − τ(p))` (`countCL_iff_gap`, `clSpectrum_iff_countCL`).
- PROVED (`RH.D16Rung`, `Vendor/Whole/Dec24/D16Rung/`, 25 theorems): Kneser's count for the two rank-16 lattices at every odd
  prime (`kneserCount_e8e8`, `kneserCount_d16p`), from the splitting of sixteen squares over `𝔽_p` (`card_sumSq16_eq_hyp`).
- PROVED (`RH.D16Rung.Neighbours`, `D16Neighbour`, 65 theorems): the rank-16 neighbour counts defined from the lattices, and a
  `D16⁺`-neighbour of `E8 ⊕ E8` at every odd prime: along `c = (1,1,1,0,1,0,0,0 | w, 0)` with `w · w = 2p − 4` (Lagrange for
  `p − 2`) the neighbour is the reflection in `c` of a permuted `D16⁺` (`nbrOf_family`); `D16⁺ ≇ E8 ⊕ E8` by roots
  (`d16_not_e8e8`). Hence the positive gap at every odd prime (`massGap_lattices`). TEST behind the family (Sage, stdout): all
  sampled lines of this shape at `p = 3 … 23` gave `D16⁺`; lines on smaller supports gave `E8 ⊕ E8`.
- PROVED (`RH.RungCount`, `Vendor/Whole/Dec24/RungCount/`, 15 theorems): Kneser's count at every rung. A sum of `4m` squares over
  `𝔽_p` is split (`card_sumSqN_eq_hyp`), so Construction A of any binary code of length `n`, `4 ∣ n`, has `photonCount n p`
  isotropic lines mod every odd `p` (`kneserCount`): the `kneser` field of `Shtuka k` at rung `8k` (`kneserCount_rung`), for
  `E8^k`, the Golay lattice and both rank-32 lattices.
- PROVED (`RH.D16Rung.TwoNeighbours`, 65 theorems): the rank-16 neighbours at `p = 2` from the lattices. Certified bases make
  `L/2L = 𝔽₂¹⁶` with a hyperbolic form, `32895` singular lines for each lattice (`card_lines2`); the 2-neighbour of `E8 ⊕ E8` along
  `2g`, `g` a `d₁₆⁺` word outside Hamming ⊕ Hamming, is `D16⁺` (`nbr2_v2`). With the odd primes: the gap at every prime
  (`massGap_lattices_every_prime`).
- PROVED (`RH.D16Rung.TwoTable`, 68 theorems): the first row of the 2-neighbour table from `E8 ⊕ E8` itself, `(14670, 18225)`,
  equal to the measured `nbr16Two 0`. Root reflections keep a line's class (`class2_Tr`); a norm-4 vector in the class makes the
  2-neighbour the reflected lattice (`nbr2_eq_refl4`); the `135²` lines with both halves singular are one orbit, that of the
  `D16⁺` line (`not_class2_of_S8`). `CountCL` at 2 and `τ(2) = −24` from the count (`countCL_two_lattice`, `tau_two_of_lattice`).
- PROVED (`RH.D16Rung.TwoTableD`, 67 theorems): the second row of the 2-neighbour table from `D16⁺` itself, `(12870, 20025)`,
  equal to the measured `nbr16Two 1`. In the frame basis `2f₀, s, f₀ + f₂, …, f₀ + f₁₅` the roots `fᵢ − fⱼ` swap tail
  coordinates of `L/2L` (`Tr_swap`), so a line's class depends only on `(c₀, c₁, tail weight)` (`class2_congr`); 24 of the 28
  singular types hold a vector of half-norm 4 (`rep4_ok`) and give `D16⁺`; the types `(a, 0, 7)`, `(a, 0, 8)` are one
  reflection orbit with a line whose 2-neighbour is Construction A of Hamming ⊕ Hamming (`nbr2_vH`). So `latNbr 2 = nbr16Two`
  (`latNbr_two`) and `(rank16 genusNbr).nbr p = latNbr p` at every `p` (`rank16_nbr_eq_latNbr`).
- PROVED (`RH.D16Rung.Reciprocity`, 66 theorems): reciprocity for `E8 ⊕ E8` and `D16⁺` at every prime. Neighbours are
  defined intrinsically in `ℚ¹⁶` (`nbV`), carried by isometries, symmetric (`symm_nbV`) and even unimodular (`goodLat_nbV`);
  the automorphism groups are finite (`finite_stab`); the lines of `L/pL` and `L/2L` are the neighbours (`card_lines_odd`,
  `card_lines_two`). Double counting the isometries `g` with `g(D16⁺)` a neighbour of `E8 ⊕ E8` gives
  `N_p(E, D) |Aut D| = N_p(D, E) |Aut E|` (`recip_lattices`); at 2, `18225 |Aut D| = 12870 |Aut E|` (`aut_ratio`), so
  `N_p(E, D) · 2¹⁵ 16! = N_p(D, E) · 2 · 696729600²` at every prime, unconditionally (`nbCount_balanced`). With
  `WittRank16`: `BalancedAt (rank16 genusNbr) p` at odd `p`, `WardBalanced16 genusNbr`, gap `691 t(p)`.
- PROVED (`RH.D16Rung.Witt16`, 24 theorems): Witt's classification for lattices with a frame of roots. The classes
  `E8 ⊕ E8`, `D16⁺` are closed under 2-neighbours (`inG_of_mem_NbV`); frame lattices `2ℤ¹⁶ ⊆ M ⊆ ℤ¹⁶` are joined by
  2-neighbour steps (`FrameLat.inG_of_inG`), so Construction A of every doubly-even self-dual code of length 16 is one of
  the two (`FrameLat.inG`); sixteen orthogonal roots make a lattice Construction A (`exists_frameLat_of_rootFrame`). So
  `FrameRank16 → WittRank16 → WardBalanced16 genusNbr` (`wittRank16_of_frames`, `wardBalanced16_of_frames`).
- PROVED (`RH.D16Rung.IdentifyFrames`, 18 theorems): the root side's `IdentifyE8E8` and `IdentifyD16` from frames of
  roots. Integer combinations of the simple roots give sixteen orthogonal roots (`FE_frame`, `FD_frame`), so the lattice
  is `E8 ⊕ E8` or `D16⁺`; `E₈ + E₈` simple roots generate the lattice and `D16⁺`'s roots do not (`le_closure_of_e8e8`,
  `d16_roots_le`); the roots of `E8 ⊕ E8` each lie in one block, so no `D₁₆` diagram sits in it (`root_block`).

### 2026-12-25
- PROVED (`RH.DensityFunctional.weakBSD_rat`, commit `30079395d`): BSD's rank statement for every elliptic curve over `ℚ`. OpenAI's
  `WeierstrassCurve.Affine.Rat.weakBSD` with its whole import cone, 14,697 modules of `Ports/OpenaiErh`, compiled at Lean `v4.33.1`;
  the repairs changed proof lines only (`intake/raw/plans_2026-12-20/bsd_rank/NOTES.md`). `WeakBSD` is no longer a hypothesis of
  `RH.BsdRank`.
- PROVED (`Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean`, 12 theorems, commit `fcc208a35`): for every elliptic curve
  over `ℚ`, `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; every zero of `L(E, s)` with `Re s > 0` on `Re s = 1`; the sign of the
  functional equation is `(−1)^rank E(ℚ)`. The analytic step of the parity: `Λ(z) = (z − 1)^m g(z)` with `g(1) ≠ 0` and
  `Λ(2 − z) = w Λ(z)` give `(−1)^m g(2 − z) = w g(z)`, so `w = (−1)^m` at `z = 1` (`sign_eq_neg_one_pow_order`).
