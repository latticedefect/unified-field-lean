# YM_MAP — Yang–Mills, the thesis and rh-lean on one page (2026-11-11; §§7–8 rewritten 2026-12-23)

> **Status (2026-12-23).** Where the 4D mass gap stands is **§8**, current as of today. §§1–6 are of 2026-11-11 and were not
> re-checked against Lean after Tom's review of that day (claims taken from docstrings and stale notes), except the mass-gap
> and partition-function rows of §4, corrected today. For what is in Lean on the RH side use `dag/STATE.md` §4 and
> `dag/INVENTORY.md`.

Tom 2026-11-11: "write the one map", after "the notes are … not well kept or updated … and scattered". This page indexes
every file in the repository that bears on the Yang–Mills comparison and says, ingredient by ingredient, what each side
has and whether the two are joined in Lean. Lean status is what the files compile to; Sage numbers are the thesis's own
runs unless a `compute/receipts/` folder is named. The proof's state is `dag/STATE.md`; this page is the side map.

## 1. The claim the map is organised around

Tom's thesis (`intake/raw/thesis_other/experiments/sage/ch13_engagements/RH_equals_YangMills_unification_2026-05-31.md`,
`THE_GAP_precise_2026-05-31.md`): one finite operator, the Hecke operator `T_q` on the Brandt module `B(p)` (15 × 15 at
`p = 167`), self-adjoint in the Eichler weights and gapped by Ramanujan–Deligne, `Δ(q) = (q + 1) − 2√q = (√q − 1)²`. RH is
its `q = 2` (photon) reading, Yang–Mills its `q = 3` (strong) reading. The finite half is proved for both; both reduce to
one open step, the continuum assembly keeping positivity and the gap (RH: the trace identity / Weil positivity; YM: the
constructive Osterwalder–Schrader limit of the lattice theory, which the thesis takes to be the Ihara = Kazakov–Migdal gauge
theory on the Brandt graph). `RH_YM_capstone_E_equals_nu_2026-05-31.md` gives Stone's theorem (unitary evolution ⇔
self-adjoint generator) as the reason.

OpenAI's submission (§3.1) is a formal proof of a continuum-assembly step of exactly this kind, for 4D Wilson lattice gauge
theory, with no gap. The Brandt side has a gap and no 4D continuum. Nothing in either repository maps one onto the other.

## 2. Four levels — keep them apart

| symbol | indexes | where |
|---|---|---|
| `p` | the Brandt prime: the graph's vertices are the 4D lattices (ideal classes) of the quaternion algebra ramified at `p` (15 at 167) | thesis; `RH.BrandtTower p` |
| `q`, `ℓ` | the Hecke prime: the graph is `(q + 1)`-regular; 2 = photon / EM, 3 = strong | `T ℓ`, `ham ℓ` |
| `x` | the Weil level: windows on `[−log x / 2, log x / 2]`, primes `n ≤ x` | `RH.Thesis.weilForm x g` |
| `a_N`, `L_p` | YM's lattice spacing and torus side | submission Theorem 4.1 |

YM's continuum is `a → 0`, then `L → ∞`. RH's is `x → ∞`. Serre's equidistribution (cited in the thesis's
`ContinuumLimit.lean`) is `p → ∞` at fixed `q`. The thesis's Born tower ties `p` to `x` (`scaffold_born_tower_transfer`);
that tie fails on the thesis's own numbers (§6).

## 3. Where everything is

### 3.1 OpenAI's Yang–Mills submission and the group's assessment
- `intake/raw/yangmills_ym/` (yang-mills-group/YM @ 55ba9fc, identical to upstream). `docs/assessment-1.pdf` (35 pp.,
  2026-11-10). Source: `submissions/openai-20261028/submission/` (`ChallengeSpec.lean`; `Solution.lean` proves it as
  `YangMills.jointExistence`).
- **Proves** (assessment §2, §4–7): renormalised local correlations converge as `a → 0` at fixed volume (Thm 4.1; slope
  `β / log(1/a) → 11 C / (24π²)`); a subsequential infinite-volume limit by compactness (Thm 5.1; the uniform bounds come
  from reflection positivity, chessboard estimates and a transfer-operator representation); a phase decomposition
  (Gelfand, Riesz–Markov) with OS axioms and Wightman reconstruction in every phase (Thm 6.1); stress tensor and Ward
  identity (13); trace law `3 dim g / π⁴` (Thm 7.1); running coupling (Thm 7.2); OPE (20). Their kernel replay: 100,168
  declarations, standard axioms.
- **Does not** (§2 item 4, §8): uniqueness of the infinite-volume limit; **a mass gap** ("no evidence for or against");
  Wilson loops and the area law; the particle spectrum.
- Compiled at our pin, verbatim: `NNKernel`, `Vitali`, `Distribution/Tests`, `Kolmogorov`, `Compact/State`,
  `Paley/{Line,Icon,Half}` (`intake/raw/plans_2026-11-11/ym_positivity/build_ym_cluster.sh`; output in `.lake/intake_ym/`).

### 3.2 Tom's Yang–Mills Lean framework (`intake/raw/thesis_lean_framework/Framework/YangMills/`, 23 files)
- `MassGapDeligne.lean`: `Δ(q) = (√q − 1)² > 0` for `q > 1` (real algebra; Deligne cited for the band).
  `MassGapPositivityInteger.lean`: `(q + 1)² > 4q` by `decide` at `q = 2 … 17`.
- `RicciFlowMassGap.lean`, `PerronFrobenius.lean`: `B₂(167)` connected (spanning tree, `native_decide`); Perron–Frobenius
  as `axiom perron_frobenius_simple_eigenvalue`; 3 `sorry`.
- `ContinuumLimit.lean`: `munch_entropy_monotonicity`, `perelman_surgery_monotonicity`, `serre_equidistribution` are
  `axiom … : True` placeholders; `continuum_limit_mass_gap` proves only the algebraic inequality at every `q`.
- `ClayGeometricMechanism.lean` (seven layers composed), `StrongResolventContraction.lean` (α_s a Banach fixed point),
  `GlueballSpectrum.lean`, `BrandtTraceSquaredAtQ.lean` (`Tr B₂² = 50`, `Tr B₃² = 72`), β-function and QED files.
- `Framework/Bedrock/PhotonGoldstone.lean` (the photon is the kernel of `L = 3I − B₂(167)`),
  `Framework/Brandt/WalkCountVector.lean` (`NB₆ = 144`).
- `native_decide`, `axiom` and `sorry` are on rh-lean's Never list, so none of this enters as is. Its algebra is
  reproduced in rh-lean by `RH.YMDictionary.gap_pos`.

### 3.3 Tom's RH thesis Lean (`intake/raw/thesis_rh/lean_rh_final/`)
- **`RHClose/BrandtUnitary.lean`** (365 lines, no `sorry`, no axiom): the flow `U(t) = exp(−itS)` on `ℂ¹⁵`,
  `S = D^{−1/2} B₂(167) D^{1/2}`. `U_add`, `U_mem_unitaryGroup`, `hasDerivAt_U` (Schrödinger), `U_mulVec_psi` (the
  photon is the stationary phase `e^{−3it}`), **`frequency_gap`** (every cusp eigenvalue has `3 − |λ| ≥ 3 − 2√2 = (√2 − 1)²`,
  from `ClassicalRH.SharpRamanujan167.B167_cuspidal_abs_bound`, no Deligne), the heat kernel `exp(−τS₂)` with
  `heat_trace_pos`, `Wc_commute_UB` (the golden cycle commutes with the flow). The YM transfer-matrix evolution at one level.
- `RHClose/GlobalBornSquareChannel.lean` (112): the square of a Fricke-odd mode is Fricke-even, its photon load is the
  weighted norm, `T_p² = T_{p²} + p I` on every `HeckeTower`.
- `RHClose/InvolutedBornWave.lean` (766, 34 theorems): the Fricke endpoint on the complete squared Hecke wave.
- `RiemannHypothesis/FiniteBornPositivity.lean`: `bornWitness`, `axiom scaffold_born_tower_transfer`.
- `RHClose/CenteredInvolutionGap.lean`: one centred plaquette as a sum of squares (not the integrated inequality).
- Second copies of the two Born files: `intake/raw/thesis_rh/lean_flt_base/rhclose_port/RHClose/`.

### 3.4 Tom's thesis notes and Sage
- `thesis_other/experiments/sage/ch13_engagements/`: the unification note, `THE_GAP_precise`, the `E = ν` capstone;
  receipts 97–110 (97: Eichler self-adjointness of `H = 3I − B` read as OS-3), 100 (one Ramanujan spectrum for RH and YM),
  105, 132 (RH and YM at `q = 2, 3`), 128 (Goldstone protection), 129 (Elser–Sloane positivity descent), 171 (Borcherds to
  Ihara).
- `thesis_other/experiments/sage/ch10_lagrangian/02_ihara_zeta_partition_function.sage`: the Bass determinant of `B₂(167)`,
  walk counts, `NB₆ = 144`; Ihara = Kazakov–Migdal = primon gas cited (Matsuura–Ohta; Hartnoll–Yang), not computed.
- Strong sector `C_A = 3`, `β₀ = 11` (ch09); `thesis_other/07_mass_spectrum/sage/68_elser_sloane_mass_gap.sage`;
  `thesis_other/experiments/sage/ch04_substrate/243_os2_isotropy_bound.sage` (E8 a 7-design, at OS-2).
- `thesis_rh/sage/307_born_witness_vs_weilform_transfer.sage`, `307b_transfer_negative_verification.sage`, `376_…`,
  `377_born_periodized.sage` (Born witness against the Weil form); `344_golden_tower_born_frame.sage`. Outputs in
  `thesis_rh/sage/_out/`.
- `thesis_other/notes/turok_send/email.md` §4: the Krein space `Π₇` at 167, `U(t)` Krein-unitary. `notes/wilson_action.md`
  is empty.

### 3.5 rh-lean, sealed
- `RH.BrandtTower p` (`Definitions/Def_RH_BrandtTower_Tower.lean`): Hecke family, Eichler self-adjointness `eichler`, photon
  law `photon_eigen`, Ramanujan at every prime `ramanujan` (Deligne, an input field), the level involution.
- `RH.KreinLanger`: `ham_selfAdjoint_ip`, `ham_photon`, `ham_cusp_bounds`, `ham_comm_T`, `ham_comm_W`, `kernel_posSemidef`
  (an orbit's time kernel is PSD in the Eichler metric), `kernelMat_stationary` (it depends on time differences only),
  `eichlerRealisation_posSemidef`, `windowPositive_of_eichlerRealisation` (an Eichler realisation of the window form gives
  window positivity), `pencilRealisation_card_negEigen_le_one`. `intake/raw/thesis_rh/BRIDGE_RECORD_2026-10-21_to_25.md` §7.12.15 (2026-10-25): this is
  BrandtUnitary's flow and the thesis's Krein space carried to every level, with the RH index `κ ≤ 1`.
- `RH.LocalWeil.pen_frickeOdd_nonneg`, `pen_add_photon_nonneg`; `RH.FillM8.BrandtCert.lap_gap_two` (the gap at `ℓ = 2` on
  certified levels); `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves` (Weil positivity for `1 < x ≤ 7/2`).

### 3.6 rh-lean intake, 2026-11-11 (`intake/raw/plans_2026-11-11/`; each folder has `NOTES.md` and a `.out`; all standard axioms)
| folder | Lean | role here |
|---|---|---|
| `vitali_leeyang/` | YM's `Vitali` verbatim; eleven Lee–Yang doors with convergence split into `hbd` (local bounds) and `hseg` (one segment) | YM's limit tool on our limit doors |
| `ym_dictionary/` | `RH.YMDictionary.finite_massGap` on every `RH.BrandtTower` (from the `ramanujan` field); a ten-row dictionary | Jaffe–Witten's `σ(H) ⊂ {0} ∪ [Δ, ∞)` on the Brandt side |
| `ihara_km/` | `RH.IharaKM.extended_ihara` (Matsuura–Ohta (2.11)), `gKM_det_eq_ihara`, `gKM_unitary` on an abstract graph | the thesis's Ihara = KM, as integrands |
| `ym_positivity/` | the YM cluster compiled; `RH.YMPositivity`: Weil kernel as `NNKernel`, unconditional for `x ≤ 7/2`; `rh_of_realisations`, `rh_of_brandt_realisations`, `rh_iff_gram_gt_seven_halves` | YM's positivity language on the Weil form |
| `e8_4d/` | `RH.FourD`: Hurwitz shells give the photon law; `ℤ⁴` star anisotropic at degree 4, Hurwitz star at 6 | the 4D lattice behind the Brandt vertices |
| `hurwitz_wilson/` | `RH.HurwitzWilson`: 24 links, triangle plaquettes, reflection; crossing Boltzmann weight an `NNKernel` | a Wilson action on the Hurwitz lattice |
| `born_floor/` | `RH.BornFloor`: `2 (∫ g)² ≤ bornWitness` for `qp1 > 1` | the thesis's Born tower against the Weil form |

## 4. The dictionary

| ingredient | YM submission | thesis | rh-lean | joined in Lean |
|---|---|---|---|---|
| finite lattice | Wilson theory on the 4D torus, Haar links (`YM.Wilson.law`) | Brandt graph `B_q(p)`; its vertices 4D lattices | `RH.BrandtTower`; Hurwitz lattice (`hurwitz_wilson`, `e8_4d`) | no gauge theory on the Brandt graph |
| partition function | Wilson `Z` | Ihara zeta = KM = primon gas (`02_ihara…sage`, cited) | `RH.IharaKM` (abstract graph); local Ihara factors (`RH.EsTower.ihara_root_on_circle`, `RH.WilsonPencil.pencil`) | on the Brandt side integrands only: the Brandt graph is not an `IharaKM.Graph`, no Gaussian or Haar integral; for Wilson's SU(2) in 2D the Haar integral over the torus is Migdal's sum (`RH.MigdalJoin.migdal_torus`) |
| transfer matrix / evolution | OS Hamiltonian from reflection positivity; transfer operator in the bounds of Thm 5.1 | `BrandtUnitary`: `U(t)`, heat kernel, at 167 | `RH.KreinLanger` flow at every level (`kernelMat_stationary`, `kernel_posSemidef`) | no YM transfer operator applied to a Brandt object |
| positivity at the cutoff (OS-3) | `YM.Slice.reflected_positive`, `NNKernel` | receipt 97; `S2_167_isHermitian` | `ham_selfAdjoint_ip`; `YMPositivity.gram_nnKernel`, `weilKernel_nnKernel_le_seven_halves`; `HurwitzWilson.crossing_boltzmann_nnKernel` | yes, in intake: YM's `NNKernel` on the Weil kernel and on the Hurwitz crossing weight |
| vacuum, Ward identity | Ward identity (13): stress flux generates translations; unique vacuum per phase | photon = Eisenstein vector, the stationary phase `e^{−3it}`; `PhotonGoldstone` | `ham_photon`, `photon_eigen`, `YMDictionary.ham_kernel`, `FourD.hurwitz_shell_odd` | different identities (translations vs a fixed zero mode) |
| **mass gap** | none | `BrandtUnitary.frequency_gap` (167, proved); `MassGapDeligne` (algebra); `ContinuumLimit` (placeholders) | `ham_cusp_bounds`, `YMDictionary.finite_massGap` (from `ramanujan`), `FillM8.BrandtCert.lap_gap_two` | the finite Brandt gap; the 2D SU(2) gap at every coupling (`YMCentre.Toy2D.toy2D_vacuum_gap_unconditional`); in `ym_gap` the 4D lattice gap at strong coupling only; no gap of the 4D continuum theory (§8) |
| Euclidean invariance | §6.3: Ward identities, multi-plane reflection positivity; `ℤ⁴` symmetries | E8 7-design, Elser–Sloane (Sage 68, 129, 243) | `FourD.cubic_not_isotropic_four`, `hurwitz_moment_four`, `hurwitz_not_isotropic_six` | geometry only |
| Casimir, `β₀` | `YM.Gauge.casimir`; slope `11 C / (24π²)` | `C_A = 3`, `β₀ = 11`; `Framework/YangMills` β-function files | SL₂ Casimir only | normalisations not compared |
| asymptotic freedom | Thm 7.2 | receipt 239 (Ricci surgery raises the gap) | none | — |
| indefinite structure | none: positive at every cutoff | Krein space `Π₇` at 167 (Turok email §4) | `pencilRealisation_card_negEigen_le_one` (`κ ≤ 1`: the photon the one negative square) | — |
| **the limit** | Thms 4.1, 5.1, 6.1 | `ContinuumLimit` (`True` axioms); `scaffold_born_tower_transfer` (axiom) | `windowPositive_of_eichlerRealisation`; `rh_iff_gram_gt_seven_halves` (the limit statement is RH); Vitali doors | open on our side; theirs proved without a gap |
| tools | `NNKernel`, `Vitali`, `Kolmogorov`, Riesz–Markov, `Paley.supports` | — | compiled at our pin; `NNKernel` and `Vitali` in use | — |

## 5. Not joined, each a possible build

1. **`B₂(167)` as an `RH.IharaKM.Graph`**: `extended_ihara_regular` at the real graph, checked against the thesis's
   `02_ihara…sage` Bass determinant.
2. **`BrandtUnitary` against `KreinLanger`**: `BrandtUnitary` is the level-167 case of the sealed flow. A
   `RH.BrandtTower 167` instance would need every field, including `ramanujan` at every prime; the thesis has the bound at
   `ℓ = 2` (`SharpRamanujan167`). `frequency_gap` itself is the concrete gap `finite_massGap` assumes.
3. **`GlobalBornSquareChannel`, `InvolutedBornWave`, receipt 344**: read into nothing.
4. **The bridge, twice.** The sealed `windowPositive_of_eichlerRealisation` (2026-10) and the intake
   `rh_of_brandt_realisations` (2026-11-11) are the same idea in two languages; neither has a realisation to apply to.
5. **Reflection positivity as a measure statement** on a Hurwitz torus (`hurwitz_wilson` has only the crossing weight).
6. **`Framework/YangMills`** would have to be rebuilt without `native_decide`, axioms and `sorry`.

## 6. Negatives on this map

- **Born tower**: `307b` (2026-09-11) finds the photon floor `2 ĝ(0)²` at 105 and 19,953 times `weilForm` (`x = 2, 11`);
  `307`, `376`, `377` find `bornWitness / weilForm` from 10² to 10⁶. With `RH.BornFloor.weilForm_ge_of_born_tower`,
  `scaffold_born_tower_transfer` fails along real Brandt towers (thesis numbers, not an rh-lean receipt).
- **Golden Born frame**: `344` fails its one-eighth test in all 17 recorded tests.
- **Pencil Gram vs the Weil form**: `compute/receipts/2026-10-27_link5` (pencil Gram 0.60–0.96 from `Q_η`; 2–4 negative
  squares against at most one).
- **`THE_GAP_precise`'s three witnesses**: level-167 cusp L-functions are not ζ (receipt 73); ζ is in the photon
  sector, where Deligne says nothing (101); the bare continuum throat has no self-adjoint dynamics (Amsel 0906.2376).
- **Free Brandt levels add nothing**: `intake/raw/plans_2026-11-01/span/SPAN_AUDIT.md` T13, sealed `RH.Span.free_scale_match_iff`.
- **Prime stages never converge to ξ**: `intake/raw/plans_2026-11-10/coupled_nogo/CoupledNoGo.lean`.
- **The window tower's realisation field**: `intake/raw/plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean`.

## 7. Open inputs

- **rh-lean**: realisations of the windows whose Gram kernels converge to the Weil kernel at every level above `7/2`
  (equivalent to RH, `rh_iff_gram_gt_seven_halves`; RH itself is closed in the tree, `dag/STATE.md` §1); Vitali's `hbd` and
  `hseg` on the Lee–Yang doors.
- **4D Yang–Mills**: the mass gap, and uniqueness of the infinite-volume limit. Neither is proved in any source read here.
  Where the gap stands: §8.
- **Thesis**: the continuum-assembly lemma in both readings.
- **Between them**: no theorem in either repository maps a Brandt object into a 4D gauge theory, or a 4D gauge theory's
  transfer matrix onto the Brandt operator. In `ym_gap` this is the class model: `ClassTimeInput` is false for `SU(N)` (`RH.FixedNetwork.no_fixed_network_su`, joins §842), `ClassBlockInput` carries no number theory.

## 8. Where the 4D mass gap stands (written 2026-12-23, brought up to 2026-12-29)

Tom, 2026-12-23: "update the notes on where we are with YM". This replaces the entry of 2026-11-15, which stopped at
`OneScaleInequality`. Read for it: `ym_gap`'s `Challenge.lean`, `dag/ROUTES.md` (generated 2026-11-27), the route tables and
last rows of its `PLAN.md`, and the statements named below. **Nothing of `ym_gap` was rebuilt**, so its counts and
"proved" are its own record.

### 8.1 Where the work is

- **`ym_gap`**: `github.com/latticedefect/ym_gap`, `master` at `8fa511155` (2026-11-28, the only branch). A local
  clone at that commit is in `.lake/ym_gap` (510 files in `YMGap/`; not built at our pin). Its pin is Lean 4.32.0, Mathlib `81a5d257`; it contains OpenAI's submission and builds on it.
- **In this repository**: 306 of its `YMGap/` files at that commit, in `intake/raw/ym_gap_wick_2026-12-14/YMGap/`, not built at
  our pin. Not among them, of the files cited below: `Challenge`, `NoLongRange`, `LeeYangBase`, `StrongSlice`, `StrongAnimals`,
  `TripleJoin`, `ShellDrop` (read on GitHub). Smaller copies:
  `plans_2026-11-15/ym_krein_pencil/`, `plans_2026-11-17/ym_gap_newer/`.

### 8.2 The target and the one open statement

- The target is `JointExistenceWithGap`: OpenAI's `JointExistence` with `HasMassGap Δ` added. Existence is their theorem.
- The open statement is `WordLossContraction` (`YMGap/Challenge.lean`). For every family carrying their data `Final` there
  are a time step `s > 0` and `κ < 1` such that, for each single word `W`, with `C(t)` its reflected two-point function in the
  mixed state and `D_k = Re C(ks) − Re C((k+1)s)`, `D_{m+1} ≤ κ D_m` at arbitrarily late `m`.
- `OneScaleInequality → OneScaleGap → MixedWordDecay ↔ WordLossContraction → JointExistenceWithGap`, each arrow proved there.
  Uniqueness of the vacuum is no longer needed for the gap (`jointExistenceWithGap_of_gap`).

### 8.3 The routes

Its map lists 12,102 theorems in 510 modules and 149 doors to the target. A door is a theorem with an open input, so the
number of doors is not progress on the gap. The live ones meet in three places (`PLAN.md`, 2026-11-23):

1. a gap of one transfer step of their theory (`WordLossContraction` and its symmetry sectors);
2. the defect of the torus at its own period decaying, at connected groups;
3. their renormalisation group carried from the reference coupling down.

**Refuted there, so the doors from them prove nothing.** Asked of every simple group, `SO(3) × ℤ/2` (two components) breaks
the own start, the period rate and the level count (`TwoComponent.not_ownStart`, `PeriodRateRefuted.not_periodRate`,
`LevelCount.not_levelCount`), and with them the mixing, iteration, split and directional forms (`not_mixingByGroup`,
`not_iterationByGroup`, `not_referenceIterationByGroup`, `not_familySplitStart`, `not_familyDirectionalStart`),
`not_shellDropByGroup` and `not_rungsReferenceByGroup`. `FamilyScalarCentreHalves` is false too. `ROUTES.md` still prints such
inputs as "hypothesis". The connected-group forms are live; groups with several components need `ComponentsTerminal`.

### 8.4 What is proved at each end

| where | result | Lean |
|---|---|---|
| 2D, SU(2), every `β > 0` | a gap of the transfer on the cylinder of circumference `L`, at least `L·(4/β)(1 − 2/β)` | **in this tree**: `YMCentre.Toy2D.toy2D_vacuum_gap_unconditional`, `toy2D_mass_lower` (`#print axioms` of the first on 2026-12-23: standard) |
| 2D torus, SU(2) | the lattice integral, its continuum limit, its transform `Γ(s)ζ(2s)` | **in this tree**: `RH.MigdalJoin.migdal_torus`, `RH.YangMillsTheta` |
| 2D closed surfaces of genus `g`, SU(2) | the lattice sum, its continuum limit, its transform `Γ(s)ζ(2s + 2g − 2)` | **in this tree**: `RH.YangMillsTheta.genusZ_hasSum`, `tendsto_genus`, `mellin_ymGenus` |
| 4D torus, SU(2), every `β > 0` | the partition function as a sum over fluxes through the faces; one flux round each cube; Clebsch–Gordan where cubes meet at a face. No gap | **in this tree**: `RH.CubeGlue.flux_sum`, `cube_flux`, `four_cubes` |
| 4D torus, SU(N), every `β` | the partition function as a sum over lines of colour and anticolour; colour conserved modulo `N` at every link; for SU(3) one colour round each cube, three equal colours meeting at a face. No gap | **in this tree**: `RH.ColourGlue.colour_sum`, `colour_conserved`, `colour_cube`, `baryon` |
| 4D, strong coupling | the infinite-volume gap and clustering for `\|β\| < log(64/63)/4 ≈ 0.0039` | `ym_gap`: `LimitGap.limit_has_gap`, `TimeClustering` |
| 4D, strong coupling | a gap of the transfer spectra with one rate on every large torus, for `18 tanh β < 1` (`β < 0.0556`) | `ym_gap`: `StrongSlice.sliceRatio_strong` |
| 4D, strong coupling | the area law for Wilson loops, for groups with a scalar centre element of prime order, while `121²(e^{2β} − 1) ≤ 1/2` (`β ≤ 1.7·10⁻⁵`) | `ym_gap`: `StrongAnimals.wilson_rect_area_law` |
| 4D, `SU(N)`, each side `L`, `β ≥ 0` | the transfer operator has a simple top eigenvalue and a ratio `r < 1`, `r` depending on `L`; the partition function is `∑ λ_i^L`, `λ_i ≥ 0` | **in this tree**: `RH.TransferOperator.transfer_hasRatio`, `transfer_spectrum_nonneg` |
| 4D, SU(2) at `0 ≤ β ≤ 11/25`, SU(3) at `0 ≤ β < 9/40`, every `SU(N)`, `N ≥ 4`, at `0 ≤ β < N²/40`, every side `L ≥ L₀` | one spectral ratio for every volume, and the one box: the widest range proved here (2026-12-31; SU(2) 2026-12-29) | **in this tree**: `RH.CurvatureGap.gap_ranges`, `uniformGap_curvature`, `smallBox_curvature`, `RH.PatchWide.uniformGap_wide`, `smallBox_wide`; before it SU(3) to `3/20` and `N ≥ 4` to `1/6`, `RH.SU3Floor.uniformGap_three_twentieths`, `uniformGap_sixth` |
| 4D, every `SU(N)`, `N ≥ 2`, `0 < β < N²/24`, `2R ≤ L`, `T ≤ L` | the area law: the Wilson loop `R × T` is at most `(N^{3/2}/(N²/(4β) − 5)^R)^T` (Cao, Nissim and Sheffield's theorem, arXiv:2509.04688) (2026-12-31) | **in this tree**: `RH.CurvatureGap.wilson_loop_area` |
| 4D, every `SU(N)`, `0 ≤ β < N²/40`, every slab | Poincaré's inequality for the heat-bath variances, share `(N/2 − 20κ)/(N/2 − 6κ)`, `κ = β/N` (2026-12-31) | **in this tree**: `RH.CurvatureGap.poincare_every_box` |
| 4D, SU(3) at `0 ≤ β < 3/16`, every `SU(N)`, `N ≥ 4`, at `0 ≤ β < N²/48` | the same, on Shen, Zhu and Zhu's published decay of correlations as a named statement (2026-12-30); the row above no longer needs it | **in this tree**: `RH.FiveProved.gap_ranges_with_szz`, `smallBox_ranges_with_szzEnds` |
| 4D, `SU(N)`, small coupling, every side `L ≥ 1` | the transfer operator has the ratio `40(1 − e^{−4β})`, the same at every volume; below `1` for `0 ≤ β ≤ 1/160` | **in this tree**: `RH.TransferOperator.transfer_hasRatio_rate`, `uniformGap_small` |
| 4D, `SU(N)`, `β ≥ 0`, **from one box** | if `1 − Z(2L₀,2L₀,2L₀,2L₀)/Z(L₀,2L₀,2L₀,2L₀)² < 1/80` for one `L₀ ≥ 2`, one ratio `e^{−δ}` at every side `L ≥ 2L₀`; the box holds for `β < 1/245760` | **in this tree**: `RH.OneBox.uniformGap_of_box`, `uniformGap_strong` |
| 4D, one finite torus, any `β` | a gap that falls to 0 as the slice grows | `ym_gap`: `TripleJoin.slicePoincare_finite_volume` |
| 4D, `SU(N)`, large `β`, **from a cube bound** | on Alpöge and Sussman's cube bound for their partition function (a named hypothesis; at `SU(N)` it is proved to be `boxZ`), the finite-size correction on one torus of side at most `e^{cβ}` is bounded uniformly in `β`; a bound small enough gives one mass per block of their passage scale (2026-12-28) | **in this tree**: `RH.CubeExcess.Theirs.cubeZ_su_eq_boxZ`, `boundedExcess_of_theirs`, `RH.CubeExcess.gap_of_passage`; along a family that follows their running, `RH.YMLight.physicalBox_of_passageAlong`, `ym_mass_gap_su3` (existence with a mass gap at SU(3) from Tom's door and `K n⁴ < 1/1280`), `physical_gap_of_passage` (2026-12-29); their constant read (`2B + log 2 + 2E + H(1 + log x)` per block, extensive, join 253), the input restated as the fluctuation part of `log Z` settling faster than `n⁻⁴` with the vacuum part's `n⁻⁵` kept: `RH.YMLight.cubeDefect_le_of_split`, `physicalBox_of_split`, `ym_mass_gap_su3_of_fluctuation`; for SU(2) the descent from the passage, at most `4P + 8 log P + 118` Migdal–Kadanoff steps to the flat end (`RH.YMLight.descentSteps_le`, `descent_flat`, `physicalBox_of_descent`, `physical_gap_of_descent`), open at the junction and at each step's `Purer`; the junction is the free energy of the true theory over the weight superadditive in the period (`RH.YMLight.junction_iff`; per-site sandwiches cannot give it, `slack_of_sandwich`), and with Wilson's weight at `P` a compression `P_β(ℓs) ≤ P_P(s) + η`, so the hypothesis splits into that compression along the family and `WilsonDescent P` at one coupling, which gives the uniform gap at `P` (`uniformGap_at_passage`, `physical_gap_of_compression`); run to the flat end those steps are false, since below `a = 1/16` Migdal–Kadanoff outruns the true theory (`RH.YMLight.mk_outruns_iff`, `not_purer_strong`, `not_purityStep_of_rates`), so the chain stops at the crossover with any end box (`WilsonStop`, `physical_gap_of_stop`); SameTable's box defect is PurityStep's for every weight (`RH.YMLight.defB_eq_defW`), the end is proved at the tree's entry (`uniformGap_of_steps_to_entry`), and every long chain into the collapse is false for a theory with a finite mass (`near_mkIter`, `eventually_not_purer_chain`, `not_wilsonDescent_of_mass`); the slab-loss forgetting made local gives the box from slab losses with both ends held (`RH.YMLight.slab_forget_one`, `defB_le_of_forget`, `eventually_defB_small_of_endLoss`); for Wilson's SU(2) weight those losses hold with both ends held up to `β = 2/5` (`endLoss_wilson`), so `SmallBox 2 β` there (`smallBox_two_fifths`); Wilson to Wilson, the passage compression needs only `SmallBox 2 P` at the passage coupling, which TwistedTorus's step on the window `(2/5, P]` gives (`RH.YMLight.good_at_passage`, `physicalBox_of_passage_box`, `physical_gap_of_run`); the compression above the passage is a matched Wilson chain (`compression_of_chain`, `physical_gap_of_matched`), whose fall must run with the two-loop coupling (`not_matched_oneLoop`) |
| 4D, `SU(N)`, every `β > 0`, a twist | what it costs is the commutator of its turn with the relative colour, nothing for light; its current has Gaussian tails. No gap: light has the same ceiling (2026-12-28) | **in this tree**: `RH.CarriedColour.swap_price`, `light_balanced`, `carried_ceiling` |
| 4D, SU(2), `β ≥ β₀(l)`, on `(ℤ/l)² × ℤ/a × time` with one unit of flux through the fixed small torus | one ratio for every long side `a`; in each electric flux sector `e^{−(log 2)/L₀(l)}`, whatever `β` | **in this tree** (2026-12-29): `RH.TwistedTorus.twisted_torus_gap`, `twisted_torus_uniform` |
| 4D, SU(2), large `β`, **from the doubling step** | on `DoublingStep ε` (open: from side `l` to `2l` of the twisted torus at one length `a(β)`, one unit of flux on each side, the last unit costing at most `1/400`), the gap in every volume and in the units of the continuum. With `a` fixed the step is false at large `β`, as for free coloured waves | **in this tree** (2026-12-29): `RH.TwistedTorus.gap_of_doubling`, `gap_of_doublingStep`; the test `step_breaks`, `length_grows`; the steps proved up to `l ≤ c β^{1/66}`: `steps_growing`, and the gap from the later ones: `gap_of_late_steps` |
| 4D, SU(2), every `β`, **from one step at a falling coupling** | on `RunStep b β₁` (a twisted box that passes at `β − b` gives one twice as large that passes at `β`; proved for `β ≤ 2/5` at one small `b > 0`, `step_two_fifths`, and open above): at any `b > 0` from `2/5` on, one gap in every volume at every `β`; at the rate `b` from some `β₁` on, a gap in the units of a spacing `≤ C 2^{−β/b}`, which the two-loop spacing is not at the true rate, by a power of `β` (`RH.YMLight.fixed_rate_unbounded`). For the electric flux of compact light the step is false at every rate | **in this tree** (2026-12-29): `RH.TwistedTorus.run_gap`, `run_two`; the test `light_no_run`, `never_good`; the flux is free: `good_iff_small` |
| 4D, every `β ≥ 0`, **from the action difference of one box** | on `ActionBound N K` (open: on a box at the edge of passing, the mean action of the box twice as long is at most `K` above twice that of the box): for SU(2) with one `K` from `2/5` on, and for every SU(N) with one `K` on each bounded range from `1/14` on, one gap in every volume at every `β`. On a bounded range it is the same as a small box at every coupling | **in this tree** (2026-12-29): `RH.ActionBound.gap_of_bound`, `gap_of_local_bound`, `bound_iff`, `no_box_breaks` |
| 4D, every `β ≥ 0`, **from the action of one state** | on `LowestBound N L r β` (open: the lowest excited state on the slice of side `L` has in each time step at most `r` times its mass less action than the vacuum): for SU(2) with one `r` from `2/5` on, and for every SU(N) with one `r` on each bounded range from `1/14` on, one gap in every volume at every `β`; with `r = −ε'/ε` a gap in the units of the spacing `ε` | **in this tree** (2026-12-29): `RH.StateAction.gap_of_lowest`, `gap_of_lowest_su`, `mass_in_units`, `continuum_of_lowest`, `twoLoop_of_lowest`; the abstract form `lowest` |
| A self-similar lattice of links (sixteen plaquettes to a doubling), every `β ≥ 0` | the doubling is exact; SU(2) forgets its edge with an area law, `σ ≥ log 2 · 4^{−(4β + 8 log β + 59)}` for `β ≥ 1`; light on a line does not. Not `ℤ⁴`: cubes do not close | **in this tree** (2026-12-29): `RH.FractalFabric.cell_exact`, `forgets_all`, `area_law`, `light_remembers` |
| The same with rings of closed cubes that carry no turn | a ring never helps SU(2) to forget, at every coupling and in every compact group; light does not see it; to leading order it gives back `1/144` of a unit | **in this tree** (2026-12-29): `RH.FractalFabric.ring_le`, `ring_light`, `ringed_stiffer`, `ring_gives_144` |
| The same question on `ℤ⁴`: which links take stiffness and which give it back | the links off the sheet give back and never take, SU(2), every coupling and volume; to leading order `1` part for each direction against `24` for the sheet. The size at a finite coupling is **open** | **in this tree** (2026-12-29): `RH.OffSheet.heavy_le`, `walls_le`, `off_sheet_split`, `taken_gt`, `balance_iff` |
| Is a steady flux a resting place, and which states decide the drift | no: the word `0000` of the cell has a level below zero, one for each unit of flux; the drift of a code of states is the weight on the cell of the words it lacks. What the flux becomes is the next row | **in this tree** (2026-12-29): `RH.FluxWords.below_iff`, `one_glug`, `word_same`, `code_drift`, `dual_drift`, `drift_zero_iff` |
| What becomes of a steady flux | it drains evenly to nothing and leaves a sign on one face of each parallel sheet if its units are odd; the field left is the twisted torus's, with a gap at weak coupling on a fixed torus. What the sign costs at a finite coupling on large blocks is **open** | **in this tree** (2026-12-29): `RH.GlugRest.settles`, `rest_faces`, `area_le`, `light_holds`; `RH.TwistedTorus.twisted_torus_gap` |
| What two crossed units of flux cost, which cannot drain | between `2` and `π²` of action for every size of the block, and `π²` in the limit of large blocks; so from some size on a weight of at most `e^{−(π² − ε)β}` at every coupling. That clogs make the gap is **open** | **in this tree** (2026-12-29): `RH.ClogLimit.clog_limit`, `clog_low`, `clog_rate`, `odd_flux`, `charge_le`; `RH.Clog.clog_between`, `floor_of_point`, `clog_weight`; `RH.TwinObjects.hard_floor` |
| How that weight changes from `L` to `2L` | at a fixed `L` it falls like `e^{−e(L)β}` and no factor is kept at every doubling; counted, it grows from side `2` to `4` below `β ≈ 3.3`. That it grows from about `L = 1.6 β^{1/4}` on, up to where clogs are common, is **open**: it needs a cube bound for the boxes with flux | **in this tree** (2026-12-29): `RH.ClogStep.count_rate`, `doubling_falls`, `RH.ClogStep.no_uniform_step`; `RH.CubeExcess.CubeBoundAt` (no flux) |
| What gives the flux string its cost | the parity of the clogs on the sheet it sweeps, and nothing else; at every coupling the cost is at least `e^{−2βN₀N₁}` for each unit of area, `N₀N₁` the area across the string. With the thick clog's price, so that `N₀N₁` may grow, it is **open** | **in this tree** (2026-12-29): `RH.ClogString.string_is_parity`, `string_area`, `grid_string`, `string_price` |
| The same when the block gets thicker | with one unit of flux through the short sheet the cost for each unit of area is at least `c₀(l) e^{−461β}` for `β ≥ β₀(l)`: the rate does not grow with the thickness `l`. That `β₀(l)` follows the running of the coupling is **open**, and is the gap | **in this tree** (2026-12-29): `RH.ThickClog.thick_area`, `thick_cost`, `area_of_clog`, `tile_rigid`, `trial_cost` |
| 4D, every `β ≥ 0`, **from no zeros in the coupling** | on `NoZeros N b B δ` (open: the boxes `a × (2a)³` and `(2a)⁴` have no zero of the partition function within `δ` of the real couplings, `δ` for each `B`; proved for `B < 1/18`, `RH.GapStrip.noZeros_base`, for SU(2) for `B < 11/25`, `RH.GapToStrip.noZeros_su2`, for SU(3) for `B < 9/40` and SU(N), `N ≥ 4`, for `B < N²/40`, `RH.CurvatureGap.noZeros_ranges`, 2026-12-31): one gap in every volume at every `β`, for every SU(N). With `RunBound` past `β₂` (open: the cost of the box follows the rate of the spacing) a gap in physical units on every large torus, and with ym_gap's door existence with a mass gap at SU(3). It should fail for `N ≥ 5` and for compact light | **in this tree** (2026-12-29): `RH.ZeroFree.gap_of_noZeros`, `gap_su2`, `gap_in_units_su2`, `start_to_finish_su3`; after ym_gap's `VitaliDoor` |
| 4D, weak coupling, every volume | **open** | — |

OpenAI's family runs at couplings above `650000`. The 2D gap says nothing about 4D.

### 8.5 The last attack (2026-11-27) and its four inputs

`LeeYangBase.jointExistenceWithGapConnected_of_leeYangBase` gives the target at connected groups from
`FamilyLeeYangBase`. Its inputs, all open, with `bar` the family's one reference coupling:

| input | says |
|---|---|
| **`FoldTrajectory.RatioBaseAt`** | at `bar`, on every torus of large side, every transfer ratio off the vacuum is at most `e^{−δ₀}`, one `δ₀` for all of them |
| `FoldTrajectory.RatioCompressionAt` | one block of their schedule divides the log of that ratio by at most the block |
| `HalfPeriodDoor.HalfTrajectoryCompressionAt` | the half-period defect does not grow down their levels, up to a decaying correction |
| `LeeYangBase.DoublingBoundAt` at `bar` | the cube's doubling defect stays bounded on large tori; bounded only, which its docstring expects in a massless phase too |

**What is missing is `RatioBaseAt`: a gap at one weak coupling that does not close as the volume grows, and then its
transport along their levels.** `PLAN.md` says the same of the way down from their coupling: "Every route needs control across
it, and nothing in the record supplies it". The Brandt walks have the gap from
Ramanujan, but the step from the walks to the `ℤ⁴` lattice is the open class model. Another door does not change this.

### 8.6 What this repository has added since 2026-11-15

- `0 < W_k < H_k < W_1^k` for SU(2) at every spin `k ≥ 2` and matched coupling (`RH.WilsonHecke`, `RH.WilsonBessel`,
  `RH.WilsonEdgeODE.wilsonBelowEdge`): one plaquette's Wilson ratios sit below the Hecke edge.
- The 2D results of §8.4, and the Wilson loops of class laws, the Brandt graph and the tensor geometry (`RH.WilsonLoops`,
  `RH.BrandtLoops`, `RH.TensorLoops`).
- The SU(3) torus in the continuum, `Γ(s) 3^s (ζ(s)L(s, χ₋₃) − ζ(2s))` (`RH.SU3Torus`, `RH.EisensteinCount`). The SU(3) lattice
  limit is not in Lean.
- The 4D SU(N) Wilson lattice as definitions, with product Haar measure, gauge invariance and bounds
  (`Vendor/Whole/Dec18/SethWilsonNotes/Seth/Statements.lean`). It also defines `WightmanMassGapQFT`, a structure; no instance of
  it was found in `Vendor/`.
- **Its time transfer operator** (2026-12-23, `RH.TransferOperator`, 158 theorems, `intake/raw/plans_2026-12-23/transfer_operator/`):
  compact, symmetric, positive, with the 4D partition function as its trace and a gap at every volume; for `β ≤ 1/160` one ratio,
  `40(1 − e^{−4β})`, at every volume (`uniformGap_small`).
- **Its uniform gap from one box** (2026-12-23, `RH.OneBox`, 72 theorems, `intake/raw/plans_2026-12-23/one_box/`): `UniformGap N β`
  follows from one inequality between the partition functions of two boxes, for every `SU(N)` (`uniformGap_of_box`). The statement is
  Seth Schultz's for SU(2), proved here on this tree's operator.

None of these is an input of a door in §8.3.

### 8.7 BSD and Yang–Mills

Searched 2026-12-23 for a join, over `*.md`, `*.lean`, `*.tex` outside OpenAI's submissions and `Ports/`: 271 files name a BSD
object (Birch, Swinnerton-Dyer, Mordell–Weil, Heegner, Gross–Zagier, Waldspurger, Selmer, Sha), and the lines that also name
Yang–Mills, a gap or a gauge theory were read, not every file. No statement joins the rank to a 4D gap. The nearest record is the
Gross–Waldspurger test of the Brandt weights (`compute/receipts/2026-10-26_gross_waldspurger`, negative as registered).

### 8.8 Next

The operator is built in this tree (Tom, 2026-12-23: "Start the operator"), and `RatioBaseAt`'s counterpart there is
`RH.TransferOperator.UniformGap N β`: one spectral ratio `e^{−δ}` for every side from some `L₀` on. It is proved for SU(2) at
`0 ≤ β ≤ 11/25`, SU(3) at `0 ≤ β < 9/40` and every SU(N), `N ≥ 4`, at `0 ≤ β < N²/40` (`RH.PatchWide.uniformGap_wide`, 2026-12-29, `RH.CurvatureGap.gap_ranges`, 2026-12-31; before that `1/14` for every SU(N), `RH.SpectralWeight.uniformGap_fourteenth`, and first for
`0 ≤ β ≤ 1/160`, `RH.TransferOperator.uniformGap_small`, with the ratio `40(1 − e^{−4β})` at every side), and at any `β ≥ 0` it follows from `RH.OneBox.SmallBox N β`: one `L₀ ≥ 2` with
`1 − Z(2L₀,2L₀,2L₀,2L₀)/Z(L₀,2L₀,2L₀,2L₀)² < 1/80` (`uniformGap_of_smallBox`). That box defect lies between `φ` and
`u₊ + 2φ` (`RH.OneBox.fluxFrac_le_boxDefect`, `boxDefect_le`): `φ` the weight of odd electric flux through a plane in the
thermal state of the box at temperature `1/L₀`, `u₊` the defect of the sector with no flux. So `SmallBox` asks electric
flux confinement on one box (`φ < 1/80` is necessary) and, with it, a gap of the flux-free states (`φ < 1/320`, `u₊ < 1/160`
suffice, `smallBox_of_sectors`). With the flips in all three directions (`RH.OneBox.FluxThree`) the same holds with `Φ ≥ φ` the
weight of flux in any direction and `u₀` the defect of the states with none: `Φ ≤ boxDefect ≤ u₀ + 2Φ` (`boxDefect_two_three`).
The bridge from this lattice law to OpenAI's is done (2026-12-24, `RH.OpenaiLawBridge`: `wilsonAction_eq`,
`Vendor/Whole/Dec24/OpenaiLawBridge/Lattice.lean:92`; `periodZ_eq_boxZ`, `Slice.lean:238`): the tree's lattice, OpenAI's and
`ym_gap`'s are one lattice and their partition functions agree.
**One input** (ym_gap, 2026-11-18 to 22): `ConnectedStart.jointExistenceWithGapAt_of_startAt` and `PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt` reach the
target at one connected group from one open statement, with nothing asked of OpenAI's levels. `RH.YmChainJoins.gap_of_physicalBox` gives the second one's input from one box.
Since 2026-12-28 the second one's input is stated on this tree's boxes as a property of one torus at its own coupling, for SU(3): `RH.OneTorusChain.FarSlices`,
`far_iff_periodRate`, `target_su3` (`Vendor/Whole/Dec28/OneTorusChain/`).
Left, in order: a larger range of small `β` (`ym_gap` has `β < 0.0556` on OpenAI's lattice); `SmallBox 2 β` at large `β`, the open input, now its two halves;
and the statement that carries a ratio across: `ym_gap`'s `SliceRatio G β n r` (`.lake/ym_gap/YMGap/TimeDefectRoute.lean:116`) from
`HasRatio (transfer (n+1) L β) r`, so that `UniformGap` gives `RatioBaseAt` (`dag/plans/2026-12-25_big_picture.md` §5, B2). That statement is proved since
2026-12-25: `UniformGap (n + 1) β` is `ym_gap`'s `SliceRatio` at every large side (`RH.YmChainJoins.uniformGap_iff_sliceRatio`). `RatioBaseAt` itself asks it at
their reference coupling, above 650000, so what is left there is the gap at weak coupling.

### 8.9 One open step under several names, and a test of it (2026-12-29)

Tom: "90% of what we are doing is cnnecting two things called different name". Searched by what the statements say (a doubled box against a coarser one, or a gap carried along a path), not by name.

**The same question along three paths.** Each carries a gap from a place where it is proved to Wilson's lattice, and each leaves open how much less energy the lowest excited state has than the vacuum.

| open input | what is changed gradually | where the path starts | the theorem that uses it |
|---|---|---|---|
| `RH.MagneticPath.MagneticBound` | the coupling of the plaquettes inside a slice | a gap at every electric `β`, magnetic coupling up to `e^{−4β}/512` (`wilsonSplit_hasRatio`) | `uniformGap_of_magnetic` |
| `MoveBound` (`Dec25/MagneticPath/BondPath.lean`) | the bonds, from the Migdal–Kadanoff lattice back to Wilson's | a gap at every `β` after `blockSteps` doublings | `one_doubling`, `doubled_gap` |
| `RH.StateAction.LowestBound` | `β` | `β ≤ 2/5` in the statement, `11/25` in the tree | `gap_of_lowest` |

**A fourth path, from one group to the next** (join 393): the strength `κ` with which one colour of `SU(N+1)` is held. It starts at `SU(N+1)` at `β` and ends at `SU(N)` at `β N/(N+1)` (`RH.ColourMorph.morph_start`, `morph_end`), and the `SU(2)` box is proved there: `SU(3)` with a held colour up to `β = 33/50` (`small_held`), against `3/20` for `SU(3)`; `SU(2)` with a held colour at every `β` (`small_held_two`), the end being `SU(1)`. The whole path is reflection positive (`box_held`, `κ ≥ 0`), so these are gaps at every size (`gap_held`, `gap_held_two`, join 395). Open: the way back to `κ = 0`, that is, whether some box stays pure while the colour is let go.

Proved between the forms of the second: `moveRateAbove_iff`, `moveRateAbove_iff_rates`, `moveBoundAbove_iff_pathRate`. The two ends of the same path on boxes: `RH.SameTable.Purer`, which is ym_gap's `CompressionAt` with the Migdal–Kadanoff weight in place of a map of couplings. None is proved at a coupling where the gap is not already known.

**The nearest one that is proved** is `RH.RotorGap.rotorGap2D`: two-dimensional rotors of three or more components, every `β`. The links of one direction, the others held, are rotors in one dimension less with a rotation on every bond (Durhuus and Fröhlich; ym_gap `PLAN.md`, D1). In four dimensions that is three dimensions, where rotors can order, and the theorem has no rotations on the bonds.

**The test** (`compute/bond_move.c`, Monte Carlo, not a proof). The cost of a box when the bonds are moved by the share `s`; a positive slope means that moving makes the box less pure. Slopes `2M(a) − M(2a)`:

| box doubled | `β` | `s = 0.2` | `0.4` | `0.7` | `1` | the whole move, `β ∫ ds` |
|---|---|---|---|---|---|---|
| `4 × 8³` to `8⁴` | 2.2 | −1.0 ± 0.8 | −0.9 ± 0.6 | 4.5 ± 0.8 | 11.3 ± 0.7 | about +6 |
| `4 × 8³` to `8⁴` | 2.3 | −1.9 ± 0.9 | 0.1 ± 0.7 | 8.9 ± 0.9 | 5.9 ± 0.6 | about +7 |

The own cost of this box is about 0.4 ± 0.3 at 2.2 and 2.5 at 2.3 (summed from `β = 2.0`), so it is starting to be impure there. On `2 × 4³` to `4⁴` the whole move costs about +6.5 at `β = 1.5`, where that box's own cost is about 0.1 and all four slopes measured (`s = 0.15, 0.4, 0.7, 1`) are positive; then +8.4 at 1.8 (own cost 1.3), +5.2 at 2.0 (5.9), −0.7 at 2.2 (12) and −4.0 at 2.5 (17).

**What it says.** From nearly pure up to a cost of a few units, moving all the bonds makes the box much less pure, so the comparison of the two ends (`Purer`) has room there; it turns round only where the box is far from pure. That moving never helps at any point of the way is **not** supported: on the larger box the slope early in the path is zero or slightly negative, at two standard errors. So a proof should compare the two ends, or allow a loss as `MoveBound` does, and not ask for a sign at every point. Boxes as pure as the criterion asks (a cost near 1/900) are below what this test can see.

**What Lean says about the two ends** (`RH.TwoEnds`, join 384). Reflection positivity with the symmetry of the axes (`Box`), the volume bound (`Extensive`) and the bond-moving inequality hold for Wilson's lattice (`known_wilson`) and is not enough for `Purer` (`known_not_enough`): several equal vacua have it all. A new argument has to use what forbids them.

**How to work on it, learned the hard way.** Search by what a statement says and not by its name: the path of moved bonds was in the tree since 2026-12-25 as `BondPath`. Put the question to Lean before estimating by hand; the hand estimate for gauge-invariant functions was off by a factor of two.

**Dropped the same day.** Raising `11/25` one plaquette at a time: by hand and Python its provable bounds end near `β = 0.5` and perfect ones near 0.7. All eight links at a site at once, for gauge-invariant functions, runs out by about 0.55 (Monte Carlo of a trial function, an upper bound on what that way can give).
