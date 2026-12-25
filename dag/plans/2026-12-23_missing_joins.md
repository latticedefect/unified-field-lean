# What the record has and has not joined (2026-12-23)

Tom, 2026-12-23: "Can we look at the repo ... we have so much math what are you missing here".

**Method.**
- The graphs: `dag/graph.jsonl` and `dag/routes.jsonl`, 23,800 statements of the tree, regenerated at `f57c827e4` (15:36
  today). The modules committed after it are not in them: `CMEpochs`, `GaussMeasure`, `SchwarzschildSupersingular`,
  `RotorLeeYang`. `dag/intake_graph.jsonl` has 8,751 statements.
- A pass over every hypothesis of every statement in `routes.jsonl`. It asks whether the hypothesis's type is the conclusion
  of a theorem that has no hypotheses. Two cases count by `rfl`, as the record states them: `RH.AlpoClose.EveryCharacter` is
  the GRH root, and `RiemannHypothesis` is the RH root. For each such pair it then asks whether any theorem depends on both
  the user and the proof. It compares strings, so a hypothesis with a free parameter (`ShellInertia p`) is matched only where
  the parameter is a numeral.
- Searches: `grep` over every `*.lean` outside `.lake/`, the folders' `NOTES.md`, `dag/` and `docs/`, by the names given in
  each section.
- Not read: `LIVE_PROOF.md` past its headings, `docs/DERIVATION_CHAIN_CLEAN.md`, `dag/ROUTES.md`, and most folder `NOTES.md`
  past the lines the searches hit.

## 1. The quaternion–modular bridge is the Fermat tree's theorems, and they are already stated here

Item 9 of `2026-12-23_priorities.md` (Deuring, Eichler, Jacquet–Langlands) is listed as large known mathematics, with
`Ports/GrhCompact/Lib/Shimura` to be read first. It does not name `RHIntake.FLTInputs`. The statements are already here:

- 25 propositions `RHIntake.FLTInputs.<Stem>`: 18 in `intake/raw/plans_2026-11-16/brandt_ramanujan/FLTInputs/` and 7 in
  `intake/raw/plans_2026-11-19/flt_ramanujan/FLTWidthInputs/`. Each is the statement of a theorem of
  `anthropics/fermats-last-theorem@6e837e753555`, copied verbatim. Among them:
  - Deuring both ways: `WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` (every maximal
    order is an endomorphism ring) and `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`
    (class set ≃ supersingular places, by kernel ideals);
  - the toric part of `J₀`: `ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`;
  - Eichler–Shimura `σ² − T_ℓσ + ℓ = 0` on `J₀`: `ModularCurve_frobeniusQuadratic_JZero`;
  - Weil for `X_H` mod `ℓ`: `ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt`;
  - reduction, Hecke commutation, and the widths.
- Eight of them are now theorems: Kronecker's congruence (section 2) and seven in `RH.FltInputs` (`plans_2026-12-23/flt_inputs/`,
  which lists what each of the other 16 needs).
- Each is a hypothesis of 24 to 27 theorems. Among them: `RH.FLTRamanujan.Levels.ramanujan_every_level`,
  `RH.GluedGenus.ramanujan_ssGenus`, `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt`,
  `RH.CdData.brandt_ramanujan_of_flt_of_definite`, `RH.CdBalance.cd_ss_shtuka_ramanujan`, `RH.ShtukaRungs.shtuka_rungs`.
- `RH.OggShtuka.DeuringEvery` (`Vendor/Whole/Dec14/OggShtuka/OggDeuring.lean:43`) is an `abbrev` for the first Deuring input.
- Upstream they are proved without `sorry`: 4,040 of FLT's 29,511 theorems (`brandt_ramanujan/NOTES.md`, `scratch/flt18.py`,
  2026-12-17, not rerun). They are at our Mathlib pin on Prove2me (`0df444a`), so no toolchain repair is needed.
- The proofs are not in the tree. The closure is 7,698 files, about 50 GB built (`dag/plans/2026-11-19_flt_brandt_two_agents.md`
  §1). Tom's word of 2026-11-19 was "Statements only (20 files)". Track 1 of that plan, bringing the proofs in, is still
  decision 1 for Tom.
- `RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order) follows from the two Deuring
  inputs and `ModularCurve_ssPlaces_finite` (`RH.OggShtuka.deuringEnd_of_flt`, `plans_2026-12-23/deuring_bridge/`), with a
  maximal order built in every `ℍ[ℚ, a, b]` (`exists_isMaximalOrder`).

## 2. Kronecker's congruence is proved, and substituted nowhere

- `RH.KroneckerVanishing.modularCurve_kroneckerCongruence` (`Vendor/Whole/Dec18/TurokCmHartnollMp/KroneckerDoors.lean:21`) proves
  `RHIntake.FLTInputs.ModularCurve_kroneckerCongruence`. Its docstring says that it discharges `hKr` wherever it is carried.
- 27 theorems still take that hypothesis, and no theorem in the graph uses the proof. Among them:
  `RH.FLTRamanujan.Levels.rh_of_flt_sites_vitali`, `RH.ShtukaRungs.shtuka_rungs`, `RH.CdBalance.cd_ss_shtuka_ramanujan`,
  `RH.CdData.brandt_ramanujan_of_flt_of_definite`.
- Filled on 2026-12-23 (Tom: "Kronecker fill-in"): `RH.KroneckerFill` (`Vendor/Whole/Dec23/KroneckerFill/KroneckerFill.lean`,
  27 theorems, standard axioms). Each statement is restated with the hypothesis supplied, so each has one of the 25 inputs
  of section 1 fewer (`intake/raw/plans_2026-12-23/kronecker_fill/NOTES.md`).

## 3. The Dec 23 Yang–Mills gap and OpenAI's construction are on two lattice laws, and the record holds a bridge of this kind

- Both lattice laws have the same plaquette and the same energy:
  - The tree: `RH.TransferOperator` and `RH.OneBox` (317 theorems) are on `StatementsV3.wilsonAction` with `latticeHaar`
    (`Vendor/Whole/Dec18/SethWilsonNotes/Seth/Statements.lean`). The links are `LatticeSite L → Fin 4 → SUN N`, the plaquette is
    `U x μ · U (x + e_μ) ν · U (x + e_ν) μ⁻¹ · U x ν⁻¹`, and the action is `β Σ_x Σ_{μ<ν} (1 − Re Tr U_p / N)`.
  - OpenAI: `YangMills.wilsonEnergy` and `wilsonLaw` (`intake/raw/yangmills_ym/submissions/openai-20261028/submission/PublicWilson.lean`)
    are `Σ_{x, μ<ν} (1 − Re Tr U_p / (n + 1))` on `(Site l × Axis) → g.image`, with the same plaquette word.
- `dag/YM_MAP.md` §8.8: "Nothing imports these modules and no theorem takes `UniformGap` as an input: without the bridge below
  it is an end"; the bridge to OpenAI's law is listed as left.
- The template is the reviewers' `checks/LGTWilsonBridge.lean` in the same package. It bridges a third lattice of this shape
  (`ImportedLGTData`) to `YangMills.wilsonLaw` with `configEquiv` (links reindexed, no gauge fixing), `plaquette_eq`,
  `action_eq`, `prior_preserving`, `partition_eq`, `law_preserving`, `integrable_iff` and `expectation_eq`.
- A search found it cited nowhere outside the package.
- For `StatementsV3` most of it is easier:
  - the links are curried (`Equiv.curry`);
  - the shift is already `x + Pi.single μ 1`, so their `shift_eq` is `rfl`;
  - the energies agree with `N = n + 1`, and `wilsonLaw g l β haar` has density `exp(−β · wilsonEnergy)`, so `β` is not
    converted;
  - `wilsonLaw` takes the Haar measure as an argument, so `sunHaar N` can be passed in through the identification of
    `g.image` with `SU(N)`;
  - the side is `L : ℕ` with `[NeZero L]` here and `l : ℕ+` there.
- `SU(n + 1)` as an OpenAI `GaugeGroup` takes no new mathematics:
  - the record has it as OpenAI's `YM.Gauge`: `YangMills.SpecialUnitary.suGauge n`, with `suSubgroup`, `isClosed_suSubgroup` and
    `scalarCommutant_suGauge` (ym_gap, `intake/raw/ym_gap_wick_2026-12-14/YMGap/SpecialUnitary.lean`);
  - OpenAI's `YM.Gauge.lie` (`submission/YM/Gauge/Lie.lean`) is a submodule for every closed subgroup of `U(n + 1)`.
    `generates_add` shows that `X + Y` generates when `X` and `Y` do, by the limit `tangent_approx`;
  - so the public structure is `n`, `suSubgroup n`, `isClosed_suSubgroup n`, `(suGauge n).lie` and `generates := fun _ ↦
    Iff.rfl`. Not compiled.
  - `det (exp X) = exp (tr X)`, which is not in Mathlib at our pin, is not needed.
  - `IsSimple` for it is not proved here (`SpecialUnitary.lean` says so). The law bridge does not need it; OpenAI's theorem
    does.
- Size:
  - `PublicWilson`'s cone is 2 local modules and `YM.Wilson.Law`'s is 6, over Mathlib alone.
  - The submission is on Lean `v4.32.0` (ours is `v4.33.1`).
  - Of the submission, only `Nonnegative` and `Kolmogorov` are in the tree.
- This bridge is the law only. Reaching `YMReview.Acceptance.combined_acceptance` also goes through their family and its
  scaling limit (`WilsonBridge.lean`, 48 modules).
- The earlier Yang–Mills gap work is already on OpenAI's lattice. It is `ym_gap` (`github.com/latticedefect/ym_gap` @`8fa511155`):
  a clone is in `.lake/ym_gap` (510 files in `YMGap/`, Lean `v4.32.0`, not built at our pin), and 306 files are in
  `intake/raw/ym_gap_wick_2026-12-14/YMGap/`. Its statements are on `YangMills.wilsonLaw` and `g.core`, for any `GaugeGroup`:
  - `StrongSlice.sliceRatio_strong`: for `18 tanh b₁ < 1` (`b₁ < 0.0556`), one ratio `e^{−r}` of the transfer spectra on every
    torus of side at least `n₀`, for every `0 ≤ β ≤ b₁`;
  - `LimitGap.limit_has_gap`: the infinite-volume limit of the time correlators, with a gap, for `63 (e^{4|β|} − 1) < 1`;
  - `StrongAnimals.wilson_rect_area_law`: the area law, for `121² (e^{2β} − 1) ≤ 1/2` and a scalar centre element of prime
    order.
  - `dag/YM_MAP.md` §8 lists these. The Dec 23 `RH.TransferOperator.uniformGap_small` (`β ≤ 1/160`, on `StatementsV3`)
    covers less of `β` than `sliceRatio_strong`. Both are strong coupling. The open part is `RH.OneBox.SmallBox` at large
    `β`, on either lattice.
- Set aside (Tom, 2026-12-23: "lets leave YM until we find something a little more tangible to hook onto").
  - Searched for this, over every `*.lean` outside `.lake/` and in `.lake/ym_gap`, and over `Vendor/`, `Ports/` and
    `.lake/packages/mathlib`, by `det_exp`, `exp_trace`, `Jacobi`, `Liouville`, `logOneAdd`, `specialUnitaryGroup`,
    `skewAdjoint`, skew-Hermitian, `lieAlgebra`, `LieSubalgebra`, `su(N)`, `SU(N)`, one-parameter group, `Trotter`, Lie product,
    `GaugeGroup` and `generates :=`.

## 4. RH and GRH are theorems, and 191 hypothesis slots still ask for proved statements

- `RH.riemann_hypothesis` is used by 5 statements in the graph: `RH.CoinPays.coin_pays`, `RH.CoinPays.ramanujanAt`,
  `RH.KerrOfRH.kerrPicture`, `RH.RungRoute.rungMap_all` and `RH.YangMillsTheta.ymTorus_zeros_on_line`.
- `RH.generalized_riemann_hypothesis` is used by 1 (`RH.Golden.goldenRH`), and `New.grh` by none.
- 260 pairs (statement, hypothesis) have the hypothesis proved elsewhere in the tree, and 191 of them are never applied
  together. The largest groups:

| hypothesis | proved by | users not discharged |
|---|---|---|
| `RiemannHypothesis` | `RH.riemann_hypothesis` | 60 (16 conclude RH or `ζ ≠ 0` again; 44 conclude something else) |
| `RHIntake.FLTInputs.ModularCurve_kroneckerCongruence` | `RH.KroneckerVanishing.modularCurve_kroneckerCongruence` | 27 (section 2) |
| `RH.KerrOfRH.KerrPicture` | `RH.KerrOfRH.kerrPicture` | 20 (its field projections) |
| `Alpoge.ExtendedRiemannHypothesis.Statement` | `RH.DedekindLine.alpoge_erh` | 10 |
| `YMCentre.Toy2D.OpenSU2CharacterStatements` | `YMCentre.Toy2D.openSU2CharacterStatements` | 10 |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound` | `RH.OpenAIERH.Under.gainLowerBound` | 7 |
| `RH.AlpoClose.EveryCharacter` | `RH.generalized_riemann_hypothesis` (`rfl`) | 6 |

- The 44 that conclude something other than RH become theorems with no hypothesis. Among them:
  - `RH.KerrOfRH.zeros_confined_of_rh`: every zero's light-cone eigenvalue `λ_p(s)` is real with `λ² ≤ 4p`;
  - `zero_horizons_coincide_of_rh`, `heat_paid_by_turn_of_rh`, `pairs_within_of_rh`;
  - `RH.ZeroModel.weilForm_eq_onLine_of_rh`: the Weil form is the sum over the zeros on the line;
  - `RH.YMPositivity.weilGram_of_rh`: the Weil kernel is a Yang–Mills Gram kernel;
  - `RH.LeechLock.leechLock_of_riemannHypothesis`, `RH.DLadder.e8_lines_of_rh`, `RH.DLadder.Four.d4_zeros_of_rh`;
  - `RH.OneSided.dilationRamanujan_of_riemannHypothesis`;
  - `RH.Plans.FillM13.lambdaT_eq_zero_of_rh`: de Bruijn–Newman `Λ = 0`, with `lambdaT_nonneg`.
- Each takes one line. They are bookkeeping, but they are the statements on the physics side (holes, horizons, lattices,
  the Yang–Mills kernel) that become unconditional.
- Done on 2026-12-23 (Tom: "Apply RH and GRH"): `RH.RootFill` (`Vendor/Whole/Dec23/RootFill/RootFill.lean`, 46 theorems,
  standard axioms), 45 under RH and 1 under GRH (`intake/raw/plans_2026-12-23/root_fill/NOTES.md`).
  - Of the GRH users, only `RH.AlpoClose.pfLevel_of_everyCharacter` was not already covered.
  - ERH and `GainLowerBound` done the same day (Tom: "Fill ERH and Gain"): `RH.ErhFill`, 5 distinct statements
    (`intake/raw/plans_2026-12-23/erh_fill/NOTES.md`). `GainLowerBound` adds none of its own.

## 5. The GRH prime sums are stranded in intake

- `intake/raw/plans_2026-11-22/hecke_touch/` holds the analytic chain under GRH, which is in neither graph:
  - `ExplicitPull.psi_grh_bound`: `ψ₀(χ, u) = O(√u log² u)`;
  - `SmoothedPsi`, `PsiOne`, `TwistedPsi`, `EulerLog`, `StoppedHole`, `SquashHeight`, `DeepEquiv`;
  - `AlmostDeep.deepRH_almost_every`;
  - `SpinReal.zeta_spin_of_grh` and `lfun_spin_of_grh`;
  - `GRHWire.grhChi_of_everyCharacter` and `avgPsi_littleO_of_everyCharacter`.
- They import Alpöge's outside tree: `Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExplicitFormulaClosed`,
  `…ExplicitFormulaDirichletZerosRightHalf` and `…IwasawaDecomposition.DirichletLZeroSymmetryStatement`. They were built
  against `.lake/alpo` and `.lake/hecke_touch_scratch`, and neither is in this checkout.
  - `grep` for `Development.AbelianVarietyTheory` over `Vendor/`, `Ports/`, `Theorems/` and `Definitions/` finds nothing.
  - A search of `Ports/GrhCompact` for an explicit formula finds only `explicit_matching` (`New/Rows/Carrier.lean`), which is a
    different statement.
- With `New.grh` these become unconditional:
  - `ψ(x, χ) = O(√x log² x)` for every primitive `χ`;
  - deep RH outside a set of finite logarithmic measure;
  - the front-averaged Euler products converging at every non-zero point of the line;
  - every zero's spin real.
- What is needed is the closure of those three outside modules, fetched alone.

## 6. Checked, not gaps

- **Mordell–Weil.** It is joined: `Vendor/Whole/Dec20/BsdRank/RankEquality.lean` imports `…Dec19.MordellWeil.RankDoor`. A
  folder-level count shows it isolated only because the edge goes through a definition (`RH.MordellWeil.rank`).
- **The Selberg counterexample** (`SelbergZeros`, 584 statements, no edge to another folder).
  - Its RH branch `theorem11_of_RH` takes `RiemannHypothesis`.
  - The paper's result is already unconditional by its own case split (`F = ζ^25` otherwise).
- **AxiomMath's Weil conjectures** (`intake/raw/axiommath_weil`, 980 modules, Lean `v4.34.0-rc2`).
  - The port was stopped on Tom's word on 2026-12-17.
  - On its own it does not give `RH.Rank16Holonomy.DeligneBound` for `τ`, which needs `ρ_Δ` through Kuga–Sato.
  - Curves are already in the tree (`RH.P2M.WeilConjectures.weil_conjectures_curves`).
- **The thesis physics Lean** (`intake/raw/thesis_lean_framework/Framework`, 1,945 theorems, 84 in the tree by name).
  - Most of what is outside the tree is integer identities closed by a `sage` tactic: `weinberg_denominator : 147 = 3 * 7 ^ 2`,
    `charm_backbone : 2495 = 50 ^ 2 - 5`.
  - The files with objects are few, and the 167 Brandt matrix is already in `Vendor/Nov01`. No join of objects is waiting
    there.

## 7. In order of size

1. Kronecker filled into the 27 statements (section 2). Done: `RH.KroneckerFill`.
2. RH and GRH applied to the statements about objects (section 4). Done: `RH.RootFill`, 46. ERH and `GainLowerBound`:
   `RH.ErhFill`, 5.
3. The lattice-law bridge from `StatementsV3` to `YangMills.wilsonLaw` on the reviewers' template (section 3). With
   `suGauge` and `YM.Gauge.lie` it is the law alone. Set aside on Tom's word, 2026-12-23.
4. The explicit formula for `hecke_touch`: the closure of three outside modules, then the prime-sum chain into the tree
   (section 5).
5. The Fermat tree's proofs of the 25 inputs (section 1). It reverses "Statements only" and is about 50 GB built, so it is
   Tom's decision.

## 8. The scan of the whole tree, 2026-12-24

Tom, 2026-12-24: "can we use it to find missing links and stuff", "does it cover intake", "lets find a bunch of shit to wire
and fix and then deploy opeus agents with mcp tools to go nuts".

**Method.** Sections 1 to 7 read the statement graph, which holds the frozen statements only. This pass read the source text
of all 113,344 Lean files on disk outside `.lake/packages` (`intake`, `Ports`, `.lake/ym_gap`, `.lake/flt_fetch` and
`.lake/alpoge_dl` included).
- It took every named statement with no argument (4,391) and every theorem that assumes one or concludes one.
- 1,039 are assumed by some theorem; 588 of those have a theorem that concludes them from proved statements only.
- Of the rest, 186 are assumed in `Vendor`, `Theorems`, `Solutions`, `Definitions` or `Ports`; most of these are structures
  inside OpenAI's own proofs.
- It compares names in source text, so a hit is a lead: each one below was opened and read. A statement with a parameter
  (`BsdRank.WeakBSD E`) is not in the count, and neither is a hypothesis written out in full.

**Closed** (standard axioms, no `sorry`; folders under `Vendor/Whole/Dec24/`):

| statement | was | now |
|---|---|---|
| `HadamardStripApprox`, `DeBruijnContraction`, `DeBruijnStrip` | assumed by nine theorems, "needs the Hadamard factorisation of `H t₀`" | `RH.DeBruijnStrip`; OpenAI's `HeckeWeil.E1` had it at our pin |
| `RH.TwoSheets.GolayThetaModular` | cited input of the Golay lock | `RH.GolayTheta.golayThetaModular` |
| `RH.LeechLock.F16EulerNonvanishing` | assumed by the Barnes–Wall lock | `RH.SixteenEuler`, at all six weights with one cusp form |
| `RH.BlowupReader.Line.PNTError` | "a cited classical input" of five theorems | `RH.PrimeErrors.pntError`, from the von Koch bound |
| `RH.Thesis.MoebiusDoor.MertensSqrt` | a door to RH; its converse a `sorry` | `RH.PrimeErrors.mertensSqrt`, `rh_iff_mertensSqrt` |
| J7 (diagnostic §0.1) | kernel tables at `n = 3..8` | `RH.TwistHasse.weil_every_n` |
| J9 (diagnostic §0.1) | "by Conway's theorem (cited)" | `RH.LeechIsometry.leechIso_dot`, `gluings_isometric` |
| `RH.HeckeMatchLevelOne.DualPairCount` | a statement, its proof already in `Vendor/FLT` | `RH.SorryFill.geomFibreCount_one`, `sum_ssHeckeMatrixC_one_col` |
| 16 statements left as `sorry` in October and November | | `RH.SorryFill`. Nine follow from RH. Two (`Knife.*`) assume a zero off the line, so they are vacuous. `Door4.rh_of_hankel_moment_posSemidef` is filled because its conclusion is the root; the moment argument itself is not formalised |

**Left, of the 24 live `sorry`s the scan found (17 closed):**
- `RH.ClosedPolynomial.hasse_3375`: the inert half is a theorem (`hasse_3375_inert`); the whole follows from
  `RH.SorryFill.ClosedPolynomial.SqrtNegSevenEnd`, a rational endomorphism `γ` of `y² = x³ − 35x − 98` with `γ ∘ γ = [−7]`. The
  map is built inside the proof of `RH.OggShtuka.cm7_supersingular`.
- `HeckeMatch.geomFibreCount` and `HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet` at level `N`: the
  second follows from the first. Missing at level `N`: the swap of the two degeneracy maps on `charLDegeneracyRoof κ N ℓ`,
  the orbit map's places as `resVS κ N E C`, and a form of `ssPlace_eq_of_evalAt_jGeomGen_eq` there.
- `RH.Thesis.CC.Open.band_concentration`: twelve numerical bounds on the top eigenvalue of the sinc kernel.
- `RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound` (Connes–Consani, Theorems 7 and 11): not worked on in this pass.
- `RH.OggTheorem.fib_two` (`DeuringEichlerLocal.lean`): used by nothing; another session's file.

**Assumed, and no proof found by the scan, by number of users:** `RH.PhaseIndependence.OAISchanuel` (21),
`RH.Rank16Holonomy.DeligneBound` (12), `RH.PhaseIndependence.LehmerTau` (9),
`RH.GravityLaw.WaveRamanujan.RamanujanPetersson` (6), `RH.DRHDoors.DeepRHZeta` (4), `RH.FreyStitch.SemistableModularity` and
`MazurRibet` (2 each; the Fermat tree's modularity theorems are not among its files here).
`RH.D16Rung.WittRank16` (11 users) was on this list and is proved since, in `WittRoots` and `WittSixteen`:
`RH.WittRoots.witt_of_rootData` with `rootData_of_goodLat`, composed in `WittRoots/Axioms/WittRoots.lean`.

**Proved, with users to restate once `OggTheorem` is settled:** `RH.OggShtuka.OggCurves` (15 users; `RH.OggTheorem.oggCurves`
is another session's work in progress), and through it `RH.OggShtuka.OggRings` (7) and `RH.OggShtuka.Ogg` (7, on the shtuka's
places, by `RH.HeckeMatchLevelOne.flipTrivial_one_iff_j_frob`).

## 10. Eichler's link at the Hurwitz order, 2026-12-25

Tom, 2026-12-25: "Prove the link for every p and n, starting from what's already in the tree".

ym_gap's `HalfStepLetters` (not in the build) finds, by the kernel, that the characters of `SU(2)` summed over the Hurwitz
quaternions of norm `p` are `24` times the Hecke eigenvalues of level 2 and weight `n + 2`, for `p = 1, 2, 3` and `n ≤ 14`
(`1, −8, 12` at spin 3; `1, 16, −156` at spin 4), with the eigenvalues read from LMFDB. Now proved for every `n` and every `m`,
in three parts:
- `Vendor/Whole/Dec25/EichlerHurwitz/`: the sums as Brandt operators `B n m`, their Hecke relations, `invDim n` unit-invariant
  forms.
- `Vendor/Whole/Dec25/EichlerTheta/`: the theta series with a harmonic weight of degree `n` is a cusp form of weight `n + 2` on
  `Γ₀(2)`, so every matrix coefficient of `B n m` and the trace `heckeTr n m` are the coefficients of one.
- `Vendor/Whole/Dec25/EichlerLink/`: **`RH.EichlerLink.eichler_link`**, `invDim n` normalized Hecke eigenforms `g_i` of weight
  `n + 2` and level 2 with `heckeTr n m = 24 Σ_i a_{g_i}(m)` for every `m ≥ 1`; at spin 3, `eichler_link_six`: `a(2) = −8`,
  `a(3) = 12`, by the kernel, the newform `2.8.a.a`.

113 theorems, standard axioms. The content is the theta side: the sums are coefficients of genuine cusp forms on `Γ₀(2)`; the
eigenforms are linear algebra on top.

**Left:** that the `g_i` are distinct and are all the newforms of level 2, i.e. Jacquet–Langlands at the Hurwitz order. Its first
step, `invDim n = dim S_{n+2}^new(Γ₀(2))`, agrees with the dimension formula for every `n < 400` (computed, not in Lean); with it
and multiplicity one the `g_i` are LMFDB's newforms by label.
