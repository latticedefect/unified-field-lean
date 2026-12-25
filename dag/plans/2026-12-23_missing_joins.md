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

**Done since:** Ogg's theorem is proved and its 28 users restated (`Vendor/Whole/Dec24/OggTheorem/OggApplied.lean`, 2026-12-25).

## 9. What the scan of section 8 could not see, 2026-12-25

Tom, 2026-12-25: "what else are you missing dud".

Section 8 matched named statements with no argument, and counted users only outside `.lake/ym_gap`. It missed three kinds of
link.

**1. A statement that takes a parameter.** 27 are proved for every argument and still assumed somewhere; most of those matches
are one name used for two things. The real one is `ModularCurve.KroneckerCongruence p data`, proved at every prime by
`ModularCurve.kroneckerCongruence_of_prime` and taken as a hypothesis by 50 theorems (56 with their vendored copies). Filled:
`Vendor/Whole/Dec25/KroneckerSupplied/` (the command `fill_congruence`, 50 theorems, standard axioms). One input fewer each, not
new mathematics; ten start from the forms of `RH.FltInputs` that already have their Fermat inputs.

**2. A hypothesis written out in full instead of named.** 5,191 distinct ones; 62 are the statement of a theorem. The widely used
ones are the window levels `PFLevel` in the doors to RH, which the root already gives. The rest are steps inside one proof.

**3. One object defined twice.** 644 definitions are written twice in different folders, 104 of them under different names. Most
are copies made on purpose (vendored, or restated to keep imports small). Pairs across subjects that no file names together:

| object | one side | other side |
|---|---|---|
| the half-step on the classes, `Σ_j count i j · u_j` | `YangMills.IcosianBaseChange.step` (ym_gap) | `RH.ThetaLifts.hecke`. **Joined:** `RH.IcosianEveryLevel` |
| `n₀n₅ + n₁n₄ + n₂n₃` on the six planes, over `ℤ/2` | `YangMills.TwistFano.kappa` (ym_gap) | `YMCentre.Twist.q` (the twisted torus) |
| `Σ_{i ≤ k} αⁱ β^{k−i}`, the character of spin `k/2` | `YangMills.HalfStepLetters.hsum` (ym_gap) | `RH.RankinPower.symSum` (Deligne's mechanism for `τ`) |
| the dot product of two quaternions | `YangMills.PlaquetteAngle.dot` (ym_gap) | `RH.HurwitzWilson.dotZ` |
| the zeta polynomial of the Golay code | `RH.CodeZeta.golayPz`, `q13R` | `RH.CodeLadder.golayCoeffs`, `golayRreal` |
| `m² + mn + n²` | `Thermo47.Nhex` (packing) | `RH.ColourGlue.quad`, `RH.EisensteinTorus.eisForm` (SU(3)) |

**Joined: the first row.** ym_gap assumes `WeilEveryLevel`, the bound of Ramanujan and Deligne at every prime level. The shtuka
side has it as `RH.FltInputs.ramanujan_every_level`. `Vendor/Whole/Dec25/IcosianEveryLevel/`: `icosian_every_level`
(`‖(B² − 2ℓ)u‖² ≤ (2ℓ)²‖u‖²` on mass zero, at every prime level `p` and every prime `ℓ ≠ p`), `icosian_two_every_level` (`B² − 4`,
the base change to `ℚ(√5)`), `tower_every_level` (the bound at every layer of the cyclotomic `ℤ₅`-tower). The eigenvalue bound was
here before (`RH.FltInputs.ExponentEveryLevel.rung_every_level`); new are the operator inequality and the tower with no
hypothesis. `WeilEveryLevel` as ym_gap states it, for every finite set of `j`-invariants closed under 2-isogeny, is not proved:
that such a set is the supersingular one is missing.

**Left, the next joins:**
- ~~ym_gap's `HalfStepLetters`, Eichler's theorem at the Hurwitz order for every `p` and `n`~~ **Joined:** section 10.
- ym_gap states about a hundred more named inputs that the scan finds no theorem for; most are its own family bounds for the 4D gap.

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

**The open half, first pass** (`Vendor/Whole/Dec25/EichlerNew/`, 2026-12-25, 41 theorems). With no hypothesis: every `g_i` has
`a(2)² = 2ⁿ` (the norm-4 quaternions are twice the units) and `U₂² = 2ⁿ` on their span, the size and the operator relation of a
form new at 2; an old combination of `f(τ)`, `f(2τ)` with that size needs `a₂(f)² = 9·2ⁿ`; the number of distinct eigenvalue
systems is at most `dim S_{n+2}(Γ₀(2))`, which is at most `invDim n + 2 dim S_{n+2}(SL₂ℤ) + 1` (Sturm, index 3); the arithmetic
identity `invDim n + 2 d₁(n+2) = (n+2)/4 − 1` for every even `n ≥ 2`. What is left is now four named statements:

| hypothesis | says | status |
|---|---|---|
| `DeligneAtTwo n t` | `‖t‖² ≤ 8·2ⁿ` for `t = a₂` of a level-1 eigenform of weight `n + 2` | Deligne; nowhere in the tree for weight `> 2` |
| `MultOne n` | invariant eigenvectors agreeing at every prime are equal | proved when `invDim n ≤ 1` (`n = 6, 8, 14, 16`) |
| `EichlerBasisAt2 n` | every normalized eigenform with `a(2)² = 2ⁿ` comes from an invariant eigenvector | Eichler's basis problem at level 2 |
| `DimGammaZeroTwo k` | `dim S_k(Γ₀(2)) = k/4 − 1` | **proved** for every even `k` (`dimGammaZeroTwo`, same day): Sturm sharpened by one at the second cusp, and the forms `D·A^i·B^j` built from the link's weight-8 form, the Hurwitz theta series and `E₄` |

Under `MultOne` and `EichlerBasisAt2` the forms new at 2 are exactly the `invDim n` forms of the link
(`eichler_jacquet_langlands_two'`), and `dim S_{n+2}(Γ₀(2)) = invDim n + 2 dim S_{n+2}(SL₂ℤ)` holds with nothing assumed
(`finrank_eq_new_add_old`). Three hypotheses are left: `DeligneAtTwo`, `MultOne`, `EichlerBasisAt2`.

## 11. ym_gap's inputs with no theorem, sorted, 2026-12-25

Tom, 2026-12-25: "can you deploy agents to do all the stiching more", "be aggresive and a little speculative we should see how
things fits".

The scan lists about a hundred named inputs of ym_gap (`def X : Prop`) that its theorems assume and no theorem concludes. The
first 45 were read against the rest of the tree. Lean: `Vendor/Whole/Dec25/YmGapSupplied/` (13 theorems, standard axioms).

**What came of it.**
1. **The class-model inputs carry no number theory.** `ClassBlockModel` (`.lake/ym_gap/YMGap/ClassClock.lean:299`) bounds a
   descent term by `K·|⟨f, S^{J(r)} h⟩|` with `f`, `h` chosen after the configuration and the clock `J` bounded below only. A
   slow clock on any live family makes the right side larger than a given exponential, so the model exists exactly when both
   descent terms decay (`exists_classBlockModel_of_decay`, `class_inputs_tfae`, `coarseClassInput_iff`). Nine inputs are one
   statement, `DescentDecay`, about the Wilson theory alone. Supplying Ramanujan (section 9) cannot help with them. Reading A
   (`ClassTimeModel`, whose `time` field is an equation) is not touched by this.
2. **Two bounds of the lattice collaboration hold from the root:** `V265.TwoWidthBound`, `V298.ProjectedTwoWidthBound`
   (`twoWidthBound`, `projectedTwoWidthBound`, `rh_iff_twoWidthBound`). RH in another form.
3. **Seven listed inputs are false by ym_gap's own theorems.** Read in its source, not compiled in this tree (its pin is Lean
   4.32). Confirmed in source: `familyPeriodRate_of_blockStart`, `familyPeriodRate_of_boxStart` (`PeriodRate.lean:67`,
   `BoxDoor.lean:318`) against `not_periodRate` (`PeriodRateRefuted.lean:402`).

| input (theorems assuming it) | class | what was found |
|---|---|---|
| `ConditionalInput` (17) | implied | by any class block input; with projected decay it is `DescentDecay` |
| `FluxDefect.Sectors` (14) | proved here | `sectors_box`, `su2_flux_split` on `RH.OneBox` |
| `PositiveEigenfunction.Doeblin` (13) | proved here | `exists_doeblin`, `siteKernel_doeblin`; the constant depends on the volume |
| `V298.ProjectedTwoWidthBound` (13) | proved here | `projectedTwoWidthBound`, from RH |
| `FamilyBlockStart` (11) | false | gives `FamilyPeriodRate`, refuted by `not_periodRate` |
| `IcosianBaseChange.WeilEveryLevel` (9) | open | the supersingular form is done (section 9); open: a finite 2-isogeny-closed set of `j` is the supersingular set |
| `CubicRoute.FamilyCubicStart` (9) | false (read) | gives `FamilyPeriodDefect`; its refutation is one step from `periodDefect₂_ge` |
| `TimeDefectRoute.FamilyTimeDefect` (8) | open | a small, slowly growing time defect on a fixed box along the family |
| `YMCentre.Literature.OpenLiteratureStatements` (7) | open | Osterwalder–Schrader reconstruction and the boost to the mass shell |
| `TransferInput` (6), `ReconstructionInput` (4) | open | lattice clustering to Euclidean-time clustering |
| `ClusteringInput` (5) | open | the mass gap, in clustering form |
| `SheetDoor.FamilySheetPurityHalves` (5) | false (read) | chain to `FamilyOwnStart`, refuted by `TwoComponent.not_ownStart` |
| `SectorProductQ.SOInput₂`, `ComponentsOffBlock` (5 each) | open | the terminal statement at groups with several components |
| `ReferenceGap` (5) | implies | with `ProjectedInputRef`, `ConditionalInput` gives `ClassBlockInput` (`classBlock_of_reference`) |
| `ProofPath.FamilyBelowHagedorn` (5) | implies (read) | with the slice gap input gives the false `FamilyPeriodDefect` |
| `OpeningTrace.PairGrowth` (5) | open | transverse subadditivity of the defect |
| `V265.TwoWidthBound` (5) | proved here | `twoWidthBound`, `rh_iff_twoWidthBound` |
| `ThermalByDefect` (4) | open | excited-state weight bounded by the time defect |
| `FamilyCentreStiffHalves` (4 + 4) | false (read) | `centreHalves_of_centreStiff`, then the chain to `not_ownStart` |
| `FluxTelescope.FamilyAreaStartHalves` (4) | false (read) | `vortexArea_of_areaStart`, then the same chain |
| `FamilyBoxStart` (4) | false | gives `FamilyPeriodRate`, refuted by `not_periodRate` |
| `HalfTrajectory`, `TrajectoryClosure`, `FoldStar` (4 each) | open | compression down the levels with a base at `bar` |
| `CoarseClassInput` (4) | equivalent | to `DescentDecay` (`coarseClassInput_iff`) |
| `ClassTimeInputEveryLevel` (4) | open | reading A on some prime level |
| Poincaré, resonance and ratio-compression inputs (3 each) | open | a uniform slice gap along the family in several forms |
| `ThermalContraction.Chess` (3) | proved here | `box_chess` |
| `StiffnessIteration.IterationByGroup` (3) and four more | false already | ym_gap's `not_iterationByGroup`, `not_familyScalarCentreHalves`, `not_rungsReferenceByGroup`, `not_levelCount`, `not_torusStartConst` |
| flow, rung, holographic and slab inputs (3 each) | open | the base at `bar` and its transport |

**Left:** compile the refutations (needs ym_gap's cone at this pin); instantiate `World` with OpenAI's `YM.Family`; the inputs past
the 45th; `WeilEveryLevel` as stated, `MassEveryLevel`, `IcoTraceEveryLevel`, `IwasawaZero`. What is open on this side is
`DescentDecay` and the Osterwalder–Schrader inputs, not the class models.

## 12. The character of spin `n/2`, written eight times, 2026-12-25

Section 9's table listed `YangMills.HalfStepLetters.hsum` against `RH.RankinPower.symSum`. There are eight copies, in bodies of
work that do not cite one another: ym_gap's `hsum` and `symTr`, `RH.RankinPower.symSum` (Deligne's mechanism for `τ`),
`RH.BilliardBound.symTrace`, `RH.LefschetzTau.symTrace` (by trace and norm), `RH.BoostRotation.heckePow` and `su2Char`,
`RH.LucasDiophantine.lucasU`, `RH.BerryPhase.heckeTower`, and Mathlib's Chebyshev `U`. **Joined:**
`Vendor/Whole/Dec25/SpinCharacters/` (`one_function`; 43 theorems, standard axioms).

What the join gave that no side had:
- ym_gap's kernel table of the Hurwitz sums is now a set of corollaries of `RH.EichlerLink.eichler_link`, and the eigenvalues it
  read from LMFDB are theorems about cusp forms on `Γ₀(2)`: `a(2), a(3), a(5), a(7)` at weights 8, 10 and 16, and both forms of
  weight 14 separated (`eigenform_twelve`). Compared with LMFDB's `2.8.a.a`, `2.10.a.a`, `2.14.a.a`, `2.14.a.b`, `2.16.a.a`: all
  agree.
- `a(pʳ) = symSum α β r` for every normalized eigenform of any weight and level (`qCoeff_prime_pow_eq_symSum`); the tree had it
  only for single cases.
- The link as an identity between two characters (`double_character`, `double_character_prime_pow`), and a Sato–Tate law for the
  Hurwitz angles at one prime as `p → ∞`, conditional on Deligne's bound at level 2 (`hurwitz_satoTate`).

**Left:** Deligne's bound for weight `≥ 3` is not in the tree; with it the law holds with nothing assumed. Section 9's other pairs
(`TwistFano.kappa`, `PlaquetteAngle.dot`, `golayPz`, `Nhex`) are with the `TwinObjects` job.

## 13. The Hurwitz walk on `SU(2)`, 2026-12-25

Eichler's link read as a spectrum: the step by the Hurwitz quaternions of norm `p`, on the binary forms of degree `n`, has the
Hecke eigenvalues of weight `n + 2` and level 2. Lean: `Vendor/Whole/Dec25/HurwitzWalk/` (61 theorems, standard axioms).

- With nothing assumed: `‖a(p)‖ ≤ (p + 1)√pⁿ` for every form of the link (`eichler_link_bounded`); the eigenvalues are real.
- `RamanujanAtTwo n p` in seven equivalent shapes: the forms' coefficients, the operator, the walk's bound `2√p/(p + 1)`, a real
  angle, the roots' modulus, the local zeros on `Re s = ½`, no two real horizons at `q = p^{n+1}`. Proved by the kernel at
  `p = 3` for spins 3, 4, 7.
- Spin 0 is the photon, `p + 1`, and breaks every shape (`hurwitz_walk_photon_and_cusp`).
- Equidistribution of the Hurwitz points of norm `p^k` under `RamanujanAtTwo`; with nothing assumed at spins 3, 4, 7 along `3^k`.
- One hypothesis: Deligne's bound for the eigenforms on `Γ₀(2)` (`RH.SpinCharacters.FormsRamanujan`) gives all of it, with the
  Sato–Tate law of section 12 (`deligne_at_two_gives_all`).

**Left:** Deligne's bound for weight `≥ 3` at level 2 (not in the tree); the strict gap `WalkGap` for every `n ≥ 1` with nothing
assumed (`walkGap_iff` says exactly what must be excluded). The bound `2√p/(p + 1)` is the Wilson factor at the bridge coupling
of `p` and the inner horizon's angular velocity (`RH.PenroseProcess.wilson_factor_eq_spin`,
`RH.PictureJoins.inner_omega_eq_wilson`); that join is with the `HurwitzGauge` job.

## 14. Section 9's other pairs, joined, 2026-12-25

`Vendor/Whole/Dec25/TwinObjects/` (11 modules, 89 theorems, standard axioms). The four pairs of section 9's table and eleven
smaller ones from the scan's list.

| pair | identification | what the join gave that neither side had |
|---|---|---|
| `TwistFano.kappa` / `YMCentre.Twist.q` | `kappa_eq_q` (`rfl`) | on every `L⁴`, `SU(2)`: flat twisted configurations exist iff `q n = 0` (`flat_iff`); hard twists have `Z(n)/Z(0) → 0`; ym_gap's exchange through the fourth axis fails at large `β` (`exchange_through_ell_fails`). `β₀` depends on `L` |
| `PlaquetteAngle.dot` / `HurwitzWilson.dotZ` | `dot_eq_dotZ` (`rfl`) | the plaquette-area moments over the Hurwitz quaternions of norm `k`: `12k`, `160k²`, and the third carries the weight-8 eigenform of Eichler's link (`area_third_eigenform`) |
| `CodeZeta.golayPz` / `CodeLadder.golayCoeffs` | `golayPz_eq` (`rfl`) | Duursma's two forms agree; the Golay zeta is no curve's (`golay_not_curve`) |
| `Thermo47.Nhex` / `ColourGlue.quad` / `eisForm` | `rfl` | the shell count for every `n`; shells split by colour (`shell_quark`); `E₄` from hexagonal shells (`e8_colour_series`) |

Left of the scan's list: the pairs that are one subject copied on purpose, the ones about `ζ` or a generic function (only a
renaming), and those not examined one by one (the `Q2q`–`Q4q` enclosures, `ofVec`/`ofFn8`, `basis`/`ev`, the height functions).

## 15. The proof path's open inputs, taken one by one, 2026-12-25

Tom, 2026-12-25: "you should be scouring and understanding the rootsII what needs to close", "putting a bunch of agents to
stitch all this stuff together". One job per open input of `LIVE_PROOF.md`; each result is checked by independent agents
before it is entered here.

**`ManyPoints.ContinuumCore T`** (`Vendor/Whole/Dec25/CircleBox/`, 28 theorems; two checkers, confirmed with caveats). Not
proved. What is now known:
- Any coupling that satisfies the core has `g_n⁻⁴ (n+1) > π²Δ/(2e₀)` for all large `n` and a bounded physical gap, with
  nothing assumed (`core_coupling`, `core_gap_bounded`). The small-coupling comparison window holds none of them.
- The one-box method runs on the circle with the two-way defect `1 − Z(2t,2N)/Z(t,N)⁴`, conditional on one named input,
  `SpaceSpectral T ε` (a symmetric transfer operator along the circle), proved at `ε = 0` only.
- The gap gives `Clustering` and nothing else of the core; `UniformTime`, `SpeedOne`, `Interacting` are untouched.
- Next: `SpaceSpectral` for `ε > 0`; then the three untouched clauses for an actual coupling.

**`WaveRamanujan.SymSqEntire`** (`Vendor/Whole/Dec25/SymSqEntire/`, 7 theorems; one checker, confirmed with caveats). Not
proved. Equivalent with nothing assumed to `RankinDivisible` and to `SymSqSeriesEntire`, the form Shimura's integral gives.
Toward the integral the tree has the theta function under `T²` and `S` (`RH.HeckeDimension.thetaFn_mem`), generators of
`Γ₀(4)` (`Gamma0_four_le_H`), OpenAI's `unfold_tile`, and the weight-0 `eisStar` as a template. Missing: the theta multiplier,
the half-integral weight Eisenstein series with its continuation, the unfolding against theta, the identity with
`L(Sym²)/ζ(2s)`. Next: the design of the integral as one interface module, then one builder per piece (started).

**C7, a Hecke object in a gauge theory** (`Vendor/Whole/Dec25/HurwitzGauge/`, 48 theorems; three checkers: Lean confirmed,
headline corrected). C7 stays open.
- In two dimensions the Hecke eigenvalues are in the observables: Wilson loops `κ_n(p)^A`, an area law with nothing assumed
  (`hurwitz_loop_gap`), the torus partition function as a sum over the level-2 eigenforms (`hurwitz_torus`).
- In four dimensions the theory with `k ≥ k₀(p)` conjugation-averaged Hurwitz steps on each plaquette has a gap uniform in the
  volume (`hurwitz_fourD_gap`), but only because its weight is nearly constant: the same theorem holds for the steps of any
  non-central element of `SU(2)` (compiled by a checker). No 4D observable carries the eigenvalues.
- Next: a 4D observable that does (the Wilson loop of the 4D theory to leading order in the strong-coupling expansion is
  `κ_n(p)^k` per plaquette), positivity of the transfer operator for even `k`, and the density statement as a module.

**Yang–Mills links 5 and 6** (`Vendor/Whole/Dec25/YmChainJoins/`, 32 theorems; three checkers, confirmed with caveats). Both
open.
- Link 5: for `SU(2)` no box of fixed side meets the one-box criterion at all large `β` (`fixed_box_fails`); a small box, if
  there is one, has a side that tends to infinity with `β`. No threshold, no rate, `SU(2)` only.
- Link 6: `UniformGap` is ym_gap's `SliceRatio` at every large side (`uniformGap_iff_sliceRatio`), and one small box at the
  reference coupling gives two of ym_gap's four inputs there. The families are a stand-in until OpenAI's are at this pin.
- Next: the rate at which the box must grow (an upper bound on the defect of a box of side `L₀(β)`); the same lower bound for
  `SU(N)`, `N > 2`; the per-group door of ym_gap as one compiled statement.

**Root II** (`Vendor/Whole/Dec25/RootIILimit/`, 47 theorems; three checkers, confirmed with caveats). Not proved.
- At each finite number of points: the Gowdy lattice evolution is unique and translation covariant; the lowest state is not
  followed by the evolution (`lowest_not_followed`).
- Compactness: a limit field with nine of the thirteen clauses, conditional on `UniformTimes` (equicontinuity in time uniform in
  the number of points). Missing clauses: `time_slice`, `causal`, `signal`, `decoupling`.
- The statement: `RootII'` (evolution and decoupling clauses added, `→ RootII` proved) and `RootIIRen` (also the weaker
  renormalisation; the one to aim at; does not give `RootII`). Neither is known to be satisfiable, and `U = 1` is still allowed.
- Next: `UniformTimes` for the actual insertions; a finite speed bound uniform in the number of points (`LatticeCausal`);
  whether `EvolutionClause` can be met (the overlaps of the lowest states of different times in the limit).
