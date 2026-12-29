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

**Left, of the 24 live `sorry`s the scan found (17 closed, 18 since 2026-12-28):**
- `RH.ClosedPolynomial.hasse_3375`: closed on 2026-12-28 (§180). `RH.SorryFill.ClosedPolynomial.SqrtNegSevenEnd`, the rational
  endomorphism `γ` of `y² = x³ − 35x − 98` with `γ ∘ γ = [−7]`, is a theorem, from the curve's 2-isogeny.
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

**Inputs proved in the ports, wired** (`Vendor/Whole/Dec25/InputJoins/`, 141 theorems; one builder and one checker per join).
- Done with nothing assumed: D1 (the Dedekind functional equation and Weil positivity at every level, for every number field),
  D4 (`SemistableModularity`; every elliptic curve over `ℚ` modular in the Fermat tree's sense), E5 (Alpöge's six-field bundle),
  D9 (OpenAI's Chebotarev for every Galois field), the non-CM of the Frey curve (CM forces an integral `j`), D3, D11, D10, D2 in
  part, E2.
- Stopped at a cone not at this pin: effective Chebotarev under GRH (Zilber–Pink), Serre uniformity (project 07), Szpiro
  (project 10). At a missing map: a Weierstrass curve as one of Alpöge's `AbelianVariety`s (E6, E3). Not done: D5, D8.
- Next: `MazurRibet` (level lowering; OpenAI's port has material, `XL/Fiber/Glacier/Spring.lean`); the three cones; the map.

**`ClassicalLimit.LimitsAreArea`** (`Vendor/Whole/Dec25/LimitsAreArea/`, 33 theorems; checked, confirmed with caveats). Not
proved. Reduced to the published theorem in vague form, or to three named Props (Weyl density on the even side, the Eisenstein
part, the cusp part). The Eisenstein part is unfolded to the wave's coefficients with nothing assumed.

## 16. `NoEscape` proved; the wave doors and the torus joins, checked, 2026-12-25

Three more results of the round of section 15, each entered after its independent checkers reported.

**`ClassicalLimit.NoEscape`: proved, nothing assumed** (`Vendor/Whole/Dec25/NoEscape/`, 26 theorems; three checkers,
soundness, meaning and claims: confirmed, each with its own compiled restatement). `RH.GravityLaw.NoEscapeProof.noEscape`
is the tree's own Prop and fills the field `no_escape` of `Root.OpenInputs`. Six of the eight fields are left.
- The arithmetic theorem needs only `b(1) = 1` and Hecke's recursion at primes: `A(x/y) ≤ 2³² y^{−1/4} A(x)` for
  `A(X) = Σ_{n ≤ X} |b(n)|²` (`mass_ratio`). No bound on the size of `b` enters, so it does not wait for
  `RamanujanPetersson`.
- The wave half is Parseval on horizontal lines and the substitution `t = ny` (`mass_eq`); no Bessel estimate.
- What it teaches: the cusp is closed by the Hecke relations alone. The part of the classical limit that is arithmetic is
  done; what is left, `LimitsAreArea`, is the part that is dynamics (Lindenstrauss). `QuantumUniqueErgodicity` now rests on
  it alone (`que_of_limitsAreArea`).
- Limits: rate `2³² Y^{−1/4}`, empty below `Y = 2¹²⁸`, weaker than the published `(1 + log Y)/√Y`; the odd waves on the
  half table, as the tree defines `NoEscape`.
- Next: `LimitsAreArea ↔ VagueLimitsAreArea ↔ QuantumUniqueErgodicity` with nothing assumed, now that `NoEscape` is a
  theorem; `mass_ratio` for Hecke recursions with a level, for the eigenforms of Eichler's link at every spin.

**`RamanujanPetersson`, `WaveZerosOnLine`: not moved** (`Vendor/Whole/Dec25/WaveDoors/`, 50 theorems; two checkers: the Lean
is sound, nothing counts as progress on either input). The folder is restatements: the wave bound and the Hurwitz walk's
`RamanujanAtTwo` in one form `Band l q := l² ≤ 4q`, and that form written as horizons, bulk time, the critical line,
Frobenius roots, local zeros and the matched gauge weight; `both_inputs_iff_*` hold the two open statements side by side.
The facts proved with nothing assumed are about other objects (Artin Euler factors, divisors of a Dedekind zeta by ERH,
the products `ζ(w−½±it)` by RH). `WaveAngleGroup` is weaker than its docstring (no containment of the Satake angles) and
must not be cited as a Sato–Tate object for the waves.
- What it teaches: the two wave inputs have no door left in the tree that is not a rewording. Every form found so far is
  the bound itself. A proof has to bring in an object the tree does not yet tie to a wave: a Dedekind factor for a wave
  (`DedekindFactor`), a functorial lift (`Sym²`, where `SymSqEntire` is the first step), or a group containing the wave's
  angles with equidistribution in it.

**The hole's torus, covers and closed orbits** (`Vendor/Whole/Dec25/TorusJoins/`, 29 theorems; two checkers, confirmed with
caveats).
- C4 stands with content: the cycle of the hole of `p` is one of the closed orbits the odd trace formula sums over
  (`hole_orbit`, `hole_trace_term`), with length `ℓ(p)`; distinct primes give distinct terms; at `p = 3` the cycle is a
  square (`not_primitive_three`). By computation, not in Lean: a square also at `p = 11, 19, 31`, primitive at
  `p = 2, 5, 7, 13, 17, 23, 29`. The hole's factor of the Selberg product is not done.
- C1 stands as an identity of two independently defined objects: the Gowdy metric on the symmetry torus is
  `e^{−τ} · latQ z` (`quad_torus`), its Epstein zeta is `2e^{sτ}E*(z, s)`. For the hole it holds on one wedge of the
  interior, and the unit periods are put in by definition.
- C3: the bijection of Hurwitz quaternions of norm `ℓ` modulo left units with `P¹(F_ℓ)` is real. The sums built on it are
  relabellings (any 24-to-1 labelling gives the same identity), and the `ℓ + 1` covers are not matched with the `ℓ + 1`
  Brandt neighbours. The plan's C3 is still to do.
- Next: the path of the hole of 3 closes up at half the period (a checker proved it in a check file; into the folder);
  which primes give a square cycle; the covers matched to the Brandt neighbours by a map that carries the Hecke action;
  the Selberg factor; the docstrings the check found stronger than the statements.

## 17. A 4D loop that returns Hecke eigenvalues; the rate of the growing box, 2026-12-25

Two follow-ups of section 15, each built by one agent and checked by another (both: confirmed with caveats).

**C7** (`Vendor/Whole/Dec25/HurwitzGauge/Obs*.lean`, 8 modules, 37 theorems). C7 stays open; its Hecke half has a first
proved instance.
- In the 4D `SU(2)` theory with the density of `k` Hurwitz steps of norm `p` on every face of `(ℤ/L)⁴`, the Wilson loop of
  spin `n/2` round a `T × 1` rectangle is `κ_n(p)^{kT}` up to an explicit error independent of `L` (`hurwitz_loop_fourD`).
  At spins with `M² < |κ_n(p)|` the tension is `−k log|κ_n(p)|` to leading order in `k` (`hurwitz_tension`). The condition
  holds for some even `n` at every odd prime, and at `p = 3` for `n = 6, 8`: tensions `k log 63` and `k log(243/13)`.
- For an even number `≥ 8` of steps the transfer operator is positive (`transferW_dens_nonneg`): the gap of the earlier
  round is the gap of a Hamiltonian.
- What it teaches: the eigenvalue can be read off a 4D measurement, but only because it was put into the weight; the loop
  theorem holds for any nearly constant class weight and any non-central element (`one_point_tension`). The arithmetic is
  the value `κ_n(p)` alone, a sum over the `invDim n` eigenforms of Eichler's link. Width one means the energy of two
  sources one lattice step apart, not a confining tension; at integer spin the large loops are expected to follow a
  perimeter law (argued by the builder from screening, not proved).
- Corrections from the check, made in the records: the eigenforms are those of the link, not all level-2 forms; the
  vanishing at odd `n` is the symmetry `x ↦ −x`, not arithmetic; at `n = 10` there is no newform (there are old forms);
  `hurwitz_tension_ramanujan` bounds the number `−log|κ_n(p)|`, the loop's tension only under the spin condition.
- Next: rectangles of width two; the torus partition function as a trace of the transfer operator for this weight.

**Link 5** (`Vendor/Whole/Dec25/YmChainJoins/Rate*.lean`, 5 modules, 29 theorems). Link 5 stays open.
- A box meeting the one-box criterion at `β ≥ 1` has side `L₀ > (β/(80(2 log β + 58)))^{1/4}` for `SU(2)`, and
  `L₀ > (β/(200N⁶(2 log β + 58)))^{1/4}` for `SU(N)`, `2 ≤ N ≤ 12`, odd `N` included (`side_ge_two`, `side_ge_N`).
- For every `N ≥ 2` the defect of a fixed box is at least `2q(1−q) − ε` at large `β`, `q = (N−1)/N³`; this passes `1/80`
  only for `N ≤ 12`, a limit of the method.
- The missing input is one inequality, `SmallExcess N c`: at each large `β` a torus of side `L ≤ exp(cβ)` with
  `log Z(L⁴) − L⁴f(β) < 1/1280`. Sufficient, and necessary up to a factor 2. For `N = 2` it is the other session's
  `WeakExcess` with a bound on the side.
- What it teaches: the proof weighs the classical action of a twist against an entropy of order `L₀⁴ log β`, so it sees a
  power of `β`. The physical scale `exp(cβ)` needs the running of the coupling, which nothing in the tree's link 5 uses yet.
- Corrections from the check: the other session's `RH.FixedBox.tendsto_boxDefect` already proves the defect of a fixed
  `SU(2)` box tends to `1` (the builder called it a hand estimate) and `log_le_of_small` gave an earlier, weaker rate.
- Next: an upper bound on the defect of a large box from the stiffness bound or the Tomboulis–Yaffe chain (asked for, not
  developed); `SmallExcess` itself.

## 18. Root II's first two inputs: where each one stops, 2026-12-25

`UniformTimes` and `LatticeCausal`, the first two open pieces of Root II's limit (section 15), each built by one agent and
checked by another (both: confirmed with caveats). Neither is proved for the Gowdy lattices.

**`UniformTimes`** (`RootIILimit/Times*.lean`, 16 theorems).
- Proved when the neighbour coupling does not depend on the time (`uniformTimes_static`); the Gowdy lattice frozen at one
  time has a limit field with the nine clauses (`frozen_gowdy_limit`).
- What it teaches: the feared divergence is not there. The zero-point kinetic energy, which grows with the number of points,
  drops out because an insertion is unitary, and the smearing weight `L/(n+1)` exactly pays for the rate `ħZ(n+1)/(2L)`. An
  insertion is uniform in `n` at every coupling. The whole difficulty is the time dependence of the coupling `e^{−2τ}`: the
  metric's own expansion pumps energy into the lattice, at a rate with no uniform bound found.
- The energy above the lowest one grows like `log n` in a free analogue (floating point, 16 to 4096 points; not a proof), while
  the velocity of the lowest smeared mode stays bounded. So the target is `UniformSpeed` (matrix elements of `[H, e^{iΦ}]`), not
  `UniformEnergy`.
- The `log n` is the same growth the check of the circle analogue found for the unrenormalised field
  (`notes/Root.verify.md` item 2): the place where `RootIIRen`'s renormalised insertions should enter.

**`LatticeCausal`** (`RootIILimit/Causal*.lean`, 27 theorems).
- Proved for the coupling cut at a distance `κ`: a Lieb–Robinson bound uniform in the number of points, cone
  `(3κ²/ζ)|e^{−2τ} − e^{−2σ}|` (`gowdyCut_cone`). The bond strength `(n+1)e^{−2τ}/(2LħZ)` grows like `n` in lattice steps,
  so the speed along the circle does not depend on `n`.
- What it teaches: the obstruction is the cusp. `d(z_j, z_{j+1})²` has no bound on the table, and the Lieb–Robinson speed is
  proportional to the bound on one bond, so the cone widens as `κ²` and is lost when the cut is removed. The linear lattice
  gets the Gowdy cone from an energy estimate that uses gradients and not the size of the coupling (`linear_causal`,
  one-sided); carrying that estimate to the table needs the second derivatives of `d²` along the evolved state.
- The builder's remark, not proved: at fixed `ħ` the lattice may change the speed of signals, so the exact cone may need the
  lapse renormalised, and the tree's statement renormalises only `Z` and the insertions.
- Next: an energy-type speed bound on the table (gradients of `d²`, not its size); `CutRemovable` with the cut family fixed in
  the statement.

## 19. `SpaceSpectral` proved; Shimura's integral designed; how the lattice's energy is to be read, 2026-12-25

**`SpaceSpectral T ε`, every `ε ≥ 0`: proved** (`CircleBox/Space*.lean`, 10 modules, 38 theorems; one independent checker:
confirmed). It was the named input of the one-box method on the circle of tables (section 15). `ContinuumCore T` is not
proved; one of its inputs is gone.
- The statement: one list of real numbers `a_i` with `Σ a_i^N = Z(t, N)` for every number `N ≥ 2` of tables.
- What it teaches: the circle of tables has a transfer operator in the space direction, on the closed paths of one table,
  for the interacting theory and not only at coupling `0`. The partition function on `N` tables is the trace of its `N`-th
  power. Time and space are exchanged exactly as in the Yang–Mills one-box method, so that method now runs on the circle
  with nothing assumed: a small box gives the gap.
- How the hard points went (the builder): no Trotter formula in trace norm was needed, Jensen's inequality from both sides
  with explicit errors does it; the risk was mass escaping at `N = 2`, excluded by a mixed integral bounded below uniformly.
- Still open for the core: `CircleSmallBox` at the couplings the core needs (they leave the window where the gap is proved),
  `UniformTime`, `SpeedOne`, `Interacting`.

**`SymSqEntire`: the design** (`SymSqEntire/Shimura/Interface.lean`, compiles). Shimura's integral over `Γ₀(4)` with the theta
function `θ(z) = ϑ(2z)`, unfolded with the theta automorphy factor, the Eisenstein series continued from its expansion at
infinity alone. Six Props and a join; seven builders started. The designer's choices and risks are in the module's
docstring; the Props believed true by numerics are marked there. Absent from the tree and Mathlib and needed:
the theta multiplier, the half-integral weight Eisenstein series, `ξ(½) ≠ 0`.

**The energy of the lattice** (Tom: "the metric expands when energy is pumped into the lattice", "the flipping is energy",
"that's why we have all the thermo derived"). Section 18 called the energy that the changing coupling puts into the lattice
"the whole difficulty". It is the content. Found in the tree and to be joined by name:
- classical: `LambdaEquations` (`Gowdy/Ricci.lean`): `λ_τ` is the energy density of `(P, Q)`, and
  `λ_ττ − e^{−2τ}λ_θθ = −2e^{−2τ}(P_θ² + e^{2P}Q_θ²)`. Energy in, the metric's third function grows.
- lattice: the energy above the lowest state changes at the rate `−2(⟨V⟩ − ⟨V⟩_lowest)` (found by the `UniformTimes` builder;
  not yet a theorem), the same law; `lowest_not_followed`: the state leaves the lowest one. That leaving is the flip.
- thermodynamics: `RH.FlipTemperature` (the flip rate is the temperature), `RH.HeatStep` (heat per step),
  `RH.HorizonHecke.photon_cost` (cost per flip), `RH.FabricEntropy`, `ThermoHalf`, `Horizon.first_law_mass`.
- Two jobs: the lattice's first law with the flip as the heat and the lattice's `λ` obeying the classical law in expectation
  (`RootIILimit/Flip*.lean`); the horizon's first law as the energy balance of the hole's Gowdy metric, and the flip's
  temperature along the Gowdy time (`RootIILimit/Thermo*.lean`).
- My reading, to be tested by those jobs: the `log n` growth seen in the free analogue is the heat of the flips, so the
  uniform statement is the balance and not a bound on that energy.

## 20. Root II: the speed by the energy current, and the end where nothing moves, 2026-12-25

The two follow-ups of section 18, each built by one agent and checked by another (both: confirmed with caveats).

**The speed without the cut** (`RootIILimit/Cone*.lean`, 7 modules, 27 theorems). `LatticeCausal` is not proved; its energy
half is.
- `|∇_z d(z, w)²| = 2 d(z, w)` on the half plane, at `z = w` too (`eikonal`). So the energy current through a bond is bounded
  by the energy density of the bond and its two points, with no bound on the distance: the cusp does not enter.
- For the uncut quantised lattice, every evolution with `IsLatticeFlow`, every vector of the form domain: a weighted energy
  grows by at most `exp(2((n+1)/L) S (e^{−σ} − e^{−t}))` (`gowdy_energy_le`). The cone is the Gowdy cone. `ħ` and `Z` cancel
  in `rate · 2√eps = ((n+1)/L)e^{−t}`, so the doubt of section 18 is answered: the lapse needs no renormalisation.
- What it teaches: energy on the quantised lattice moves no faster than light in the Gowdy metric, and the reason is geometry
  of the table, the same identity that gives the classical wave map its speed. What is missing is the passage from energy to
  commutators, and the obstacle is named exactly: the zero-point energy. Every state has energy at least `4π²` at every point
  at every time (`zero_point`), so "no energy far away" is never true of one state; the statement has to be about the
  difference of two evolutions.
- Next: the energy inequality for the difference of two states (the heat of section 19, which does vanish far away, in
  place of the total energy); it needs the second derivatives of `d²` along the evolved state.

**`UniformSpeed`** (`RootIILimit/Speed*.lean`, 5 modules, 20 theorems). Open at `Z = 1`.
- Proved for the time-dependent Gowdy couplings where `ħ Z (n+1)²` is bounded. Proved degenerate there: when
  `ħ Z (n+1)² → 0` every limit field with dense states stands still and `Clauses` fails (`still_weak`, `not_clauses_weak`).
- What it teaches, read with section 19: `ħZ` measures the quantum fluctuations. Suppress them and the limit exists
  and does not move. The motion of the limit field and the energy above the lowest state are the same thing: no flips, no
  dynamics. So the degenerate end is not a step toward the real statement; the real statement must keep the energy of the
  flips, and the bound to prove is on how an insertion's speed depends on it: `comm_le_root` gives the square root.
- The numbers: the proof closes when the energy above the lowest state times `ħZ` is bounded; the bound proved for that
  energy is `(n+1)²` (it counts all the zero-point energy), the free analogue has `log n`.

## 21. Shimura's integral in Lean: five pieces of six and the join, 2026-12-25

`SymSqEntire` is not proved. It now rests on two arithmetic identities (`Shimura/Assembly.lean`:
`symSqEntire_of_factor : EisArithZero → EisArithNonzero → SymSqEntire`, compiled, standard axioms).

Seven builders, one per Prop of the interface of section 19, each followed by an independent checker.
- Proved and confirmed, each the interface's Prop unchanged: `thetaMultiplier`, `unfolding`, `foldedHolomorphy`, `zeroMode`,
  `localFactors`, `eisFourier` (`EisArith → EisContinuation`), `join`.
- `EisArith`: conditional. All its analysis is proved; the arithmetic of the Gauss-type sums is the two named identities.
- The design held: no constant, range or sign of the interface had to change. Two things the design called absent were in
  the tree and were used by name: `ξ(½) ≠ 0` (`RH.Shot.riemannZeta_ne_zero_of_real`) and the cusp decay of a wave
  (`HeckeWave.cusp_decay`). `ZeroMode` is proved from Rankin's summability, the crude bound `|b n| ≤ n³` not being enough.
- What it teaches: the theta function `ϑ(2z)` and its multiplier on `Γ₀(4)`, a half-integral weight object the tree did not
  have this morning, is now a theorem, and with it the whole analytic side of Shimura's method for the waves of the table.
  The open part is purely about sums of Jacobi symbols: no wave, no integral, no continuation is left in it. The same
  multiplier `κ(c, d)` that is proved for theta is the summand of those sums, so Gauss's sign may come out of
  `thetaMultiplier` itself.
- What is left, exactly: twisted multiplicativity of `K(n, c)` in `c` (Chinese remainder theorem); `K(n, 4p) = K(n, 4)(n/p)√p`
  and `K(n, 4p^j) = 0` for `j ≥ 2` at odd `p ∤ n` (Gauss's sign; in the tree at `p = 3, 5` only); the finite tables at `p ∣ n`;
  the 2-part; the case `n = 0`; the Euler product of `eisZ`. A design-then-build job is on it (`Shimura/GaussInterface.lean`).
- A checker's remark, not compiled: Gauss's sign may also follow from Hecke's equation for `ℚ(ζ_p)`
  (`RH.InputJoins.DedekindFE.completedDedekind_one_sub`) against `rootNumber_mul_rootNumber_inv` (`CyclotomicFE.lean`).

## 22. The flip is the energy: the lattice's first law, the hole's readings, and what Root II's inputs force, 2026-12-25

Ten jobs, each built by one agent and checked by another (all: confirmed with caveats), and one module from a checker's file.

**The first law of the Gowdy lattice** (`RootIILimit/Flip*.lean`, 33 theorems). Tom: "the metric expands when energy is pumped
into the lattice", "the flipping is energy", "that's why we have all the thermo derived".
- `gowdy_first_law`: `dE/dτ = −2ρε⟨V⟩`; the lowest state the same (Hellmann–Feynman): that part is work. The heat `Q = E − E₀`
  has `dQ/dτ = −2ρε(⟨V⟩ − ⟨V⟩_lowest)`.
- The flip is the energy, as identities: `Q = Σ_k (λ_k − λ₀)|⟨e_k, x⟩|²`; `gap × flipProb ≤ Q`; `Q = 0 ↔` no flip; a state in
  the lowest state has flipped within every later interval (`flips_at_once`).
- The energy is the metric: the lattice's mean `λ` (its `τ`-derivative the expected energy density) obeys the classical law
  `d/dτ ∫λ_τ = −2∫gradient` in expectation; the flips are the part of `λ` above the zero-point part.
- The direction, corrected by the builder: energy goes in along `−τ`, the direction in which the symmetry torus grows, and
  there `log g_θθ` grows at `(density − 1)/2`. Along `τ`, toward the singularity, the energy never increases.
- **`heat_unbounded_of_field`**: with `Z` bounded below, a limit field with the clauses forces the heat of the insertion
  states to be unbounded in the number of points. Bounded heat means one state: nothing there. This is the theorem behind
  "it is the content, not the difficulty" of section 19.
- What is not there: an identity between the tree's temperature or entropy and the lattice's heat. The builder read
  `FlipTemperature`, `HeatStep`, `FabricEntropy`, `photon_cost`, `first_law` and found only shared names. The computation in
  the free analogue has the number of flipped quanta, the entropy and the flip probability the same at every `n`, and the
  heat growing like `log n`: heat per flip grows, entropy does not.

**The hole** (`RootIILimit/Thermo*.lean`, 38 theorems). On the Gowdy metric of the rotating hole the six thermodynamic numbers
are limits and integrals of `P`, `Q`, `λ` at a horizon, and `∫λ_τ = 4TS`.
- What it teaches: for the one exact solution with a horizon, the energy of the metric in the Gowdy sense is not the mass; it
  is the heat content `4TS = κA/2π`. Mass and spin are two other charges of the same fields. The first law is a relation
  among readings of one metric.
- Limits: the first law is the tree's, with letters identified; `E = κA/2π` is generic once the two limits are known; the
  surface gravity in the flip rate comes through the tortoise coordinate, whose interior derivative is not in the tree.

**What Root II's inputs force** (`Seed*`, `SeedRun`, `Slice*`, `Billiard*`, with `Speed*` of section 20; insertions of slope
bounded in `n`).
- The gap of the lattice must close like `1/n` (`gap_closes`); it does not at weak coupling (`weakGap`); so `Z ħ n → 0`
  (`core_Z_zero`) and `Z = 1` is out (`no_core_one`). `Renormalised` is incompatible with a field (`renormalised_no_field'`).
- Too small a `Z` and the limit stands still (`still_weak`, `ħZ(n+1)² → 0`); too large and every field is a number
  (`gowdy_all_but_signal`, faster than `√n`; ceiling `ħZ = O(log² n)`).
- What it teaches: the continuum limit exists only if the coupling runs with the number of points, toward the point where
  the lattice's gap closes. This is the same demand as link 5 of the Yang–Mills chain, where a small box has to grow with
  `β` (section 17). Both targets are waiting for the running of the coupling, and the tree's `Renormalised` forbids it.
- Nothing is proved inside the window `1/(n+1)² ≲ Z ≪ 1` except `tests`.

**Joins** (`TorusJoins/Orbit*`, `Brandt*`; `NoEscape/Level*`).
- The hole's orbit turns 1, 2 or 4 times, by the units of `ℤ[√N]`, `N = p((p+1)/2)²`: a statement about `ℚ(√p)`.
- The cover's period lattice is the kernel of the quaternion mod `ℓ`; left ideals of norm `ℓ` are the annihilators of the
  `ℓ + 1` lines. This is the first statement of C3 that fails for an arbitrary relabelling.
- `link_mass_ratio`: the cusp arithmetic of `NoEscape` holds for the forms of the Hurwitz walk at every spin, one constant.

**`LimitsAreArea`** (`After*`): equivalent with nothing assumed to quantum unique ergodicity and to the bare existence of the
limits. Still Lindenstrauss's theorem.

**`MazurRibet`**: open, and not needed for the end of the Frey route, which OpenAI's Beal already gives in the tree.

## 23. `SymSqEntire` compiles with nothing assumed, 2026-12-25 night

`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire : RH.GravityLaw.WaveRamanujan.SymSqEntire` (`Shimura/Proved.lean`),
standard axioms. Every one of the fourteen pieces was confirmed by its own checker; the chain as a whole is being checked by
three more (soundness, meaning, claims), and until they report the proof page keeps the input in its open list.

The last piece, the coefficients of the weight-½ Eisenstein series as quadratic `L`-values (section 21), went the same way
as the integral: one designer, an interface of seven Props (`GaussInterface.lean`), seven builders in parallel, seven checkers.
- The designer removed the division from the multiplicativity: with `oddG n m = ε_m⁻¹ Σ_y (y/m) e(ny/m)`,
  `K(n, 2^a m) = K(n, 2^a)·oddG n m` exactly, all signs cancelling after one use of reciprocity.
- **Gauss's sign** is now a theorem of the tree at every odd prime (`gaussSign`). The builder took Hecke's route, not the
  theta limit: the functional equation of the Dedekind zeta function of `ℚ(ζ_p)`, which entered the tree this morning from
  Alpöge's port (`InputJoins/DedekindFE.lean`, section 15), against the factorisation into Dirichlet `L`-functions, forces
  the product of the root numbers to be 1.
- What it teaches: a join made in the morning for another reason (Weil positivity for every number field) supplied the one
  classical fact that stood between the tree and Shimura's theorem in the evening. The route from an open input of Root I to
  a theorem took one day and three interfaces; the proofs were written by fourteen agents that never saw each other's work,
  only the Props.
- What it does not give: nothing on `RamanujanPetersson` or `WaveZerosOnLine`. The symmetric square being entire is the
  first step of the functorial route to them (section 16), not a bound.

**The whole-chain check, same night.** Three independent checkers (soundness, meaning, claims): confirmed, confirmed with
caveats on wording, confirmed. `symSqEntire` is a closed theorem of the tree's own `SymSqEntire` and fills the field
`symSq_entire` of `Root.OpenInputs`; a walk of the 141,289 constants of its proof finds the three standard axioms, no
`sorry`, and no use of `OpenInputs` or of another open input. Not vacuous: waves exist; no integral or sum is `0` by default
where its value is used; the folded and unfolded integrals are nonzero at some `u`; the entire function is nonzero at `1`.
The checkers derived the classical form from it: an entire `G` with `G(1 − w) = G(w)`, `G(1) ≠ 0`, equal to the Gamma factors
times the Euler product of `L(Sym²)` for real `σ > 1`. Root I has five open inputs.
- To keep with the statement: odd waves of level one; the Maass case of Shimura's method (Gelbart–Jacquet 1978), with no
  `GL₃` lift; the proof term contains OpenAI's ERH port (the continuation of the Dedekind zeta function, through `gaussSign`)
  and Alpöge's Dedekind functional equation; no bound; no theorem takes `SymSqEntire` as a hypothesis yet, so
  `rootI_conditional` is not strengthened by it.
- A possible clean-up, from a checker: a continuation of `ζ_K` built from Hecke's equation alone would take the ERH port
  out of the proof.

## 24. Temperature, entropy and the lattice's heat, joined on the linear lattice, 2026-12-25 night

Tom: "we have to join the temperature and entropy and lattice heat come on". Three results, each built by one agent and
checked by another.

**The join** (`RootIILimit/Heat*.lean`, 9 modules, 48 theorems; confirmed with caveats). On the mode equations of the linear
Gowdy lattice, each mode started in its lowest state:
- the flip is Bogoliubov's number `B = |β|²`, with `|α|² − |β|² = 1`; the heat is `W·B`, the mean energy of an explicit wave
  function; nothing has flipped with probability `∏ 1/|α_k|`;
- the entropy is `(1+B)log(1+B) − B log B`, the entropy of the count of quanta in one mode of a pair `k, −k`; the temperature
  is its conjugate, which is detailed balance and the tree's Planck relation;
- `dQ = Σ T_k dS_k + Σ B_k dW_k`: heat is temperature times entropy plus the work of the changing frequencies;
- **`flips_not_heat`**: the number of flips, their entropy and the probability that nothing has flipped are bounded for every
  number of points; the heat grows like `log n`, from both sides.
- What it teaches: refining the lattice does not make more flips. It makes each flip cost more. The entropy is a property of
  the universe at a time; the heat is a property of how finely it is cut. A uniform statement about the quantum Gowdy metric
  should be about the flips and their entropy, and the heat should be allowed to grow.
- Toward the singularity a fast mode's temperature tends to `1/2π`, and in the tortoise clock that is `κ/2π`: the flip rate,
  and the temperature the tree's Hawking packets have. Two computations that agree; one is not derived from the other.
- NEG: the hole's energy `4TS` is not the heat of a gas of modes at its temperature and entropy; that gas has `TS/2`.
- Limits: the first law in this form is the chain rule once `T` is defined as the conjugate of the entropy; the summed entropy
  counts each pair twice; the step from the wave function to the pair's amplitudes is not formalised; nothing is proved for
  the table, where a bound on the entropy does not bound the heat (`entropy_not_heat`).

**The hole's rate** (`ThermoTort*.lean`; confirmed). `κ₊` is the only rate at which the hole's path can approach the horizon
in a tortoise coordinate, so the flip rate is the surface gravity by a theorem and not by a definition. `M` and `J` are Komar
integrals of the Gowdy fields at the horizon.

**The window** (`Window*.lean`; confirmed with caveats). `core_window` states the necessary conditions as one theorem. No
field is proved inside. Two named statements would close it from above, `ExpGap` and `BoundedVelocity`; neither is proved.
The gap of the lattice at strong coupling is not known from either side.

Running: Gibbs' inequality on the tree's own lattice (entropy `≤` heat over temperature plus `log Z`, with `Z` the partition
function of the one-box method), Planck and Cardy for the lattice's modes, the rotating hole's action.

## 25. Temperature, entropy and heat on the tree's own lattice; one pair of equations for three bodies, 2026-12-25 night

Three jobs on Tom's order to join the temperature, the entropy and the lattice's heat, each built by one agent and checked
by another (all: confirmed with caveats).

**On the tree's lattice** (`RootIILimit/Gibbs*.lean`, 6 modules). No linearisation, every finite number of points, nothing
assumed.
- Gibbs' inequality: for every state and every temperature `T`, `entropy of the flips ≤ heat/T + log Z(1/T)`, with `Z` the
  partition function `circleZ` that the one-box method and `spaceSpectral` are about. Equality exactly at the thermal weights.
- `dQ = T dS` along the thermal states, each heat with exactly one temperature, and the thermal state with the most entropy
  at its heat. With the coupling `e^{−2τ}` running: `d(ρQ) = Θ dS − 2ρε(⟨V⟩ − ⟨V⟩_lowest)dτ`.
- What it teaches: the three bodies of work that had only shared names are one relation. The heat of `heat_hasSum` (the
  flips), the partition function of the one-box method (the gap), and the hole's `βM − I = A/4G` (the area law) are the two
  sides and the equality case of one inequality. The temperature is the Euclidean time of the box.
- What it does not say: that the evolved state is thermal; a bound uniform in the number of points; von Neumann's entropy.

**Three bodies** (`ActionHeat*.lean`, 4 modules; with `GibbsHole.lean`). The lattice's thermal states, the anti-de Sitter hole
and the rotating hole satisfy `S = βE − βΩJ + log Z`, `d log Z = −E dβ + J d(βΩ)`. For the rotating hole, from its Gowdy
readings: `log Z = −βM/2`, never zero (no Hawking–Page point), and the energy of its metric is
`E = 4TS = 4(M − ΩJ − G)` with `G = M/2`: four times what is left of `M − ΩJ` after the free energy. `E = S_R/(πM)`: the
extremal hole has no energy and no right entropy, and `S_L = 2πM²` is the entropy of the extremal hole of the same mass.
- Limits: the common equations are the Legendre relation; the bodies are proved not to be the same; the rotating hole's
  action is a Legendre transform, not a computed Einstein action.

**The thermal lattice** (`Planck*.lean`, 6 modules; linear lattice). Thermal heat and entropy are bounded for every number of
points; the densities `(π/6)T²`, `(π/3)T` appear for a long circle; the tree's Cardy formula is that entropy with `c = 1`, and
with `c = 12J` it is a quarter of the area. `c = 12J` and the two temperatures are inputs.
- With section 24: three kinds of energy on the same lattice behave differently as it is refined. The zero-point energy grows
  like `n`, the heat of the suddenly evolved lowest state like `log n`, the thermal heat not at all. Flips and entropy are
  uniform in the last two.

Corrections the builders made to the briefs: the entropy of the flips is bounded below, not above, by the two-outcome entropy
of the flip probability; the thermal heat is not extensive at fixed length; the right entropy is not the heat.

## 26. The zeta function of an elliptic curve over `ℚ` from its point counts: zeros on `½` and `3/2`, poles on `1`, 2026-12-25 night

Tom, after John Baez's "Post-Millennium Problem 1" (reciprocity and the Grand Riemann hypothesis, whose third consequence is
that the zeta of a variety has its zeros on the lines `Re s = (k + 1)/2` of even `k` and its poles on those of odd `k`): "Build
the join. State ζ(s)ζ(s−1)/L(E,s) from point counts; zeros on ½, 3/2, poles on 1". `Vendor/Whole/Dec25/CurveZeta/`, 3
modules, namespace `RH.CurveZeta`, every theorem below with the three standard axioms only (`#print axioms` at the end of
`HasseWeil.lean`).

- **The points over every `𝔽_{pⁿ}`** (`PointCounts.lean`, `count_eq`, `count_eq_complex`): for an elliptic curve `W` over
  `𝔽_p` and every `n ≥ 1`, `#W(𝔽_{pⁿ}) = pⁿ + 1 − (αⁿ + βⁿ)`, `α + β = p + 1 − #W(𝔽_p)`, `αβ = p`. Built on the Fermat
  tree's trace formula on the Tate module (`trace_frobenius_tateModule_eq_card_add_one_sub`) and its relation
  `σ² − aσ + p = 0` (`rep_sq_sub_smul_add_eq_zero`, `frobCharEqOnPoints`), with `TateModule.finrank_eq_two`. New: the
  Frobenius of `𝔽_{pⁿ}` on the Tate module is the `n`-th power of the Frobenius of `𝔽_p` (`rep_frobN`); the base change of
  `W` to `𝔽_{pⁿ}` and `W` are one curve over `𝔽̄_{pⁿ}` by `rfl`, so the two Tate modules are one module. Checked against
  Sage's counts for four curves and `n ≤ 5`, the supersingular `y² = x³ − x` at `p = 7` among them (all equal).
- **The local zeta function** (`LocalZeta.lean`, `localZeta_eq`): `exp (Σ_n #W(𝔽_{pⁿ}) p^{−ns}/n) =
  (1 − p^{−s})⁻¹ (1 − p^{1−s})⁻¹ (1 − a_p p^{−s} + p^{1−2s})` for `Re s > 2`. No Hasse bound is assumed: the count at `n = 2`
  is not negative, so `|α|² ≤ p² + p + 1 < p⁴`.
- **The global zeta function** (`HasseWeil.lean`). `zetaFactor`: at a good prime Weil's factor from the counts of the
  reduction of a minimal model (`redCurve`); at the finitely many bad primes the motive's factor (Mathlib's point type counts
  only the nonsingular points of a singular cubic). `hasProd_zetaFactor`: the Euler product converges to
  `curveZeta E s = ζ(s) ζ(s − 1) / L(E, s)` for `Re s > 2`, matched to Mathlib's local polynomial by OpenAI's
  `localPolynomial_eq` and `redPair_equiv`.
- **Zeros and poles, right of `0`.** `zeros_on_lines`: every zero is on `Re s = ½` (from `ζ(s)`) or `Re s = 3/2` (from
  `ζ(s − 1)`), `L(E, s) ≠ 0` there and the function is holomorphic there; from `RH.riemann_hypothesis` (Alpöge) and OpenAI's
  `curveL_zero_re_eq_one`. `poles_on_line`: every zero of `L(E, s)` other than `s = 1` is on `Re s = 1`, the numerator does
  not vanish there, and it is a pole of exactly its order. `pole_one`: the pole at `s = 1` has order `rank E(ℚ) + 1`
  (`order_curveL_eq_finrank`, the rank statement of BSD). `pole_two`: a simple pole at `s = 2`, from `ζ(s − 1)`.
- What it teaches: Baez's lines for a curve are three proofs that do not know each other. Fermat's tree gives the counts (the
  rationality of `H¹` at every good prime), Alpöge gives `H⁰` and `H²` (one theorem, `ζ`, used twice, shifted by one), OpenAI
  gives `H¹` (the Riemann hypothesis for `L(E, s)`). BSD then reads off the order of the pole at `s = 1`: the zeta function of
  the curve sees the rank as `−ord_{s=1} = rank + 1`.
- Correction to the statement as Baez gives it: the poles are on `Re s = 1` except the simple pole at `s = 2`, the pole of the
  motive `ℚ(−1)` of `H²` at the edge of its strip; the pole at `s = 1` is the same kind of pole for `H⁰`, merged with the zeros
  of `L(E, s)`. Not proved: the bad primes from point counts (the counts of a singular cubic, `pⁿ − a_pⁿ` nonsingular points,
  which would add `∏_{p | N}(1 − p^{−s})`, zeros on `Re s = 0` only); the higher symmetric powers of OpenAI's 19 December
  paper, which their Lean does not formalize either.

## 27. The running of the coupling in Root II: it runs to zero at every time, and what that does to the insertions, 2026-12-25 night

Tom: "keep going on the running of the coupling". First a reading with no Lean (seven readers, a synthesiser, a checker),
then two finders who returned the table of tree hits for each statement and wrote no Lean, then two builders held to that
table. `RootIILimit/Run{Gap, Physical, Cover, Tests}.lean`: 4 modules, 56 theorems with `#print axioms`, standard, no `sorry`,
in `Vendor.lean`. Three independent checkers: soundness confirmed; meaning confirmed with caveats (one sentence false as
worded, corrected); `RunTests` confirmed.

**What it comes to.**
- The gap of the lattice is bounded by the square of the slope of the insertions (`gap_le_scale`), and the rate of the Gowdy
  evolution is `ħZ(n+1)/2L` (`gRen_rate`). Together: at the slope the window statement allows, `C/√(ħZ)`, the gap of the
  evolution in the time `τ` is bounded in the number of points at every time (`rate_gap_bounded`). With the uniform gap at
  weak coupling (`weakGap`) the coupling factor runs to zero, `Z ħ n → 0` (`Z_zero_normalised`), for any choice that proves
  `GowdyExistenceWith` with such insertions (`root_gap_bound`). So the coupling of Root II does not run to a value: `g² = ħZe^τ`
  tends to `0` at every time, in the window statement as it does for bounded slopes (`core_Z_zero`).
- The clause `tests`, tried on constant test functions, then says what that normalisation costs
  (`tendsto_charFun_of_uniformTests`): an observable scaled up by `1/√Z` needs its average over the whole lattice to tend to
  `0` in the starting states. Where one observable is bounded below by a positive constant this fails, and there are no limit
  fields either (`not_uniformTests_scaled`, `not_hasFields_scaled`). So the factor that the running puts on the insertions
  cannot be put on the part of the field that is constant along the circle, unless that part is centred.

**The modules.**
- `RunGap`. `gap_le_scale`: if every sequence of lattices has a further subsequence with a limit field that has the clauses
  and the clause on the evolution (`HasFields`), and the insertions at the time `τ` have slope at most `C·S(n)`, then
  `(n+1)·gapN ≤ C·S(n)²` for every `n`, for any coupling. Stated from the limit fields, in the form of `root_ceiling`, so it
  applies to `RootIIRen` and `RootIIWindow` themselves (`hasFields_of_root`) and not only to the route through `CoreInputs'`
  (`hasFields_of_core`). `gap_closes` is the case `S = 1`, `gRen`, recovered in an `example`.
- `RunPhysical`. `rate_gap_bounded`, `physGap_bounded` (normalised slopes: the gap of the evolution is bounded; the two units
  differ by `e^τ`, `physGap_eq_rate`); `rate_gap_zero` (bounded slopes: it tends to `0`); `Z_zero_normalised`;
  `coupling_floor` (any coupling, bounded slopes: one `ε₀` with `ε₀ < eps g n τ` for all large `n`, at every time);
  `box_time` (a box of the one-box method at these couplings needs a time bounded below in units of `τ`);
  `root_gap_bound`, `exists_gap_bound`, `renWindow_iff_of_limits` (where the fields exist the clause `Z → 0` inside `RenWindow`
  is forced by the rest). Conditional on the unproved `ExpGap`: `log_zero_of_expGap`, `zLog_excluded_of_expGap`.
- `RunCover`. A factor `Z(ħ, n)` with `Z → 1` as `ħ → 0` at each `n` has the covariance of the covers for one `c ≠ 0` exactly
  when it is `1` (`covariant_iff_one`), and then has no limit fields (`no_fields_covariant`,
  `no_fields_covariant_normalised`). A factor that depends on the circle through `ħ/L` serves every cover
  (`family_covariant`).
- `RunTests`. `tendsto_unscaled_of_uniformTests` (with insertions `ζ_n·f`, `ζ_n → ∞`, the field of the unscaled observable
  smeared with a constant acts as the identity on every made state in the limit), `tendsto_charFun_of_uniformTests`,
  `not_uniformTests_scaled`, `not_core_scaled`, `no_field_scaled`, `not_hasFields_scaled` (by tightness of the laws, Lévy's
  theorem from Mathlib), `renWindow_not_core` (separating observables in `RenWindow` at the logarithmic point for which
  `CoreInputs'` fails for every table, circle, `ħ`, evolution, rate and phase).

**What the checkers said, and it stands in the docstrings.**
- All of it is necessary conditions. No instance of `HasFields`, `CoreInputs'` or `RootIIWindow` is known; these theorems
  could be vacuous. `RootIIWindow` is neither proved nor refuted.
- The bound on the gap is from above only; nothing bounds `rate · gapN` from below. The first name, "gap equation", was
  dropped for that reason.
- `gap_le_scale` is generic: it uses the evolution only at equal times, the energy an insertion costs, and one pair of
  fields that do not commute. The billiard table enters only through `weakGap`, the Gowdy couplings only through `gRen_rate`.
- `Z_zero_normalised` is the argument of `core_Z_zero` run along a subsequence. For data already in `RenWindow`, `Z → 0` is a
  hypothesis; what is new there is the bound and that the clause is redundant.
- The cover statement needs `Z → 1` as `ħ → 0`: `Z = 1/(n+1)` serves every cover and runs to `0` (compiled by the checker).
  It is a scaling argument, and it does not reach `GowdyExistenceWith`, which chooses `Z` after `L`.
- `RunTests` excludes `ζ·f` with nothing subtracted and one observable bounded below. It does not exclude insertions with a
  constant subtracted, and it does not touch the tree's witness `smoothObs` (every bump vanishes somewhere; compiled by the
  checker). For `smoothObs` with nothing subtracted the first theorem says, on paper, that the average of every bump tends
  to `0`: the points would have to leave every compact part of the table.

**What the reading found already there, and corrected.**
- The Yang–Mills counterpart, the exponent of the box against the running coupling, is ym_gap's `MixingExponent.lean` of
  2026-11-18 (`bounded_below_exponent`, `unbounded_above_exponent`). Not rebuilt.
- "Scale is time" (`flow_cover`, `flow_degree`) keeps the number of points fixed. It is a covariance and not the running; it
  constrains how `Z` may depend on `ħ` and `L` (`RunCover`).
- `ExpGap` is neither supported nor refuted: the one numerical test against it used a circle in place of the table.
- The sign of the running is not settled: the lattice inputs need the bare coupling to fall as the lattice is refined, the
  one-loop law for a target with `Ric = −g` (`isEinstein_gowdyTarget`) points the other way, and nothing joins that theorem
  to `Z`.

**Readings, by hand, not in Lean.**
- The running as a clock. `eps (gRen Z ħ) n τ ≤ ε₀` exactly when `τ ≥ −log(ħ Z ħ n) − ½ log ε₀`. So each lattice has a last
  time before it enters the weak window, where its gap is that of one table and no field survives; `coupling_floor_normalised`
  says that this time recedes to infinity, towards the singularity, as the lattice is refined. `Decouples` asks the limit to
  become independent billiards from a time that does not depend on the number of points.
- The circle as one body. With `Z → 0` the part of the field that is constant along the circle has inertia `L/(ħZ)`, and
  its levels close up (`rate_gap_zero` is consistent with this); the waves, measured in `√(ħZ)`, keep a gap. A constant test
  function against a scaled insertion probes the first with the normalisation of the second.

**Open.** A window statement in which the average over the circle is treated apart (test functions of mean zero for the
scaled insertions, or centred insertions): a choice about the statement. A lower bound on `rate · gapN`. The lower end of
the window from the limit fields. `ExpGap`.

## 28. The window statement with the average over the circle treated apart, and what it keeps, 2026-12-25 night

Tom, on the question whether to write it: "yes write it, then commit and push". `RootIILimit/Split{Statement, Gap, Heat}.lean`,
3 modules, standard axioms, no `sorry`, in `Vendor.lean`. One builder; two independent checkers (soundness: confirmed;
meaning: confirmed with caveats, and it found the main thing below).

**The statement** (`SplitStatement.lean`). `RootIISplit` is a named `Prop`, not known to be satisfiable; nothing proves or
refutes it. Two families of fields by the parity of the field number: the field `2k` is the observable `f k` with a slope
bounded in the number of points, smeared with any test function; the field `2k + 1` may have a slope up to `C/√(ħZ)` and is
smeared only with test functions of mean zero (`Adm`). Every clause of `GowdyExistenceWith` is asked with its insertions
restricted to these pairs (`IsLimitOn`, `ClausesOn`, `EvolutionClauseOn`, `DecouplesOn`), and the classical limit of the even
fields only (`ClassicalLimitEven`). The restricted definitions are verbatim copies: at the predicate `True` each is proved
equal to the original, both directions. `RenSplit` is not empty (`renSplit_zLog`). A constant test function against a field
of the larger slope is not admissible (`not_adm_constTest`), so the argument of `not_hasFields_scaled` has nothing to act on.

**What it still forces** (`SplitGap.lean`). The same two conclusions as `root_gap_bound`, from the restricted clauses:
`Z ħ n → 0` (`split_Z_zero`, without using the clause that assumes it) and the gap of the evolution bounded in the number of
points at every time (`split_rate_gap_bounded`, `split_root_gap_bound`). The admissible pairs play no part in the argument.

**What it keeps, found by the checker** (`SplitHeat.lean`, its theorems with the proofs unchanged).
- The classical limit is asked of the even fields, and their slope is bounded. If the even fields do not depend on the time
  the classical limit fails (`static_no_classical`: the homogeneous vacuum solution whose point `1/4 + i e^τ` moves inside the
  table). Where the heat of the made states is at most `ℓ n` with `ħ Z ℓ → 0`, the even fields do not depend on the time
  (`even_static`), so the statement has no data there, whatever the odd insertions are (`split_no_small_heat`).
- Conditional on the unproved `ExpGap` and a heat of the size `1 + log(n+1)`: no data at all (`split_empty_of_expGap`), the
  same two hypotheses that empty the window for bounded slopes.
- The statement permits the larger slope and does not demand it: `GowdyExistenceWith.split` shows it follows from the
  bounded-slope window statement by numbering each field twice.

**What it teaches.** The difficulty was not only the normalisation of the average. With `Z → 0` a field of bounded slope
moves only if the heat of the states grows at least like `1/(ħZ)`: the motion of the classical solution has to be paid for
in heat, and the fields of the larger slope cannot pay it for the others. That is `core_heat_floor` again (`ħZ ·` heat
bounded below), now as the condition that the split statement cannot avoid. So the constraint that binds Root II is the
heat floor, and the question that decides it is how large the heat of the made states is on the tree's own lattice.

**Open, as choices about the statement.** Whether the odd fields should be tied to the even ones by the factor `1/√Z` (so
that the statement demands the scaled fields). Which fields carry the classical limit. Neither is decided here.

## 29. A batch of joins: the tied statement refuted, one price per transfer, and the vortex as an object, 2026-12-25 night

Tom: "can we make a bunch fo joins please"; "this;" (pointing at the split statement and the threshold across the bodies);
on Navier–Stokes, after a reading that had searched it by name and found nothing: "naviar stokes is about vortex", "it
rotates and stretches votexs". Two readings with no Lean first (the threshold across the bodies; the vortex through the
tree), each with a checker who reopened the files. Then, for every join, a finder's table of tree hits before any Lean, a
builder held to that table, and an independent checker. 19 modules in `RootIILimit/`, `ThresholdJoins/`, `PictureJoins/`,
`RungPrice/`, `VortexJoins/`, all on the standard axioms, no `sorry`, in `Vendor.lean`.

**What it comes to.**
- *Root II.* Section 28 left open whether the odd fields of the split statement should be tied to the even ones by the
  factor `1/√Z`. With the tie the statement is false, for every table and with nothing assumed (`not_rootIISplitTied`). Put
  beside `split_no_small_heat`: both repairs of the window fail on the classical limit, one in time (it needs heat), one
  along the circle (it needs nothing). The lesson is one sentence: with `Z → 0` a classical wave of fixed size is a
  displacement of order `1/√Z` in the units of the waves, so the normalised waves and the classical wave do not sit in one
  limit space made from one reference state.
- *The threshold.* "Gap × weight off the vacuum ≤ energy" is one lemma for the gravity lattice, the Brandt walk and
  Yang–Mills, and for a positive step it is an equivalence: the price is the gap (`ratio_iff_price`). So the uniform gap of
  Yang–Mills is the same statement as one price for all large volumes. The Brandt step is not positive, and that is a real
  difference: Ramanujan bounds both ends of its spectrum, the price sees one.
- *The vortex.* In two dimensions the flux sector of the torus is the torus at four times the area, exactly; at a
  supersingular prime the curve has endomorphisms that anticommute and give a vortex pair in `SU(2)`; the number of lines
  stretched past a threshold cannot grow if the strain at the threshold is below the threshold's growth; an Einstein
  metric flows by scaling, the target of gravity growing and the three-sphere shrinking.

**Root II** (`RootIILimit/`).
- `SplitTied`. `RenSplitTied`, `renSplitTied_zLog` (the condition is met); `W_eq_one_of_scale`: if one field has a limit
  with the continuity clause, a field smaller than it by a factor tending to `0` is the identity in that limit (the laws
  are tight by Lévy's theorem, as in `no_field_scaled`); `even_eq_one_of_tied`; `const_of_classicalLimitEven`: only
  solutions that do not depend on `θ` survive; `not_gowdyExistenceSplitTied`, `not_rootIISplitTied`, with the tree's own
  `wavy_vacuum_in_table`. Checker: confirmed; the refuted statement is `GowdyExistenceSplit` with only `RenSplit` replaced
  (`Iff.rfl` to one written-out shape). It refutes the tied form only.
- `SplitFloor`. The floor I expected (one `ħ`, all large `n`) does not follow, and `floor_model` shows a pattern of numbers
  for which the argument cannot give it. What does follow: `split_heat_along`, `split_heat_floor` (for all large `n`, one of
  finitely many small `ħ`), `split_heat_unbounded` (at every small `ħ` the heat is unbounded in `n`); from above
  `split_heat_square` (an odd insertion at the largest slope adds a bounded heat; the bound stays `n²`); conditional on the
  unproved `ExpGap`: `split_heat_beyond_log`. No bound on the table's heat between `log n` and `n²` is reached.
- `ThermalCollapse`. With `Z` bounded below, at a fixed temperature below `thetaStar` and a late time, the thermal states
  collapse onto the lowest state exponentially in the number of points (`thermal_collapse`), and at a fixed `t` the weight
  off the lowest state tends to `1` as the number of points grows (`thermal_weight_tendsto_one`). The gap alone does not
  decide; gap over temperature against the number of states does. Nothing is said of the made states or of `Z → 0`.

**The threshold** (`ThresholdJoins/`, `PictureJoins/`, `RungPrice/`).
- `HeightGap`. A rational point on a scaling-minimal curve has height `0` or at least `c·log H`, one `c` for all curves
  (`canon_threshold`), and at most `N` points lie below (`canon_below_threshold_card_le`): rewrites of `lang_of_abc`.
  `order_threshold`: BSD with the price and no hypothesis: `L` not vanishing at `1` gives all heights `0`; vanishing gives a
  point of infinite order, and every such point has height at least `c·log H`. The price does not depend on the order of
  vanishing: `L` is the switch, abc the price. `congruent_threshold`: for squarefree `n`, `n` is congruent exactly when
  `y² = x³ − n²x` has a point of infinite order, and every such point has height at least `c·log max(n⁶, 2)` (smallest
  ratio found by the checker: `0.083` at `n = 6`). `exists_canon_ge_iff`: "some point has height at least `X`" says
  nothing, because multiples of a point have unbounded height; that is the form of `FourRows.order_pos_iff_canon_ge`.
- `BrandtGap`, `BrandtGrowth`. The energy inequality of the supersingular Hecke step at every prime level, constant
  `(√ℓ−1)²/(ℓ+1)` (`brandt_energy_gap_every_level`; nine lines on `ramanujan_every_level`). `gap_excludes_continuum`: for any
  symmetric steps with one ratio below `1`, a gap fixed per step and a limit with continuous time and something correlated
  cannot both hold; instances on the supersingular graphs and the rank-16 genus step. The graphs grow: at least `(p−1)/12`
  places (`card_ssPlaces_ge`, the checker's, from the exact count in `Vendor/FLT/Theorems/`), and on the diagonal the
  exclusion is an equivalence (`uniformAtZero_of_connected`).
- `AreaGap`, `IntegralityAcross`. Every hyperbolic triangle group has area at least `π/21`, cusps included
  (`groupArea_ge_klein`); so Hurwitz's `d ≤ 84(g−1)` with equality exactly at `(2,3,7)` for finite orders, the identity
  term of the trace formula at least `r tanh(πr)/84`, the ladder's gap at least `π/(168A)`. The integrality gap `1/42` is a
  minimal area. By the searches made, this is the one place a constant passes from the integrality group to the others.
- `PricePerTransfer`. `price_of_ratio` (symmetry is needed: a `2×2` example in the file), `ratio_iff_price` (positivity is
  needed: another), instances for the Brandt step at every prime level, the gravity lattice's Euclidean evolution, and
  Yang–Mills (`uniformGap_iff_price`). The lemma transports a hypothesis and creates no gap.
- `Arrhenius`. On a half-step family with the bound of Ramanujan: an eigenbasis, energies `0` or at least `(√q−1)²`, and
  the weight off the vacuum at most `(card − 1)·e^{−(√q−1)² t}`; at every prime level with no hypothesis.
- `RungPrice`. The constant of the inequality that the Riemann hypothesis is at each rung (`widen_core_iff_poincare`,
  already with nothing assumed) is positive at every rung `n ≥ 2`, does not fall, and is at least `2 log 2·√n`. The sign
  does not depend on the primes; the size does. It is a price per unit of mass that grows, not one gap.

**The vortex** (`VortexJoins/`).
- `FluxArea`. `(heatTrace t − heatTraceTwisted t)/2 = heatTrace (4t)`, at every genus with the factor `2^{2−2g}`; the vortex
  deficit lies between `e^{−3t}/ymTorus t` and `e^{−3t}/(1 + e^{−3t})` for every `t > 0`; the lattice stiffness tends to it;
  the deficits at areas `t, 4t, 16t, …` multiply back to the partition function. Two dimensions only; the lattice area law
  at every coupling was already there (`torus_stiffness_le_tension`, `torus_flux_bounds`).
- `FrobeniusMass`. For a prime `p ≡ 1 mod 4` the turn built from the trace of Frobenius of `y² = x³ − x` has mass
  `4 − a²/p = c²/p ≥ 16/p` and is not central; mass `0` forces `q` a square. Identifying Frobenius with an `SU(2)` element is
  a choice made in words.
- `SupersingularPair`. At `p ≡ 3 mod 4`, `p ≥ 5`, there are endomorphisms of `y² = x³ − x` with `ι² = −1`, `π² = −p`,
  `πι = −ιπ` whose images in `SU(2)` are a vortex pair of mass `4`, with no hypothesis left. The statements assert the
  relations, not that `π` is Frobenius (the proof takes it to be).
- `VortexStretch`. For a path `F` with `F' = G F` and a threshold `w`: the number of independent lines stretched beyond
  `w` cannot grow if `⟪Fv, GFv⟫ < w w' ‖v‖²` at the singular vectors at the threshold. With `ω = Fω₀` that expression is
  the stretching term of the vorticity equation with no viscosity; `G` is given. It says nothing about solutions of the
  Navier–Stokes or Euler equations.
- `RicciHomothety`, `RoundThree`, `RicciLambda`. The Ricci flow of a metric field, defined; an Einstein metric flows by
  scaling; the Gowdy target (`Ric = −g`) grows as `1 + 2t`, the unit three-sphere (`Ric = 2g`) shrinks as `1 − 4t`; the
  four-dimensional vacuum metrics stand still. The two wave equations of the Gowdy model are the same when the target is
  scaled; the equations for `λ` are not (`kasner_lambda_scaled`, the checker's): a target that has flowed for the time `t`
  is a source of size `t v²` for the four-dimensional metric.
- `FluxSpin`. `2φ(1−φ) ≤ boxDefect ≤ u₊ + 2φ` for a centre element of order two; the lower bound is
  `defect_ge_of_neutral` (`YmChainJoins/RateTrace.lean`) in another form.

**What the checkers corrected, and it stands in the docstrings.**
- Ricci flow: I had reported that classical gravity cannot see the size of its target. False: only the two wave equations
  are blind to it.
- The supersingular pair: "supersingular and heaviest are one condition" is false in general; the quarter turn has mass `4`
  at ordinary primes too.
- `FluxSpin`: the headline was already in the tree, in one of this session's own earlier modules; the finder missed it.
- `VortexStretch`: the worked example does not show that the count differs from the one-line lemma; another example does,
  by hand.
- `BrandtGap`: the docstring said the tree had no theorem for the growth of the graphs. It has the exact count.
- `FourRows.order_pos_iff_canon_ge` is read with "some point"; that form is empty. The file is another session's and was
  not edited.
- Every Root II statement here is a necessary condition; no instance of the limit fields is known.

**Not done.** `¬ FamilyCentreHalves` in ym_gap (two theorems there compose to it; no file says so): that repository was
not touched. The gauge side of the Ricci flow for every simple group (ym_gap's `hatBeta_coarse`, `transfer_ricci`) is
cited, not ported. The fluid's own threshold (energy × enstrophy small against `ν⁴`) is standard theory and not in Lean.

**Open.** For Root II: a statement in which the classical limit is carried by states other than those made from the one
reference state (a reading, from `not_rootIISplitTied`); the size of the heat of the made states on the table. For
Yang–Mills: the vortex area law in four dimensions (`VortexArea`), which in two is now an identity.

## 30. The heat of the made states: what an insertion sees, the three sizes of a kick, and the long wave against the Hecke step, 2026-12-25 night

Tom: "keep going on the heat of the made states". Six read-only finders first, each with a table of tree hits that I
checked. While the first builders ran: "isn't it heat heck wave?", "isn't time complex", "stop you should look at it",
"before delegating", "isn't this RH the 3 waves". None of my finders had been pointed at `HeatStep`, `BoundGivesHeat`,
`WickAngle`, `ModeClock` or `HoleLattice`; I read those files myself and wrote the tables for `HeatHecke` and `TouchHeat`
from them. Nine modules in `RootIILimit/`, each built by one agent and checked by another (one confirmed, eight confirmed
with caveats on wording, all applied and rebuilt), and one written by hand with no second reader
(`PictureJoins/LehmerTurn.lean`), all on the standard axioms, no `sorry`, in `Vendor.lean`. Tom, later the same night:
"sure you're not stuck in your own thinking", "why don't we look at penrose and amplitude work into the work", "lets chill
with the ultracode", "what about the lehmer work", "yes write the lehmer module by hand".

**What it comes to.**
- *The floor is about a classical energy, and the statement's own insertions cannot pay it.* For the Gowdy couplings the
  rate is `ħZ(n+1)/2L` at every time and the coupling is `e^{−2τ}/(ħZ)²`, so `ħZ` plays Planck's constant and `ħZ × heat`
  is a classical energy. A kick of size `t` raises the heat of the lowest state by at most `ħZ · t² · C²Lb²`: `ħZ·K`, `K`,
  `K/(ħZ)` for `t = 1`, `1/√(ħZ)`, `1/(ħZ)` (`kick_heat_le`). On any states whose `ħZ × heat` is bounded, an insertion that
  `RenSplit` permits, even or odd, changes it by an amount that tends to `0` (`split_insertion_free`). A reading, not a
  theorem: such an energy could come only from the evolution between the insertions.
- *The whole heat is not what a field feels.* The commutator of the Hamiltonian with an insertion is the gradient of the
  insertion paired with the gradient of the two states, exactly (`comm_exact`); the coupling, the lowest energy and second
  derivatives do not occur. So a limit field needs, for some field, test function and made state, that the state's gradient
  along that field, times the rate, does not vanish (`core_dir_floor`, `split_dir_along`). On the linear lattice the
  `log n` of the heat sits in waves shorter than any fixed wave (`heat_long`, `heat_short`), and at the logarithmic point
  the floor's inequality holds for the whole heat while a field smeared with bounded weights neither moves nor fluctuates
  (`log_point`, `smeared_dead`). That the new condition implies the old one is not proved.
- *The long wave against the Hecke step.* Over the time `t` no mode of the linear lattice has more flips than `sinh²(t/2)`,
  whatever its frequency, and that is the least upper bound (`occ_le_sinh`, `occ_isLUB`). `t/2` is what the tree calls the
  Wick distance of a Hecke step at `q = e^t`: the bound reads `2√q ‖α‖ ≤ q + 1` with `heckePair q 1` on the right, and the
  probability that one oscillator stays in its lowest state is at least `2√q/(q+1) = cos (wickAngle q)`.
- *What the evolution alone can give.* The heat of the evolved lowest state is at most the drop of the lowest energy
  (`heat_ceiling`), of the same size `(n+1)²` as `heat_square`. On the linear lattice that drop is of the size `n²` where
  the heat is `log n`: almost all of it is work.
- *A kick, exactly.* On the lowest state the energy of a kick is the mean square gradient of its phase, an equality for
  each sign (`enN_kick_eq`), and the commutator with a second insertion is `−2∫(∇s₁·∇s₂)e^{is₂}|vac|²` (`kick_comm`). For
  an insertion read along its own kick `t·h`, with a small phase: `heat ≤ |t|·speed ≤ 2·heat` (`kick_speed_heat`). So at
  the size `1/(ħZ)` the speed is the classical energy up to a factor between 1 and 2, at the moment of the kick. And an
  insertion on the table moves, at every number of points, with nothing assumed (`kick_moves`, `exists_moves`): the first
  such theorem in the tree. No size and nothing uniform in `n`.

**The modules.**
- `SpeedExact` (confirmed). `comm_exact`, for every `Slope C` observable (one derivative), from `form_of_weak_inner`: the
  vector that `mem_form_of_weak` returns pairs with the form domain as the weak gradient does. `comm_current`: for any real
  `β`, the same for the two states, the commutator is at most `‖p‖‖b_q‖ + ‖q‖‖b_p‖`, `b = ∑ g_k ∇_k q + β q`.
  `vac_comm_zero`: exactly `0` on the lowest state of the coupling. `hasDerivAt_latU`: the derivative in time of a matrix
  element of an insertion, for all states of the form domain. `heat_of_speed`: `speed_le` with its `δ` chosen; in the Gowdy
  units `(v₀ − 6C²Lb²ħZ)² ≤ 16C²Lb²·(ħZ·Q)`, empty below the correction. Nothing in it is particular to the table.
- `DirQuiet` (confirmed with caveats). `DirQuiet`, `still_of_dirQuiet`, `no_field_of_dirQuiet`, `core_dir_floor`,
  `even_static_of_dirQuiet`, `split_dir_along`; **`phase_comp`**: the components of `e^{is}u` in the form domain are
  `e^{is}(∇_k u + i g_k u)`, for phases with one derivative; `dir_kick`: one more insertion at the same instant changes the
  quantity by at most `ħZ·CC'LBB'`. Checker: the positive forms `core_dir_moves`, `split_dir_moves` have force only for a
  well-chosen `β` (for `β = 1` they hold with `h = 0`); `β` is given before the word; the figures quoted for `β = 0` are from
  a one-dimensional toy.
- `KickSign` (confirmed with caveats). `enN_kick_sign`: on the lowest state the two signs of a kick cost the same, because
  that state is real (`vac_real`, from `ground_unique`); `enN_kick_le`: one sign costs at most `γ`, where the tree had `2γ`;
  `insertion_near_line_two`; `kick_heat_le` with the three sizes; `classical_energy_step` (any state, any time:
  `ħZ·heat` goes from `x` to at most `(1 + 1/k)x + (k+1)(ħZt)²K`); `split_insertion_free`. Upper bounds only; the kick
  `t = 1/(ħZ)` is outside `RenSplit`.
- `HeatShort` (confirmed with caveats). `heat_long`, `heat_short`, `heat_short_le`; `smeared_speed_dist` (the tree's
  `smeared_speed` weighs the mode `k` by `k`, and its right side grows with `n` for a smooth test function that is not even:
  43 to 2638 between 16 and 1024 points, by the checker; the weight `min k (n+1−k)` is the bounded one); `mode_spread`,
  `point_spread`; `linear_units`, `smear_units` (in natural units the rate times the lattice energy has no `ħZ`, and a
  smeared field of slope `C` carries `√(ħZ)`); `zLog_heat_linear`, `smeared_dead`, `long_dead` (the checker's), `log_point`.
  Words, not theorems: the weights as Fourier coefficients (no discrete Parseval in the tree), the quantised lattice as the
  product of its modes, a line in place of the table.
- `HeatHecke` (confirmed with caveats; table by the main session). `squeeze_invariant` (`X² − D² − C² = 1`, `X = 1 + 2·occ`),
  `occ_le_sinh` (from `|X'| ≤ √(X² − 1)`; it uses of the frequency only `W' = −W`), `occ_ge_sinh`, `pump_ge_uniform`
  (`(1 − ω²) cosh t ≤ 1 + 2·occ`: a slow wave stays within a fixed factor of the largest squeeze at every time), `occ_isLUB`;
  the readings by name: `survival_ge_wick`, `flip_ratio_le`, `al_le_perron`, `al_le_photon`, `heat_le_long`
  (`heat ≤ (ω/4)(1 − e^{−t})²`), `lattice_flips_number`. Checker: every reading is a hyperbolic identity on top of the two
  bounds, with `q` a name for `e^t`; no Hecke operator acts on anything; no mode reaches the bound for `t > 0`.
- `HeatDrop` (confirmed with caveats). `enN_shift` (one identity for the heat at two couplings), `sudden_heat` (the heat of
  a sudden change is the gap between the lowest-energy curve and its tangent), `concaveOn_lowest` (`lowest_le` restated),
  `eps_lowV_le` and `lowV_gowdy` (in the lowest state the mean square distance of neighbours is at most of the size
  `ħZ e^τ` where that is bounded, one constant for every `n`; an average over the links), `heat_ceiling` with its size
  `(1 − e^{−2τ})·K√(1+(ħZ)²)(n+1)²/(2L)`, `energy_two_sided`, `heat_floor`, `heat_rate_bounds`, `heat_deriv_start`,
  `kick_heat_later`, `kick_floor_void`: inside the part of the window where `ħZ(n+1) → ∞` these lemmas cannot show that a
  kick's energy is still there at a later time, because the lowest state's own energy hides it.
- `TouchHeat` (confirmed with caveats; table by the main session). `boost l q = l²/(4q) − 1`; `boost_heckePair`: for a
  complex exponent it is `sinh²((Re ρ − ½) log q) − sin²(Im ρ · log q)`; `rp_iff_no_boost` (the definition rewritten);
  `wave_boost_le` (`lam_le` rewritten); `boost_vacuum`; `touch_flips_isLUB`; `touch_heat`: at a prime `p` the least upper
  bound of the flips of the linear lattice's modes over one touch, the boost of the vacuum's value `p + 1` and the most that
  Hecke's trivial bound allows a wave are one number, `(p − 1)²/(4p)`; `touch_cover` (`flow_degree` at `N = p`). Checker:
  the file's own content is the placement at one number; what the lattice is compared with is its number of flips, not
  `Heat.heat`, which is small for the long waves.
- `MadeAmplitude` (by hand, not checked by a second reader; Tom: "keep going on the amplitude link to the made states").
  The tree's wavefunction of a diagram, `Diagram.psi` (`PositiveGeometry/Wavefunction.lean`), tied to the lattice in three
  places. One mode in imaginary time: `integral_site` (`∫_{η ≤ 0} e^{xη} = psi (site x)`), `response_equation` (the
  response `(e^{aη} − e^{yη})/(y² − a²)` solves the mode's equation with the time turned by `i`, driven by the insertion,
  and vanishes at the end), **`integral_two_site`** (the two-site wavefunction is one insertion read against the mode's
  response to the other: an edge is a mode and its energy the frequency), `response_fill` (integrating out a leaf, the
  tree's `leaf_formula`). A made state of the lattice, `madeAmp X = ∑_k P_k/(h_k + X)` on its levels:
  `madeAmp_le`, **`psi_le_madeAmp`** (`psi (site (X + heat)) ≤ madeAmp X ≤ psi (site X)`, Jensen), `heat_ge_defect`
  (`X² (psi (site X) − madeAmp X) ≤ heat`). Two injected energies: **`madeAmp_pair`**: over the total energy, the pair is
  the sum over the levels of `2h_k` times the two-site wavefunction whose edge has the energy `h_k`, the heat of the level,
  plus the factorised part. Thin: integrals of exponentials, Jensen, an identity of fractions; Part 2 holds for any
  weights and heats. Not proved: that `madeAmp` is a time integral of the return amplitude (the tree has no heat semigroup
  of the lattice); anything for a diagram with two or more edges; real time.
- `KickMoves` (confirmed with caveats). `enN_two_signs` (the mean over the two signs is now an equality for every state),
  `enN_kick_eq`, `enN_kick_smul` (the energy of the kick `t·h` is `t²` times that of `h`), `kick_heat_eq`,
  `kick_heat_classical_eq` (at `t = 1/(ħZ)`, `ħZ·heat` is half a mean square gradient with no `ħZ` written in it; the
  lowest state still depends on `ħZ` through the coupling), `kick_comm_add` (for any state a kick adds
  `−2∫(∇s₁·∇s₂)e^{is₂}|u|²` to the commutator form), `kick_comm`, `hasDerivAt_kick`, `kick_speed_heat`, `kick_moves`,
  `made_moves`, `exists_moves`. Checker: the motion proved with no hypothesis is that of the equally weighted sum over the
  points; the remark that the permitted kick `t = 1` moves the field at a speed tending to `0` covers the even fields only.
- `HeatBench` (confirmed with caveats; table by the main session after reading `PenroseFocusing/`, `PositiveGeometry/`).
  The mode of the linear lattice over the time `t`, in the frame of its own frequency, is an element of `SL(2, ℝ)`
  (`modeBench`, `benchSL`, `bench_evolves`: it carries every real solution from the time `0` to `t`). `trace_modeBench`:
  its trace is `2 Re α`; `defect_modeBench`: its two defects from a rotation, squared, add up to `4·occ`;
  `boost_eq_occ_sub`: the boost of its trace is `occ − (Im α)²`, flips less a turn, the shape of `boost_heckePair`;
  **`bench_chain`**: `boost (√Q · tr) Q ≤ occ ≤ boost (Q + 1) Q` at `Q = e^t`; `flips_of_scale`: a bench that scales has
  flipped at least by its boost; `boost_trace_isLUB`, `exists_scale`: at every `t > 0` some mode is outside the band;
  `mode_focuses`: Penrose's focusing by name, a real solution that starts converging vanishes within `|x/x'|`;
  `mode_step`: a short step is a flight and a lens of power `W²`. Checker: `occ = 0` seems to happen only at `t = 0`, so
  `band_of_no_flips` is a statement about the start; all but the `sinh²` bound holds for any positive frequency; no
  amplitude is derived from a mode (`rotEnergy`, `faces_weight_eq_moment`, the wavefunction's residue are cited only).
- `PictureJoins/LehmerTurn` (by hand, not checked by a second reader). The third marked value of a step's trace is `0`.
  `boost_eq_neg_one_iff`: the boost is `−1`, its least value, exactly at the value `0`; `sq_eq_neg_one_iff_trace`: a real
  step of determinant `1` squares to `−1` exactly when its trace is `0`; `lehmerTau_iff_boost`,
  `lehmerTau_iff_no_quarter_turn` (with `deltaStep p`, the companion matrix of trace `τ(p)/√q`: Lehmer's statement in
  other words), `no_quarter_turn_lt` (below `396156469247999`, from `lehmer_lt_396156469247999`);
  `band_ne_zero_iff_rapidity`, **`deligne_lehmer_iff_rapidity`**: Deligne's bound and Lehmer's statement together are
  `|τ(p)| = 2p^{11/2}/cosh u` for a real `u` at every prime; `dvd_step_energy` (`hram`): `691` divides the vacuum's value
  less `τ(p)`; `boost_line_eq_neg_one_iff`: on the line the pair `q^ρ + q^{1−ρ}` is at the centre exactly when
  `cos (t log q) = 0`; `bench_quarter_turn_iff`. The tree already had Deligne as the window of the rank-16 gap and Lehmer
  as its centre (`deligne_at_iff_window`, `lehmer_at_iff_centre`); this puts the same on the function `boost`. Thin:
  `deltaStep` is written down so that its trace is `τ(p)/√q`.

**What I had wrong, and it is corrected in the files and here.**
- The rate has no time factor.
- The speed a kick gives a field is the gradient of the kick against the gradient of the field, not the Poisson bracket
  of two functions of the positions, which is `0`.
- `1/‖α‖` is the probability that one real oscillator stays in its lowest state, not the amplitude (`psi_survival`).
- The floor is about any admissible bound of the heat of all made states, with the quantifiers of `split_heat_along` and
  `split_heat_floor`; not at one `ħ` for all large `n` (`floor_model`).

**"Isn't this RH the 3 waves".** The three wave inputs of Root I are `RamanujanPetersson`, `WaveZerosOnLine` (both open)
and `SymSqEntire` (proved). In the tree one touch at the prime `p` is the Gowdy time `log p` (`touch_time`), the lattice
flow on a cover of degree `N` of the symmetry torus is the original read `log N` later (`flow_degree`), and
Ramanujan–Petersson is the statement that every Hecke value of every wave is `p^ρ + p^{1−ρ}` with `ρ` on the line
(`rp_iff_line`); off the line the same value has a `sinh` part, the heat of `pairWithin_iff`. Hecke's trivial bound
`‖λ_p‖ ≤ p + 1` (`HeckeWave.lam_le`) is the waves' form of `2√q‖α‖ ≤ q + 1`. So the lattice bound of `HeatHecke` is the
trivial-bound member of that family, attained by the long waves as by the vacuum's value `p + 1`; it is not Ramanujan's
bound and proves nothing about it. The docstring of `HoleLattice.lean` names the missing link: that the map from one
generation to the next acts on a wave by the Hecke operator at `p`. Another session's `HoleComplexTime` (same night) has
the same `½ log q` for the hole of a prime (`prime_ratio`) and Ramanujan–Petersson as all the waves' points on the unit
circle (`rp_iff_circle`).

**Not done.** The ground-state representation `‖b‖² ≤ (slope)·heat` for the good `β`, which would show that the condition
of `DirQuiet` implies the heat floor. A statement of Root II with kicked reference states: the finder's design
(`GowdyExistenceKicked`, sectors indexed by words of kicks, even fields only in the sectors) is on paper; it is worth
writing once a kick is shown to move something uniformly in `n`.

**Open.** A lower bound, uniform in `n` and as `Z → 0`, of the mean square gradient of an observable in the lowest state at
the coupling `1/(ħZ)²`: by `kick_heat_classical_eq` and `kick_speed_heat` it is the one number on which the classical
energy and the speed of a kicked lowest state depend at the moment of the kick (a reading; no limit statement is proved). Any bound of the directional quantity for the evolved reference state on the table. The size of
the table's heat is still between `log n` and `n²`; no input of Root II is discharged, and `RootIISplit` is neither
proved nor refuted.

## 31. Coley's open problems found in the tree, 2026-12-25 night

Tom, on A. A. Coley's *Open problems in mathematical physics* (arXiv:1710.02105): "can we get all the problems in lean that hanve't
been solved and just use th elean we have to solve them", then "I garurent if you look though the lena you'll find solutiosn to 1/2 of
these that are viable", "you have to tell them where to serach", "no just the dag". A first pass counted files per keyword and opened a
handful; Tom's correction made it five read-only searches, one per group of problems, with the DAG as map, each returning exact Lean
statements with status. I checked each table against the source and wrote the joins in `Vendor/Whole/Dec25/ColeyProblems/`; 24
theorems, standard axioms, no second reader.

**What it comes to.** The tree reaches a Coley problem exactly where the problem reduces to an exact family or to ordinary
differential equations: Kerr, Myers–Perry, Bianchi IX, Gowdy, lattice gauge theory at strong coupling. Two of the 42 are solved as
stated (BS14(B) from OpenAI's existence theorem, entering as a hypothesis; H6(i)); about a dozen have a theorem on a named class; the
rest need the Cauchy development of general data, which the tree does not have beyond one chart of `ℝⁿ`.

- *Kerr's one metric carries its invariant, its Weyl scalar, its mass and its area.* `kretschmann_invariant` removes the hypothesis of
  `kretschmann_pullback` by `riemannLow_antisymm_left`; `kerr_kretschmann_weyl`: `K(kerrBL M a) = 48 Re Ψ₂²` with `Ψ₂ = −M/(r − i a cos θ)³`,
  `RH.HoleComplexTime.weyl`, which had been a definition beside the metric; `penrose_kerr_komar`: with `c` the Komar charge over the outer
  horizon (`HoleEnd.komar_mass`, unique by `IsHorizonCharge.unique`) and `A` the integrated induced area (`horizonArea`, in a file of its
  own because heavier imports elaborate the same expression with different instances), `8πc² ≤ A ≤ 16πc²`, equality at the top iff `a = 0`.
- *Censorship on the Kerr family holds exactly up to `J = M²`* (`kerr_censorship`): `exists_trapped_iff` (light is trapped somewhere iff
  `a² < M²`), `principal_complete` (past the bound the principal null rays run from `r = −∞` to `+∞`), `no_overspin` (at the bound a scalar
  wave does not push past it).
- *The gap and confinement on one range* (`gap_and_area_law`): `uniformGap_fourteenth` and `wilson_area_strong_su`; the area law's range
  `576(1 − e^{−2β}) ≤ ½` lies inside the gap's `β ≤ 1/14` (`le_fourteenth_of_area`). Lattice, not continuum.
- *Locality and ergodicity on the homogeneous and Gowdy classes*: `bkl_locality_gowdy` (`points_decouple`), `bs3_mixmaster` (`ringstrom`,
  `billiard_ergodic`, `gauss_ergodic`, `gauss_decay`, `era_frequency`), `bs2B_gauss` (`gauss_kuzmin`), `h6i_full` (Mathlib's strong law and
  CLT with the tree's `birkhoff_ae`), `bs5_rotors` (`rotorGap2D`).

**Joins named by the searches and not written.** P13's other inclusion (a Kasner point in one solution's past limit set from `approach` and
`ConeBilliard.free`; density needs a single generic solution whose Kasner sequence is dense, a Liebscher–Béguin theorem, not in the tree); P12
on FLRW with radiation (`IsUniverse.deriv_sq` gives `H² → Λ/3` once `a → ∞`, and maximal solutions are missing); P11 in the cell theory
(`Motion`, `volume_bound`); P4 uniqueness for vacuum Bianchi IX (`exists_mixmaster` with Mathlib's ODE uniqueness); MPF3, `rootI_conditional`
with `waveEdge` and `noEscape` supplied; PF3, `circle_lambda_law` with `energy_tendsto`.

**Not in the tree.** OpenAI's catalog (`intake/raw/openai_knp/formalization.yaml`) lists Lean for relativistic Vlasov–Maxwell (P4's
neighbour), Navier–Stokes and Euler, Liénard cycles (H16) and the Hodge conjecture for CM abelian varieties (M1); none of it is on disk.
P15 (spikes) is now proved (`ColeyProblems/Spikes.lean`, 167 theorems, standard axioms, one builder who first sent the table of
tree hits): the Gowdy-to-Ernst transformation for every solution, joined to the tree's `gowdy_isVacuum_iff` and the cycle exchanges of
`WallCrossing` (`rel_equations_iff`); the hyperbolic speed invariant under every isometry of the target; an explicit true spike from
Kasner, and a periodic T³ one to which the tree's `bkl_locality_gowdy` applies (`periodic_spike`). What it teaches: a true spike is the one
point that missed the curvature bounce. The Taub bounce sends the velocity `w ↦ 2 − w`; at the spike the velocity is `2 − v > 1`, the value
before the bounce, and every neighbour has `v`. So a generic singularity theorem must be pointwise and allow a set of exceptional points where
the velocity leaves `(0, 1)` and convergence is not uniform; the decoupling time near the spike grows like `log(1/|θ|)/(1 − v)`, the
classical counterpart of the `log n` of `no_uniform_time` (a parallel, not a join).

## 32. Laugesen's operators for the zeros of ζ, and Hilbert–Pólya as the question of simple zeros, 2026-12-25 night to 12-26

Tom: "look at the newest paper donwloaded", "we have a substainial lean", "see if it comes out and then chase hilbert polya", "Build the
bridge", "keep chasing hilbert polya", "Prove the eigen-equation". The paper is R. S. Laugesen, *Riemann zeta zeros as 1-d Dirac
eigenvalues*, arXiv:2612.37040 (`literature/2612.37040v1.pdf`). Lean: `Vendor/Whole/Dec25/ZetaDirac/`, 175 theorems, standard axioms, no
second reader.

**What it comes to.** Hilbert–Pólya asks for an inner product in which an operator with the zeros as spectrum is self-adjoint. For
Laugesen's operators the tree now answers it on every finite piece of the spectrum, and the answer is arithmetic. His kernel is the tree's
(`F(x) = 4Φ(2x)`, Pólya's `Φ`), his Fourier formula (1) is `HZero.H_zero_eq_half_integral` with `H_zero_vendored`, and his scalar
operator is momentum conjugated by the kernel, so its eigenvalues are the zeros of `Ξ` and, on the tree's RH, real. What decides a Jordan
block, and so whether any non-degenerate form can make the operator symmetric, is one number: `∫ w_{λ,1} = Ξ′(λ)/2`, which is also the
Krein norm `−Ξ′(λ)` of his Dirac eigenfunction and equals `ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`. His own Krein form is diagonal on the
eigenfunctions, its signs alternate along the zeros from `+` at the first, and flipped by that parity it is a positive metric for which
his Dirac operator is symmetric. So the Hilbert–Pólya metric for Laugesen's operator is his form times the parity of the zero count, its
weights are `|Ξ′(γ)|`, it exists exactly as far as the zeros are simple, and the Gamma factor in the weights (decay `e^{−π|γ|/4}`) is why
its completion is not `L²`, his non-normality.

- *The scalar operator* (`ScalarSpectrum`): `exists_eigenfunction_iff`, `eigenvalue_real`, `ell_chain`, `exists_chain_iff`; `OnRH`:
  `spectrum_real`.
- *Hilbert–Pólya forces simplicity* (`HilbertPolya`): `real_and_simple`, `hilbertPolya`.
- *Multiplicity one is `ζ′ ≠ 0`* (`SimpleZeros`): `deriv_xiLine_zOf`, `zeroMult_eq_one_iff`, `simple_iff_no_chain`, and with
  `Zeta23.thmA0`, `third_chainFree`: at least `(1/3 − 2ε) N(T, 2T)` chain-free eigenvalues.
- *The Krein norm* (`DiracKrein`): `krein_eq`, by `integral_WD` (one integration by parts, decay from `Phi_bound`, continuity from Hardy's
  `PhiC`); `OnRH`: `krein_at_zero`, `krein_eq_zero_iff`.
- *The Gram matrix and its signs* (`KreinGram`): `kreinPair_eq_zero` (the pairing is `(Ξ(c) − conj Ξ(c))/(λ − μ)`, `conj_xiLine`),
  `kreinForm_span`, `krein_first_pos`, `krein_signs_alternate`, `hpForm_span_pos`.
- *The eigen-equation and symmetry* (`DiracEigen`): `hasDerivAt_Phi'` (from `RH.Hardy.differentiableAt_PhiC_vendored`), `dirac_first`,
  `dirac_second`, `dirac_span`, `kreinForm_dirac_symm`, `hpForm_dirac_symm`.

- *Square integrability selects the zeros* (`EigenL2`): `neg_Phi'_ge` (`-Φ' ≥ κΦ` on `t ≥ 1` from `phi_logConcave` and
  `deriv_Phi_neg`), `kernelF_decay`, `tailF_le` (`∫_x^∞ F ≤ F(x)/(2κ)`), `norm_WD_le_tail`, `memLp_vD`, `eigenfunction_memL2`
  (`Y ∈ L²(ℝ; ℂ²)` at every real zero), `memLp_vD_iff` (`v_λ ∈ L²` iff `Ξ(λ) = 0`). The log-concavity of `Φ` that makes the Jensen
  polynomials hyperbolic is the decay that makes the zeros the `L²` eigenvalues.

- *The metric is not `L²`* (`MetricNotL2`): `integral_norm_hD_sq` (`∫ |u_γ|² = Ξ(0)` for every `γ`), `tendsto_deriv_xiLine_atTop`
  (Riemann–Lebesgue for `sΦ(s)`), `hpMetric_not_bounded_below` and `hpUnit_unbounded` with Hardy's `hardy_xiLine_vendored`: no
  `c > 0` has `c ‖Y_γ‖² ≤ B(Y_γ, Y_γ)`, so the completion over all zeros is a weighted `ℓ²` with decaying weights, not a subspace of
  `L²`.

- *The rate* (`XiDecay`): `integral_shift` (the contour shift of `∫ Φ(u) e^{izu}` to `Im u = y`, by Hardy's
  `horizontal_line_shift_vendored` and `PhiC_decay_vendored`), `norm_xiLine_le` (`|Ξ(z)| ≤ C e^{−y|Re z|}` for `|Im z| ≤ ½`),
  `norm_deriv_xiLine_le` (Cauchy's estimate on circles of radius `½`), `krein_weight_le`: the weights `|Ξ′(γ)|` decay like
  `e^{−y|γ|}` for every `y < π/4`, the half-width of the strip on which Pólya's kernel is analytic.

- *The weights exactly* (`WeightExact`): `krein_weight_eq` (`|[Y_γ, Y_γ]_J| = (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(½ + iγ)|`),
  `norm_Gammaℝ_mul` (`|Γℝ(½ + iγ)| |Γℝ(3/2 + iγ)| = √2/√cosh(πγ)`, Mathlib's `Γℝ(s)Γℝ(s + 1) = Γℂ(s)` with the tree's
  `CohnElkies.norm_gamma_half_add_imaginary_sq`), `logratio` (`log|Γ(¾ + it)| − log|Γ(¼ + it)| = ½ log|t| + O(t⁻²)`, the mean
  value theorem with `Zeta23.StirlingVert.re_digamma_stirling`), `log_norm_Gammaℝ_sq` (`|Γℝ(½ + iγ)|² = √(2π)/√(cosh(πγ)|γ|/2)
  · e^{θ}`, `|θ| ≤ 12/γ²`), `hpForm_span_arith`, `hpForm_span_zeta`. The archimedean factor is `≈ |γ|^{7/4} e^{−π|γ|/4}`, so the
  rate `π/4` is the archimedean factor's own; normalised by it, the metric is `∑ |b_γ|² |ζ′(ρ_γ)|`.

- *What the tree has on `ζ′(ρ)`, joined* (`ZetaPrime`). A search of every folder (derivatives of `ζ`, `ξ`, `Ξ` at zeros,
  Gonek–Hejhal, Mertens, residues, simple zeros, sums over zeros) finds no bound or moment of `|ζ′(ρ)|`: Zeta23's Theorems B
  and C (the 1/2 and 3/4 forms) are stated in its docstrings, their `Final.lean` not in the tree; `mertensSqrt` and `InvZeta`
  go through a zero-free region with no explicit formula over zeros; Gonek–Hejhal is in Sage receipts and notes only. Built
  from the pieces: `zeta_deriv_ne_zero_iff` (multiplicity one iff `ζ′(ρ) ≠ 0`), `third_positive` and `third_positive_onRH`
  (at least `(1/3 − 2ε) N(T, 2T)` zeros per window with `ζ′ ≠ 0`, the normalised metric positive definite on their span),
  `norm_zeta_deriv_le` and `norm_zeta_deriv_subexp` (`|ζ′(½ + iγ)| ≤ K_δ e^{δ|γ|}`, from `krein_weight_le` over the lower
  bound on `|Γℝ|`): the archimedean factor carries the whole exponential rate.

- *The residue form, and the size of `M(x)`* (`MertensResidue`, 2026-12-26; Tom: "Build the residue form", "Prove M(x) = Σ
  x^ρ/(ρζ′(ρ)) and join 1/|ζ′(ρ)| to mertensSqrt"). Mertens' integrand written as `x^s (s − 1) Γℝ(s)/(2ξ(s))`
  (`mertensKernel_eq`), holomorphic at `1`. `residue_zero` (`1/ζ(0) = −2`), `residue_rho` (`x^ρ/(ρ ζ′(ρ))`, from
  `ξ′(ρ) = ρ(ρ − 1)/2 · Γℝ(ρ) ζ′(ρ)`, `hasDerivAt_xi_zero` on `xi_eventuallyEq`); `rect_explicit`, on OpenAI's
  `OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle.residues`: on every rectangle `−2 < a < 0 < b`, `c < 0 < d` with its
  zeros simple and inside, `(1/2πi) ∮ x^s/(sζ(s)) = ∑ x^ρ/(ρ ζ′(ρ)) − 2`. `explicit_formula_of_limits`: the sums over
  `|γ| < T_k` tend to `M(x) + 2 − L` once the right edge tends to `M(x)` (Perron), the horizontal edges to `0` and the left
  edge to `L`; those are hypotheses. The join to Mertens: `mertensSqrt_of_weak` (`|M| ≤ A√x` past `X` gives `MertensSqrt`,
  with `mertens_abs_le_vendored` below `X`), `norm_mellin_le` (`‖∫₁^∞ M t^{−s−1}‖ ≤ 2√X + A/η` at `Re s = ½ + η`),
  `inv_norm_rho_deriv_le` (along `ρ + η`, `η ↓ 0`, with `zeta_mul_moebiusIntegral_eq_one_vendored`: `ζ′(ρ) ≠ 0` and
  `1/|ρ ζ′(ρ)| ≤ A`), `hpForm_lower_of_weakMertens`. Read backwards: `mertens_omega_of_zero` (`|M(x)| > A√x` infinitely often
  for `A < 1/|ρ ζ′(ρ)|`, every `A` at a multiple zero) and, with `RH.Hardy.hardy_xiLine_vendored`, `mertens_not_littleO`:
  `M(x) ≠ o(√x)` with no hypothesis. Each eigenvalue of Laugesen's operator is a wave `√x · x^{iγ}/(ρ ζ′(ρ))` in `M(x)` that
  the others cannot cancel; `M = O(√x)` would be the uniform lower bound `|ζ′(ρ)| ≥ 1/(A|ρ|)` on the normalised metric.

- *Perron for `1/ζ` and the good heights* (`GoodHeights`, `MertensExplicit`, 2026-12-26; Tom: "Build Perron for 1/ζ and the
  good heights", "the reize mean", "I have it in ymgap"). Searched first, every folder and `.lake/ym_gap` by name: the tree
  has the Riesz-mean Perron (`RH.PrimeErrors.riesz_perron`, `mertens_perron`, absolutely convergent), Zeta23's partial
  fraction and its good heights for `ζ′/ζ` (`zeta_logDeriv_partial_fraction`, `good_heights_at`), InvZeta's `1/ζ = O(T^ε)`
  on `Re s ≥ ½ + δ` (`inv_zeta_bound`), the Nov 15 one-sided Riesz readers (Mellin direction, `reader_rel`,
  `mertensReader_rel_vendored`); ym_gap's `LadderGap` cites them; no good heights for `1/ζ`, no lower bound on `|Γ|` on
  vertical lines, no bound on `1/ζ` left of the line. Built: `inv_zeta_good_heights` (Titchmarsh 14.16 on RH:
  `zeta_horizontal_exp`, `logBumpPrim`, `integral_logBump_le`, the average by `exists_notMem_null_le_average` off the
  ordinates); `norm_Gamma_ge` (`Γ(u)|Γ(½ + iτ)| ≤ √π|Γ(u + iτ)|`, `u ≥ ½`, Euler's product termwise),
  `norm_Gamma_mul_cos_ge`, `inv_zeta_reflect`, `inv_zeta_left_line`, `inv_zeta_good_heights_strip`;
  `mertensIntegrand_residue_zero` (`−2`), `mertensIntegrand_residue_rho`, `mertens_rect` (on `Rectangle.residues`), the
  edges (`tendsto_right_edge` by `mertens_perron`, `tendsto_left_edge`, `tendsto_horizontal` like `1/T`), and
  **`mertens_explicit`**: if every zero is simple, `∑_{|γ| < T_j} κ(ρ)((N+1)^{ρ+1} − N^{ρ+1})/ζ′(ρ) → M(N) + 2 − L(N)` for
  every `N ≥ 1`, `L(N)` the integral on `Re s = −½`. The Riesz kernel `1/(s(s+1))` needs only `1/ζ = o(T²)` at the
  heights; the good heights give `T^ε`.

- *Truncated Perron and the sharp cutoff* (`PerronSharp`, 2026-12-26; Tom: "Prove truncated Perron", "Sharp-cutoff Perron
  so explicit_formula_of_limits gives M(x) at non-integer x"). Searched first: the tree's Perron formulas are smoothed
  (`SelbergZeros.Perron.kernel` and `RH.PrimeErrors.riesz_perron`, kernel `x^s/(s(s+1))`; PNT+'s `PerronFormula.lean` in
  `intake/raw/thesis_rh/lean_rh_final/`, `formulaGtOne`, `formulaLtOne`, the same kernel, Lean v4.28). Built:
  `perron_one_term` (`|(1/2πi) ∫_{b−iT}^{b+iT} y^s/s ds − [y > 1]| ≤ y^b/(πT|log y|)`: `perron_gt_one` on
  `[−R, b] × [−T, T]` with the residue `1` at `0`, `perron_lt_one` on `[b, R] × [−T, T]` with none, both by
  `Rectangle.residues`, far edge `≤ T/(πR)`, `R → ∞`); `hasSum_perronInvZeta` (`1/ζ = ∑ μ(n) n^{−s}` under the integral,
  dominated convergence); **`norm_perronInvZeta_sub_le`** (`≤ K/T` against `M(x)` for non-integer `x > 1`, with
  `|log(x/n)| ≥ min(log(x/⌊x⌋), log((⌊x⌋+1)/x))`; unconditional), `tendsto_perronInvZeta`;
  `norm_Gamma_three_halves_mul_cos_ge`, `inv_zeta_left_line_decay` (`|1/ζ(−½ + it)| = O(|t|^{−1/2})`),
  `integrable_mertensKernel_left`, `tendsto_left_edge_sharp`, `tendsto_horizontal_sharp` (`O(T^{−1/2})`), and
  **`mertens_explicit_sharp`**: `explicit_formula_of_limits` with its three inputs proved; if every zero is simple,
  `∑_{|γ| < T_j} x^ρ/(ρ ζ′(ρ)) → M(x) + 2 − L(x)` for every non-integer `x > 1`, `L(x)` the integral on `Re s = −½`.

**Not written.** Lower bounds and moments of `|ζ′(ρ)|` (Gonek–Hejhal); the residue form
without the hypothesis that the zeros are simple; the left integral `L(N)` as the sum over the trivial zeros;
the sum over all zeros in `mertens_omega_of_zero` (Ingham's form), and Zeta23's Theorems B and C. The global parity `(−1)^{n+1}` at the
`n`-th zero is the induction of `krein_first_pos` and `krein_signs_alternate`, not stated on its own.

## 32. Ramanujan for the waves against the unitarity of Bianchi IX, 2026-12-26

Tom: "prove Ramanujan for the waves from the Bianchi IX unitarity if not already done". It was not done: `RamanujanPetersson` is Root I's
open input. One builder, who first sent the table of tree hits (Langlands' tower `ramanujan_iff_symTrivial`, Hecke's bound `lam_le` from
`lintegral_hecke_sq_le`, Born positivity `rankin_pole_bound`, `SymSqEntire`, the evolution `wheelerDeWitt_evolution`, `quantum_walls`,
`WaveBasis`); `ColeyProblems/RamanujanBianchi.lean`, 16 theorems printed, standard axioms, no second reader.

**What it comes to.** Unitarity of the quantum Bianchi IX universe gives exactly the first rung of Langlands' tower, and with the walls it is
strict: `lam_lt`, `‖λ_p‖ < p + 1` for every odd wave. If a wave reached `p + 1`, Cauchy–Schwarz over the `p + 1` covers would be an equality,
every `1/p^{2k+1}` would be a period, the wave would be constant along the horocycles, and the wall at `Re z = 0` would make it zero; the value
`p + 1` is the constant state's (`heckeOp_one`), the vacuum, and the Dirichlet walls derived from Einstein's equations are what exclude it
(`vacuum_excluded`). Unitarity cannot climb: bounding the Hecke operator of every rung by its number of covers is equivalent to the first rung
(`vacuum_every_rung_iff`), and `λ = q + ½` passes every one of those bounds while breaking Ramanujan (`vacuum_every_rung_not_ramanujan`). What
climbs is positivity: Born positivity of the `k`-th symmetric power gives the exponent `1/(2k)` (`ramanujanExponent_of_symPowBorn`, ¼ at `k = 2`)
and Ramanujan in the limit (`rp_of_symPowBorn`); for `k = 1` it is the Born density of the Bianchi IX state (`symPowBorn_one`). For `k ≥ 2`
`SymPowBorn k` is the existence of the `GL(k + 1)` state, the symmetric-power lift, read as a normalisable state of the `T^{k+1}` universe; at one
prime it is the rung itself.

**Not done.** `SymPowBorn k` for `k ≥ 2`; `TwistedRankinSelberg → RamanujanExponent (3/10)` (Luo–Rudnick–Sarnak; the named Prop is the continuation
of the twisted Rankin–Selberg series, uniformly in the character). The tree's machinery stops at the exponent ½, strict at each prime: every single
nonnegative series it has, and `SymSqEntire`, controls one local factor that the rest of the Euler product can absorb.

## 33. The gravity waves as a ferromagnet, and Ramanujan as the absence of bound magnons, 2026-12-26

Tom: "gravity waves are the lattice pertubations", "add in chriality with bulk spin direction and chrila abc packing", "tiny time crystals that
are little blackhole are little little spinning top that align with gravity field lines why lee yang works", "its ike feromagnitac induction",
"try it". Written by hand, no second reader: `ColeyProblems/Magnons.lean`, 7 theorems printed, standard axioms.

**What it comes to.** A Hecke wave is a function of the shape of a lattice in the plane, and its Hecke step adds it over the `p + 1` sublattices
of index `p`: every lattice aligned with its neighbours with weight `+1`, a ferromagnet (`heckeOp_real_nonneg`). That alignment is the one
hypothesis of the Lee–Yang circle theorem in the tree (`RH.HeckeLeeYang.leeYang_circle`: the couplings are neighbour counts, nonnegative and
reciprocal), and on the waves it gives the vacuum on top, `T_p 1 = p + 1`, with every wave strictly below (`waves_ferromagnet`, with `lam_lt`):
the first rung. It cannot give more: two disjoint `K₄` are a `3`-regular ferromagnet whose Lee–Yang zeros are on the circle and whose vector
`(1, 1, 1, 1, −1, −1, −1, −1)` has eigenvalue `3 > 2√2` (`ferromagnet_without_ramanujan`). What Ramanujan is, in the same picture: along the tree of
`p`-adic lattices the wave's profile is Hecke's tower, and it stays within a constant times the band's edge `(k + 1)p^{k/2}` exactly when
`λ² ≤ 4p` (`tempered_iff`); otherwise it is a mode pulled out above the band `[−2√p, 2√p]` of the infinite tree. So Root I's `RamanujanPetersson`
holds exactly when no wave is a bound magnon at any prime (`rp_iff_no_bound_magnon`): an equivalence, not a proof. Ferromagnetic induction
explains the alignment and the vacuum; Ramanujan is the statement that the waves have no other bound states.

**Not done.** The chirality Tom named: the waves are spin 0 and carry both hands (the principal series); a wave with a spin direction and one hand
is a holomorphic form of weight `k`, for which Ramanujan is Deligne's theorem (`FormsRamanujan`, named, not proved in Lean; weight 2 at every prime
level is in the tree). The chiral ABC packing (`RH.AbcStacking`, handedness kept by the flow) is the threefold point of the modular surface, where a
form of weight `k` vanishes unless `6 ∣ k`; not yet joined.

## 34. Triality from the Grassmannian, joined to Lisi's E₈ triality, 2026-12-26

Tom: "build the lattice like from ampludetudiedrons", "Prove it in Lean", "shouldn't we just propose the method for
triality", "Prove and join". `Vendor/Whole/Dec26/GrassmannCluster/{GrassmannE8, Triality}.lean` (`RH.GrassmannCluster`,
standard axioms, `axioms.out`).

**Joined.** The amplituhedron's Grassmannians are lattices: Fomin–Zelevinsky mutation takes the rectangle seed of `Gr(3,8)`
to Mathlib's `E₈` (`gr38_typeE8`), whose determinant 1 and 240 roots are the tree's `RH.E8Hodge.e8_unimodular_vendored`,
`e8_roots_card_vendored` (`gr38_lattice`); `Gr(4,7)` (7 particles) is `E₆`; `Gr(4,8)` (8 particles) and `Gr(3,9)` are `E₇`,
`E₈` with two null directions (elliptic). Triality is native to `Gr(3,6)` (type `D₄`): the shift by two of its six columns
turns the legs of the star seed `{Δ₁₃₅; Δ₁₂₅, Δ₁₃₄, Δ₃₅₆}` (`starVar_rot2`, with the exchange relations proved over any
commutative ring), and `RH.LisiTriality.tri` acts by the same rotation on a star basis of each of the two `D₄` of `E₈`
(`lisi_tri_eq_rot2`).

**Not joined.** The two `D₄` of `E₈` are one `Gr(3,6)` each; no single Grassmannian here carries both with the shift (on
`Gr(3,8)` the shift by two has order 4). The physics reading, generations as the three legs, is a hypothesis.

## 35. Dirac's equation on twistor space, joined to the Kerr hole, 2026-12-26

Tom: "we don't have dirac twistor in here". `Vendor/Whole/Dec26/DiracTwistor/` (`RH.DiracTwistor`, standard axioms, `Axioms.lean`).

**Joined.** `RH.PenroseTwistor.kerr_theorem` says a hole's light directions do not change along `(0, Y, 0, 1)` and `(−Y, 0, 1, 0)`; a function of the
twistor does not change along the same two (`inc_apply`), and that is Dirac's equation for its integral (`weyl_field`), at every spin (`every_spin`). With
`Φ = kerrFun a`, the zeros are the hole's light and the residue of `1/Φ` is `(1, Y₁)/(r − i a cos θ)` (`kerr_spinor`), on `complex_distance` and
`quadric_disc`; the first component is the tree's `g_tt + 1` (`kerr_potential_is_spinor`, on `kerr_dt_eq_re`). The gamma matrices of the thesis
(`Framework.Relativity.DiracCliffordRep`) make it Dirac's own equation (`dirac_iff`).

**The rotors** (Tom: "and our rotors seems like the same thing"; `RotorSpinor.lean`). A three-component rotor of `RH.RotorGap` is the direction of a spinor `(1, Y)`
(`rotorOf`); the energy of two is the square of the bracket of `bracket_eq_interval` (`dotR_rotorOf`); `RotorGap.turn` is `SU(2)` at the half angle (`turn_A`, `turn_B`,
`turn_C`), and `comm_AB`, `comm_AC` hold for the gamma matrices (`gam_comm`). A hole's two light directions are two rotors with `s₁ · s₂ = −1 + 2a² sin²θ/(r² + a²)`
(`kerr_two_rotors`), opposite off the axis exactly at `a = 0`, and the outgoing one is the `K` of `MyersPerryVacuum.RotData` (`kerr_rotor_rel`). 

**Glued and doubled** (Tom: "if it glued together and doubled then yeah it would"; `SpinorSheet.lean`). The rotor gap carries over to spinors: a uniform unit spinor doubled with its
conjugate is a uniform rotor (`map_hopf`, on `exists_leftMul`'s group), the energy `2|⟨ψ, ψ'⟩|² − 1` is `s · s'` (`dotR_hopf`), so a sheet of spinors glued by it is the rotor model
(`sheetPt_eq`) and has the gap of `rotorGap2D` at every coupling (`spinor_sheet_gap`). Not joined: that the light of neighbouring holes has this energy; four dimensions.

**The hole at every spin, and Carter's constant** (Tom: "keep going roger penrose"; `Maxwell`, `HoleFields`, `CarterTwistor`). `1/Φ^{s+1}` has one component along the hole's own light,
`(1/ρ)^{s+1}` (`hole_only_middle`, `hole_strength`): at spin one Coulomb's law from the complex place `ia` (`hole_photon`, with `maxwell_iff`), at spin two `RH.HoleComplexTime.weyl`
(`hole_graviton_is_weyl`), which `kerr_kretschmann_weyl` ties to the curved metric. For light at `M = 0` `KerrGeodesic.carter` is `ṫ² |Φ|²/(1 + |Y|²)²` (`carter_is_twistor`) and the product
of the light's energies with the hole's two rotors (`carter_is_rotors`), zero exactly along one of them (`carter_zero_iff`); with mass, `radial_equation` is such a product (`carter_light`).

**With the mass on** (Tom: "Prove Carter's constant from the twistor with mass on"; `CurvedTwistor`, `CurvedAlgebra`, `YanoConstant`, `WalkerPenrose`). On the tree's `kerrBL M a` and its `covDeriv`,
`Z = (r − i a cos θ)(A + i B)` solves the two-index twistor equation for every mass (`twistor2_eq`), with `ξ = ∂_t` on the right side. `KerrGeodesic.carter` is the size of its imaginary part on the
velocity, for light and for bodies (`carter_eq_size`), so it is conserved by the equation alone (`carter_const_of_twistor`), a second proof beside `hasDerivAt_carter`. `walker_penrose`: along light the
complex number `Z(e, γ̇)` is constant. The mass is not in `Z`, and in Cartesian components `Z` is the coefficients of `kerrFun`'s quadric (`twistor2_flat`, `quadric_place`).

**Dirac's equation in the curved metric** (Tom: "Set up Dirac's equation in curved Kerr and separate it using Z"; `DiracCurved`, `DiracTable` with `A`, `B`, `C`, `DiracGamma`, `DiracKerr`,
`DiracSeparation`). Dirac's operator of any metric from the tree's `christoffel` (`dirac`; `gamma_parallel` fixes its sign and factor). The two things a separation needs are both in `Z`: the frame is its
eigenvectors (`twistor_eigen`), the scale its eigenvalue `ρ`. On `kerrBL M a`, with rest mass `μ`, the equation holds on the scaled products exactly when one constant splits it (`dirac_separation`), as
`KerrWave.separation` does for the scalar wave, on the same `mode`. The reason: `μ ρ = μ r − i μ a cos θ` is a function of `r` plus one of `θ`.

**The electron's constant is Carter's** (Tom: "Build it from Z's imaginary part and tie its constant to Carter's"; `YanoOperator`, `YanoTable`, `YanoTableK`, `YanoKerr`, `YanoCommute`, `YanoCarter`). `yanoOp` is Carter and
McLenaghan's operator of a two-form in any metric; for `yano a`, the imaginary part of `Z`, it is `holeOp`. The `ℓ` of `dirac_separation` is its eigenvalue (`holeOp_eigen`, `electron_constant`), and it commutes with
`dirac` on every `C²` field (`holeOp_commutes`), because the weights `r` and `a cos θ` of its two halves add up to `ρ`. The square of its symbol at a momentum is `KerrGeodesic.carter`, exactly, through
`carter_eq_size` (`holeSymb_sq`), and on short waves `(ℓ/λ)²` tends to it (`constant_tends_to_carter`).

**The three that were open** (Tom: "do all 3").
*The values* (`AngularReal`, `AngularPoly`, `AngularHilbert`, `AngularDense`, `AngularGreen`, `AngularValues`). `ℓ` is real (`constant_real`) and within `max(|aω|, |aμ|)` of one of `±(n + |k| + ½)`, with no smallness
assumed (`constant_near`); without spin it is one of them (`constant_exact`) and each is taken (`constant_taken`). So `ℓ² = j(j+1) + ¼` without spin: Carter's constant with the quarter that makes it a square.
*The short waves* (`LinearPair`, `ShortWaves`). For every body at every point there are exact solutions of Dirac's equation with the body's phase, for every `λ`, in one box (`short_waves`). The join: the determinants of
the radial and the angular pair vanish at the body's momentum, and these are `KerrGeodesic.radial_equation` and `polar_equation`.
*The self-dual hole* (`TaubNUT`, `SelfDualKerr`). `HalphenFlow.flow_ricci_flat` and `self_dual` at the flow with two equal sides are Taub–NUT; the spinning hole with mass equal to twist is that space with its centre moved
(`spin_is_a_move`), by the identity behind `complex_distance` with a real place in it (`centre_moved`). Known on paper (arXiv:2112.03954), new in Lean.

**Each whole number keeps its value** (Tom: "push it and chase"; `AngularExist`, `AngularKernel`, `AngularRegular`, `AngularEach`, `AngularOne`). With the hole's spin on, near each `±(n + |k| + ½)` there is a value of `ℓ`
(`value_near_each`), for every spin; while `max(|aω|, |aμ|) < ½` it is the only one and its solution is the only one (`exactly_one`, `only_one`). So the values with spin are named by the whole numbers without it.

**Two hands, two centres** (`FrameCurvature`, `TwoHands*`). The spinning hole with any mass, twist and spin in imaginary time is a vacuum (`kerrNUT_vacuum`), and its whole curvature is two numbers, `−(M+N)/(r+N+α cos θ)³` and
`−(M−N)/(r−N−α cos θ)³` (`hands_curvature`, `hand_values`): one hand each, each with its own centre. The invariant is the sum of the squares (`kretschmann_kerrNUT`), as the tree's Kerr is `Re Ψ₂²` of two conjugate hands
(`ColeyProblems.KerrMetric`). With `spin_is_a_move`: when one hand is empty there is one centre, and the spin is a change of place. `riemM_frame` is `BianchiNine.ricci_frame` without the condition that the frame's structure is constant.

**Slow in a region** (`SlowPair`, `SlowTwo`, `SlowWaves`). With the action of `radial_equation` and `polar_equation` as the phase, the electron's short waves are slow in a whole box, by one bound for all `λ ≥ 1` (`slow_waves`). The
reason is general: with two opposite frequencies the part that starts empty is driven faster than it can answer and stays of the size `1/λ` (`slow_one_side`).

**The values move by an algebra** (Tom: "work on how the values change with the spin"; `ValueMove`, `SpinAlgebra`, `SpinValue`, `SpinPainleve`). With `D` the angular operator without spin, `A` the matrix of the mass and `Y` that of the
energy, `D A + A D = Y` and `D Y + Y D = A + 2k`. From these two lines: the exact values on `aω = ±aμ` (`line_law`), where `(D − ½ − bJ)² = (D − ½)² − 2kb + b²`; the slopes at zero spin; and an equation for the value alone
(`spinValue_law`), which is Painlevé's third equation along its curves (`painleve_three`, `curve_exists`). The equation and its reduction are Batic, Schmid and Winklmeier's (math-ph/0402047); the proof from the curved metric's
angular equation is new in Lean. The tree had no Painlevé equation. `RootIILimit.hasDerivWithinAt_lowest` is the same slope rule for a lowest energy.

**Every spin** (Tom: "larger spins, where neighbouring bands can touch"; `SortedValues`, `AngularSimple`, `GlobalCut`, `GlobalMove`, `GlobalValue`, `GlobalPainleve`). The bands overlap; the values do not meet. On polynomial pairs of
degree at most `n` the values have an order, by Weyl's inequality (`weyl`) each place moves no faster than the spin, and the limit names every value (`allValue_iff`). Different names are never equal (`allValue_strictMono`), since at a
pole only one solution is bounded (`one_solution`). On `aω = aμ` two neighbours come as close as one likes (`gap_closes`) and the electron's constant passes through zero (`allValue_vanishes`).

**The bound electron** (Tom: "the bound electron, where aω is below |aμ|"; `GlobalFlip`, `BoundPainleve`, `BoundZero`). For `|aω| < |aμ|` the values solve the same Painlevé equation with one sign changed (`bound_painleve`): what is
imaginary far from the hole, `√(ω² − μ²)`, is not imaginary in the angular equation. At `ω = μ` the lowest wave is the same for every spin (`threshold_wave`), so its slopes come from the two relations between the means, without an
integral (`threshold_slopes`). They lead the zero of the constant into the bound region (`bound_vanishes`), and `vanishing_window` says where it can be: the electron turns with the hole, and `|aμ| ≥ |k| + ½`. The tree has superradiance
for a scalar wave (`RH.KerrSuperradiance`) and had nothing on bound electrons. 
**The charge and the horizon** (Tom: "that should tell you exactly about alpha"; `ChargedElectron`, `HorizonBound`). A charge on the hole is only in the radial pair (`diracCharged_kerrSpinor`): the constant `ℓ` does not know `α`. Around a hole with a
horizon no state stays (`horizon_none`). Around a charge alone there is one for every `0 < α < ℓ` (`electron_bound`), with `ℓ² = α² + γ²`, `ω/μ = γ/ℓ`, so `α = ℓ√(1 − ω²/μ²)` and the time of the bound Painlevé equation is `aμ·α/ℓ` (`alpha_is_time`).
This joins `hole_photon`, `allValue_iff` and `bound_painleve`. It does not join `RH.DressedLight`: that equation is about the value of `α`, and Dirac's equation takes every value. The next join is a charge with spin and no horizon.

**The jitterbug on `Gr(3, 6)`** (Tom: "jittberbugging is the resosnece of the lattice", "just stick with the penrose grassmianan amplitudedrone work"; `Vendor/Whole/Dec26/JitterbugPhase/`). Joins `RH.Jitterbug` to the amplituhedron's
Grassmannian: the cell's six axes are a point of `Gr(3, 6)`, and the jitterbug is that point times a phase (`turn_phase`), all shear (`all_shear`), at one frequency (`one_frequency`). The six-gluon denominator on it is `(1 − t⁶)³`
(`poles_eq`): the cuboctahedron is the pole (`resonance`). It is never in the positive part (`never_positive`), so the cell is not a point of the tree amplituhedron. The crossover `t ↦ −1/t` of `RH.HalfTurns` is here the perpendicular space
(`perp_iff`).

**The electron and light's torus** (Tom: "Push and chase U(1)"; `RH.RunningElectron`, `LightTorus`). Each unit of flux through light's torus is one level of the electron in a magnetic field (`flux_is_level`), `g` is the angle `π(1 − g/2)` (`electron_is_light`), and the torus is the limit of the lattice, through the
tree's SU(2) limit `tendsto_tsum_weight` (`lattice_light`). `α` is the unit of area there and drops out of a sum over every area (`unit_drops`). `JitterbugPhase/LightRung` starts the ladder (Tom: "building this up from teh grassmanian up the ladder"):
the jitterbug's phase on `Gr(3, 6)`, glued by the overlap, is light's U(1) (`glue_is_wilson`, `ring_is_light`), and the cell's third turn is `RH.GrassmannCluster.rot2`, triality (`turn_is_triality`). Not joined: `Gr(3, 8)`, two `Gr(3, 6)` and a seam, with its two phases.

**What fixes a coupling** (Tom: "firgure out what forces and selects them"). In the cell at rest three phases along the contacts of a triangle count
`3(1 + t)²/(1 + t²)`, `3` at the octahedron and `6` at the cuboctahedron (`copies_six`), and with no averaging the crease of `Gr(3, 6)` selects the cuboctahedron (`rest_selected`; Tom: "the grassmaninan is not smooth"). Two things fix a coupling in the tree: the neighbour
exchange `RH.ExchangeCoupling` (`coupling_eq`, limit `115830/691²`; at level 167 `RH.Exchange167`), with nothing free, and `RH.ClassGaugeBridge.couplingStar`, one for each `q`; `PrimeSelects` joins it to light's glue on the cell of `Gr(3, 6)`: one `K`, and so one `α`, for each `q` (`prime_fixes_glue`, `band_iff_glue` from `RH.WaveDoors.band_iff_gauge`). The rule for `q` is `RH.HorizonHecke.degree_int`, `q = 2` or `q = 3`; there `1/α` is in `113 … 114` and `51 … 52` (`prime_alphas`), not `137`.
`ExchangeGlue` joins the exchange coupling to light's glue: by one definition (`exch`) the exchange of `RH.Exchange167` on classes and light's on the cells (`exch_classes`, `exch_light`), which is `πα = e²/4` at small charge (`exch_is_charge`). It joins `RH.GapSurvival` and `RH.HorizonHecke` to light:
at every `q ≥ 2` matter inside Ramanujan's bound exchanges more than light at `1/137` (`light_is_not_matter`, `alpha167_is_not_matter`), and light sits at one real `s` between `½` and `1` (`light_place`), a hole's temperature (`light_is_a_hole`). Not joined: an operator of the tree that has a value at that `s`. **Corrected** (`SpaceIsGauge`): there is none on this rung, for a turn of space does not move the point of `Gr(3, 6)` (`frame_proj`) and the flips of three do nothing to light (`flips_miss_light`); light's loop and a Hecke share are of two different steps, and what is said below of light against matter puts no limit on `α`.
`LightPlace` asks what picks that `s`, with `RH.HorizonHecke`, `RH.HorizonFreeEnergy` and `RH.HorizonWindow`. Up the dimensions matter's edge `√(1 − 1/(d − 1)²)` passes light between `d = 4` and `d = 5` (`edge_dim`, `light_clear_iff`), as numbers (`light_clear_iff_whole`, `dimension_brackets`; not a limit on `α`). No other horizon statement picks it: a hole is at rest at every place (`law_allows_every`), the rungs there are empty of zeros (`place_is_empty`), and the whole rung `D = 3` gives `149 … 150` (`whole_rung`). 
`RungEdge` and `LightLadder` do the same on the Grassmannian ladder. The seeds of `gr36_star`, `gr47_typeE6`, `gr38_typeE8` have the edge `cos(π/6)`, `cos(π/12)`, `cos(π/30)` of the vacuum (`rung_edges`); McKay's one vertex more (`mckay_marks`), or the null directions of `gr39_elliptic_E8`, is the vacuum (`closed_is_vacuum`, `nine_is_vacuum`).
The two ladders meet at `Gr(3, 6)`, whose edge is the prime three's, with `WickAngle.wickAngle_three` (`six_is_three`). Not joined: a glue that sees the phase and the turn of the cell together (`frame_overlap`); a Hecke operator on the seeds of `Gr(3, 7)` and `Gr(3, 8)`; the rungs above the ninth.
`ThreeLegs` says why the ladders meet at three, joining `RH.GrassmannCluster.Bstar` and `ρ4`, `RH.Connect.E8Arithmetic.d4Aff`, `RH.Jitterbug.cyc` and Hurwitz's order `RH.DLadder.Four.ℌ` with `card_S_prime'`: the legs of the star and McKay's vertex are the four units `i, j, k, 1`, the prime three has one way to divide for each (`four_ways`),
and triality, the turn by the star's centre, acts on legs and ways alike and keeps the axis `i + j + k` of norm three (`turn_star`, `turn_ways`, `turn_is_cell`). 
`FourFlips` and `WalkOnRung` join that to `RH.HurwitzWalk` and to the tree of `RH.QUE`: a way is a half turn about a diagonal of the cube (`way_is_flip`), the four together are the Hecke operator at three on the waves with the cell's symmetry (`hecke_is_four_ways`), `RamanujanAtTwo n 3` is the edge of `Gr(3, 6)` (`ramanujan_is_edge`), and a shape on the cell is an eigenfunction of the tree of words (`shape_on_tree`), whose letters have no relation (`flips_free`).
Not joined: the star's own operator `hand` with the walk; the shapes with the forms of `RH.EichlerLink.V` as one space (only their numbers, `same_shares`); the longer legs of `E₆` and `E₈`.
`PrimeTwo` and `TwoKeepsAll` do the prime two, joining `RH.EichlerW2` and the jitterbug: the uniformiser of `S_two_mul` is, up to units, the door of any of the three legs (`door_sees_leg`, `doors_meet`), a quarter turn of the cell (`door_is_quarter`), so the sign of the functional equation (`eichler_link_fricke`) is the sign a shape gets in the jitterbug's mirror `t ↔ 1/t` (`two_is_mirror`, `two_signs`),
and on `Gr(3, 6)` that mirror is `θ ↦ π/2 − θ` of light's phase (`two_turns_phase_back`). Two sets no bound on this rung (`two_keeps_all`): its number `113` belongs to the holes in the dimension four. Not joined: a rung on which two is not ramified and has its tree. Not joined: the four-dimensional U(1) lattice as a theorem; the creases of `Gr(3, 8)`. The side work on `α` (the running, `g − 2`, heat, what can select) is set aside in `Vendor/Whole/Dec26/ScratchAlpha/`.

**Not joined.** The turning points; the exact square of `holeOp` against the angular operator of `KerrWave.separation`; the radial pair against `Greybody` and `ModeStability`; the flat
field of spin two against `RH.GravityLaw.Linearised`; the twistor space of the self-dual hole.
Flat space only; the theorems on twistors are Penrose's, new here in Lean.

**Added the same night (Tom: "the grasmanians are glued together", "Prove them"),** `GrassmannCluster/Seam.lean`: the
`Gr(3,8)` seed is two `Gr(3,6)` seeds joined by a seam of three arrows (`seam`), its form is `E₈` in a unimodular basis and
`D₄` on each half (`A38_E8`, `halves_D4`), and on `E₈ / (D₄ ⊕ D₄) ≅ (ℤ/2)²` Lisi's triality cycles the three glue classes
(`glueClass_tri`; 48 + 3 · 64 roots, `glue_root_counts`). Not joined: the seam to `RH.InversionPath`'s tower to rank `8·4ⁿ`.

**And the ladder (Tom: "can you go deeper or higher", "Prove it"),** `GrassmannCluster/Ladder.lean`: every `Gr(3, n)` seed's
all-plus form is one pentadiagonal Toeplitz matrix, factored by its symbol `(1 + z + z²)(1 + z⁻²)` into the hexagonal
(period 3) and quarter-turn (period 4) pieces, and its determinant repeats with period 6 in `n` (`ladder_periodic`,
`ladder_det_mod6`, every `n`). Not joined: the signatures and the frame lattices `II_{10χ−2, 2χ−2}` of the det-1 rungs (Sage only).

**And its lattices (Tom: "prove the signatures and frame lattices too"),** `GrassmannCluster/LadderLattice.lean`: twelve more
vertices are an orthogonal sum, `penta (N + 12) ≅ penta N ⊕ penta 12` for every `N` (`penta_split`), and `penta 12 ≅ E₈ ⊕ U ⊕ U`,
so six more particles add `E₈ ⊕ U ⊕ U` (`ladder_step`) and the rungs `Gr(3, 6χ + 2)` are `E₈^χ ⊕ U^(2χ−2)`, the frame
lattices of signature `(10χ − 2, 2χ − 2)` (`frame_base`, `frame_step`, `frame_chi2`). Not joined: a map from these
Grassmannians to elliptic surfaces themselves; the match is of lattices.

**And the map to the surface, χ = 1 (Tom: "prove the map to elliptic surfaces too"),** `GrassmannCluster/SurfaceMap.lean`:
eight points of the plane (a point of `Gr(3,8)`) give `Bl₉ ℙ²`, whose frame `⟨O, F⟩^⊥ = E₈(−1)` is the `Gr(3,8)` cluster
lattice (`gr38_is_frame`), and each Plücker coordinate goes to the root of the line through its three points
(`plucker_roots`). Not joined: χ ≥ 2 (no plane model; the rungs match frame lattices, `frame_step`, not surfaces).

**And the friezes (Tom: "lets do the simple one first"),** `GrassmannCluster/Friezes.lean`: the `Gr(2, n)` rectangle seed is
the fan triangulation of `RH.PositiveGeometry`'s `Tri`; at its frieze point every fan diagonal is 1 (`fan_diagonals_one`), and
on its interior vertices the lens form `RH.LensIndex.rowForm` is the `Gr(2, n)` cluster lattice `A_{n−3}` (`fan_lens_form`).
Not joined: other triangulations' quivers (flips as mutations), which need the diagonals of a `Tri`.

**And the singularities (Tom: "Prove and wire it", "Lean theorem for every b, plus the joins to the Poincaré note and icosians"),**
`GrassmannCluster/Milnor.lean`: the `Gr(3, b + 4)` seed is the singularity `z² + x³ + y^(b+1)`. Its Milnor lattice by Sebastiani–Thom, the
Kronecker product of the Seifert forms of `A₂` and `A_b` symmetrized, signed by `(−1)^(i+j)`, is the seed's all-plus form entry by entry for every
`b` (`milnor_ladder`, `milnor_iso_ladder`), so the ladder's theorems are about the singularities: `x³ + y², x³ + y³, x³ + y⁴, x³ + y⁵` are `A₂, D₄,
E₆, E₈`, `x³ + y⁶` the simple elliptic `E₈ ⊕ 0²`, `x³ + y⁷` Arnold's `E₁₂` with `E₈ ⊕ U ⊕ U` (`milnor_base`); `y^(b+1) → y^(b+7)` adds `E₈ ⊕ U ⊕ U`
(`milnor_step`, `milnor_frame`); the determinant is `1, 3, 4, 3, 1, 0` by `b mod 6` (`milnor_det`). Joined: the `E₈` singularity's lattice is the
lattice of the 120 unit icosians (`milnor_icosian`, through `RH.Cert.IcosianE8.icosian_isometric_E8`), unimodular (`milnor_E8_det`), and Klein's
invariants of `I*` of degrees 12, 20, 30 satisfy `T² + H³ = 1728 f⁵`, the `E₈` singularity's equation (`klein_relation`; fixed by the order-5
element, `klein_order_five`). This answers the Poincaré note (`intake/raw/plans_2026-12-12/poincare_em/NOTES.md`, p. 5), which had the record's `E₈`
as "the root lattice, not this Milnor fibre". Not joined: Sebastiani–Thom itself (the Milnor lattice is defined by its formula; Mathlib has no Milnor
fibres), the invariance of Klein's forms under all of `I*`, `H₁` of the links `Σ(2, 3, b + 1)` (classically the determinant), and Gompf's nucleus
decomposition `E(χ) = N(χ) ∪ M(2, 3, 6χ − 1)`, which would make the rungs for `χ ≥ 2` pieces of elliptic surfaces (the map `SurfaceMap` lacks).

**And Gompf's nucleus, on second homology (Tom: "prove Gompf's nucleus decomposition too and then show it to me"),**
`GrassmannCluster/GompfNucleus.lean`: `E(n) = N(n) ∪ M(2, 3, 6n − 1)` read on `H₂`, for every `n`. The nucleus of a cusp fibre `F` and a section `S`,
`[[0, 1], [1, −n]]`, is unimodular (`nucleus_det`), `U` for even `n` and `⟨1⟩ ⊕ ⟨−1⟩` for odd `n` (`nucleus_even`, `nucleus_odd`); the Milnor lattice of
`Σ(2, 3, 6n − 1)`, the ladder's rung `b = 6n − 2`, is unimodular and `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)` for every `n` (`milnor_rung_det`, `milnor_frame_all`, by
induction on `milnor_frame` with a recursive index type `FrameIdx`); glued orthogonally they have rank `12n − 2`, determinant `−1`, signature
`(2n − 1, 10n − 1)` (`gompf_split`, `gompf_det`, `gompf_rank`), the K3 lattice for `n = 2` (`gompf_two`). Checked against an independent model for
`n = 1`: `SurfaceMap`'s `I_{1,9}` is congruent over ℤ to the nucleus of `F = 3H − ΣEᵢ`, `S = E₉` plus the Milnor lattice of `x² + y³ + z⁵` (`gompf_one`).
The monodromy: `(T_a T_b)³ = −1`, `(T_a T_b)⁶ = 1` on `H₁` of the fibre, a cusp pair turning it by a sixth, the nucleus and the Milnor fibre inverse
(`cusp_monodromy`, `chain_relation`, `nucleus_milnor_monodromy`). Not joined: the smooth decomposition itself (no 4-manifolds in Mathlib), the
mapping-class relation `(t_a t_b)⁶ = t_∂` that makes `S² = −n`, and an independent model of `H₂(E(n))` for `n ≥ 2`.

## 36. Von Koch for every number field: the zero density and the Riesz explicit formula, 2026-12-26

Tom: "Close both nodes", "Build explicit_formula for ψ_K and zero_density by Jensen, closing von Koch for K". Searched first:
von Koch's converse is proved for every Galois `K` (`RH.RankCircuitsRH.psiBoundK_galois`, `lcmBoundK_galois`, from OpenAI's
RankCircuits `Zeta.psi_effective`, whose ζ_K machinery assumes `[IsGalois ℚ K]`); the record's `RH.ExplicitPull.psi_grh_bound`
pulls Alpöge's outside `explicit_formula_closed` for Dirichlet characters, a tree (`.lake/alpo`) no longer on disk; Alpöge's
port `Ports/AlpogeZeros` has, for every `K`, the growth of `(s − 1) ζ_K` on `Re s ≥ −½` (`v648205.w931557`), `ζ_K = exp L(Λ_K/log)`
(`v648205.v481545.w190263`), `Λ_K ≤ [K:ℚ] Λ` (`w485372`), and a Phragmén–Lindelöf lemma (`w251896`); InputJoins has Hecke's
functional equation (`completedDedekind_one_sub`) and ERH (`RH.AlpogePortErh.erh`) for every `K`; Zeta23 has Jensen's count with
the partial fraction for any `f` on a disc (`logDeriv_partial_fraction_disk`).

- *The zero density* (`Vendor/Whole/Dec26/NFExplicit/ZeroDensity.lean`): `continuation_growth`, `dedekindZeta_lower`,
  **`zero_density`** (`countNear g t ≤ C log(|t| + 2)` for every `K`, every continuation, no hypothesis). The node of the intake
  skeleton, whose definitions and proved links are now in the build (`NFExplicitDefs.lean`). With `recip_bound_of_density`:
  `Σ_{|γ| ≤ T} 1/|ρ| ≤ C log² T`.

- *The two edges* (`LogDerivBound.lean`): the same disc's partial fraction (`disc_data`) gives `|g′/g(¼ + it)| ≤ C log(|t| + 2)`
  (`logDeriv_left_line`: by ERH for every continuation, `IsContinuation.zero_re`, every zero is at distance `≥ ¼` from the line)
  and in every `[Y, Y + 1]` a height `T` with `|g′/g(σ ± iT)| ≤ C log²(Y + 2)` on `¼ ≤ σ ≤ 2` (`good_height`: the two discs at
  `2 ± iY` hold `O(log Y)` zeros, and Zeta23's `exists_far_point` keeps `T` at distance `≥ 1/(2(#S + 1))` from their ordinates).
- *Von Koch for every `K`* (`RieszVonKoch.lean`): not the sharp node `explicit_formula` but the explicit formula of the Riesz
  mean `ψ₁(y) = Σ_{n ≤ y} Λ_K(n)(y − n)`. Its Perron integral `RH.PrimeErrors.riesz_perron` converges absolutely, so the
  truncated Perron formula and its bound near `y = 1` are never needed; `L(Λ_K) = 1/(s − 1) − g′/g` on `Re s > 1`
  (`RH.NFZeta.deriv_eq_of_convolution`, `RH.NFIdeals.idealCount_mul_log`); OpenAI's `Rectangle.residues` on `[¼, 2] × [−T, T]`
  at a good height `T ∈ [y³, y³ + 1]`, residues `((x + h)² − x²)/2` at `1` and `−m_ρ ((x + h)^{ρ+1} − x^{ρ+1})/(ρ(ρ + 1))` at a
  zero (`RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order`, the order as the residue of `g′/g`). On the left edge the
  geometric mean of the mean value bound and the trivial one, `|(x + h)^{s+1} − x^{s+1}| ≤ √(2|s + 1| h) (x + h)^{3/4}`, makes
  the integral converge against `|g′/g| = O(log)`. **`riesz_error`**: `|ψ₁(x + h) − ψ₁(x) − ((x + h)² − x²)/2| ≤
  C (h √y log² y + √h y^{3/4} + 1)`, `y = x + h`. `ψ_K` increases, so `h ψ_K(x) ≤ ψ₁(x + h) − ψ₁(x) ≤ h ψ_K(x + h)`
  (`psi1_sub_bounds`), and `h = √x` gives **`psiBoundK_all`** (`|ψ_K(x) − x| ≤ C √x log² x`) and **`lcmBoundK_all`** for every
  number field. The skeleton's `lcmBoundK_of_criticalLine` holds with its hypotheses (`OpenAICriticalLine`, `HeckeFE`,
  `FiniteOrder`) unused. 62 theorems in the folder, standard axioms.

What it teaches: the Galois restriction was never in the zeros. ERH for every `K` was already in the tree (Alpöge's port), and
the only extra input is a count of zeros near each height; the Riesz mean trades one order of smoothing (the `h √y` loss) for an
absolutely convergent Perron integral, and the monotonicity of `ψ_K` buys that order back.

*Tested* (Tom: "lets test it"), `VonKochTests.lean`, 12 theorems: at `ℚ` the number-field theorem is von Koch's `PsiBound`
(`Λ_ℚ = Λ`, `vonMangoldtK_rat`) and gives Mathlib's `RiemannHypothesis` back through von Koch's converse
(`riemannHypothesis_of_numberFields`): full RH strength, not a weaker statement. Over `ℚ(i)`, `Λ_{ℚ(i)} = Λ + Λ χ₄`
(`vonMangoldtK_gaussian`), so von Koch over `ℚ(i)` minus von Koch over `ℚ` is the prime race mod 4,
`|Σ_{n ≤ x} Λ(n) χ₄(n)| ≤ C √x log² x` (`prime_race_four`), GRH strength for `L(s, χ₄)`. Off the Galois case: `ℚ(∛2)` is not
Galois (`not_isGalois_cbrt2`: a normal closure would contain `ω = β/α` with `ω² + ω + 1 = 0`, degree `2`, which does not divide
`[ℚ(∛2) : ℚ] = 3`), and `psiBoundK_cbrt2` gives von Koch there. Building it met Mathlib's `ℚ`-algebra diamond on `AdjoinRoot`
(the two structures agree only propositionally; the root facts go through `Rat.subsingleton_ringHom`).

**And the Leech lattice on the ladder (Tom: "then 2 please"),** `GrassmannCluster/Leech.lean`: the Weyl vector of `E₈³` lifted to
`E₈³ ⊕ U` is isotropic (`ρ² = 2h(h + 1)`, `h = 30`), and its complement is the tree's Leech lattice
`RH.InversionPath.gluedG` (three `E₈` glued by the fivefold turn): `E₈³ ⊕ U ≅ Λ ⊕ U` (`e8cube_leech`), so the χ = 3 rung
`Gr(3, 20)` is `Λ ⊕ U⁴` (`rung_chi3_leech`). The ladder's third rung carries the Leech lattice the tower builds.

**And X₁₁₅₂ (Tom: "Yes, do X₁₁₅₂"),** `GrassmannCluster/X1152.lean`: the Mordell–Weil lattice of the rank-17 fibration of
`X₁₁₅₂` (job A of the rank-33 search, det 1152) embeds primitively in the `Gr(3,14)` rung, glued to the rank-3 lattice
`T' = [[2,1,1],[1,−2,0],[1,0,−230]]` along `ℤ/1152` (`x1152_embedding`, `x1152_in_rung`): the record family's lattice sits in
the χ = 2 frame the Grassmannian builds. Not joined: the sections themselves (Sage, job A), only their Gram matrix.

**And what `T'` is (Tom: "find out what T′ is", "Prove it in Lean"),** `GrassmannCluster/FibonacciOrder.lean`: the complement `T'` is the ternary norm form `576 · nrd` on the trace-zero dual of the Fibonacci order `ℤ[F] + 24·M₂(ℤ)`, `F` the Fibonacci matrix of `Vendor/Whole/Oct30/Lucas.lean` (`golden_char`): the dual is `dualVec α γ n` (`mem_dual_iff`), the form is minus the golden norm `det(α − γF)` plus `−24nγ` (`det_dualVec`), and it is `T'` by an explicit unimodular change of basis (`fib_iso`), so the Fibonacci order's lattice is the X₁₁₅₂ lattice's complement in the rung (`fib_complement`). `ℤ[F]` mod 24 is the non-split Cartan ring at 8 and 3 (`golden_no_root_two`, `golden_no_root_three`), and its determinant-one units act on `T'` by isometries (`fibUnit_acts`). Since `T'(−1)` is the transcendental lattice of X₁₁₅₂, the golden ratio mod 24 is what the record surface's 2-form sees. Not joined: the K3 family's period group (a finite-index subgroup of `SO(T')`), the even Clifford algebra as Mathlib's `CliffordAlgebra.even`.

**And the period group (Tom: "compute the K3 family's period group", "Prove it in Lean"),** `GrassmannCluster/PeriodGroup.lean`: `Λ*/Λ = ℤ/1152` (`star_cyclic`, `w_order`) with four form automorphisms `1, 127, 1025, −1` (`disc_aut`); the Fibonacci order acts on it by the determinant (`cartan_disc`), the golden flip `σ` by `−1` (`sigma_disc`), the flip at 2 alone by 127 and at 3 alone by 1025 (`sigmaTwo_disc`, `sigmaThree_disc`). So the X₁₁₅₂ family's period group is the level-24 non-split Cartan group with the flip at 2 and 3 together: the lattice's glue `ℤ/1152` forbids flipping the golden ratio at one prime only. Its curve (Sage): index 96, genus 3; without the marking, genus 1. Not joined: the completeness `SO(T') = Aut O` (cited), the curves' equations.

**And X₁₁₅₂'s point (Tom: "Find the curves", "Pin the point", "Prove it in Lean"),** `GrassmannCluster/X1152Point.lean`: the period curve is LMFDB's `X_ns⁺(24)`; on its canonical quartic the pair `(−7:1:4)`, `(4:1:4)`, swapped by the deck involution (`quartic_swap`), has `j = (697317169440/23⁸)³` (`jMap_X1152`), the only non-CM pair among twelve small points (`jMap_CM`); that `j` is Mathlib's `j` of `E : y² + y = x³ + 468240736152891010x − 148374586624464876247316957` (`E_j`) and of `(46, −312)` on `y² = x³ + 8` (`jS_E`); and X₁₁₅₂'s Frobenius traces on its transcendental lattice are `(−19·43·39451/p)(a_p(E)² − p)` (`trace_197`, `trace_223` in the kernel; 78 primes in Sage). So the 17 Mordell–Weil points of the record surface sit beside one elliptic curve whose mod-24 image is golden, and the surface is that curve's point on the non-split Cartan curve of level 24. Not joined: LMFDB's model and `j`-map are data, not derived; the motive `T(X₁₁₅₂) = χ ⊗ Sym² E` is checked at primes, not proved.

## 37. Primes in progressions with square-root error, from the tree's GRH, 2026-12-26

Tom: "do primes in progressions from the tree's GRH". Searched first: the record's `RH.ExplicitPull.psi_grh_bound`
(`intake/raw/plans_2026-11-22/hecke_touch`) pulls `explicit_formula_closed` from `.lake/alpo`, no longer on disk; GRH in the strip
for every Dirichlet `L` is `RH.AlpogePortTargets.dirichletCriticalLine` (the GRH root `RH.generalized_riemann_hypothesis` is
only the half-plane right of `½`); `‖L(s, χ)‖ ≤ ‖s‖Q/Re s` on `Re s > 0` for `χ ≠ 1` is
`RH.GravityLaw.SymSqEntireProof.Shimura.norm_LFunction_le` (`SymSqEntire/Shimura/EisArithLBound.lean`); grh-compact's
`New/Endgame/PrimeError.lean` writes a weighted prime sum in a class as a finite identity, for its one-sided criterion, not an
error bound; Mathlib has `residueClass_apply` (orthogonality), `LSeries_twist_vonMangoldt_eq`, `LSeries.mul_mu_eq_one`.

- *The zeros of `L(s, χ)`* (`PrimesInAP/DirichletZeros.lean`): Jensen's disc at `3/2 + it` with `R = 31/20`, so that its growth
  disc stays in `Re s ≥ 0.012` where partial summation bounds `L` (at `2 + it`, as for `ζ_K`, it would cross `Re s = 0`);
  `zero_density_L`, `logDeriv_left_line_L` (`|L′/L(¼ + it)| ≤ C log(|t| + 2)`), `good_height_L` (the far point scaled by `4` so
  `T ∈ [Y, Y + ¼]` stays within the smaller disc).
- *The Riesz explicit formula of `χ`* (`DirichletRiesz.lean`): `riesz_error_chi`, `|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C (h √y log² y +
  √h y^{3/4} + 1)`, with no pole at `1`; the edges bounded once for any kernel `Φ κ D` (`fKernel`).
- *The progression* (`PrimesInAP.lean`): the trivial character is `RH.NFExplicit.riesz_error` at `K = ℚ` minus the prime powers
  dividing a power of `Q` (at most `2 log(Q + 1) log y` of them by weight, `sumW_bad_le`); `rieszW_residueClass` assembles the
  characters; `bound_of_riesz`, the squeeze for any nonnegative weights, gives **`psiAP_bound`**: `|ψ(x; Q, a) − x/φ(Q)| ≤
  C √x log² x`. Test: `psiAP_four_three`.
- `NFExplicitDefs`: the zero counting takes any entire `g` with `g(1) ≠ 0` (`EntireOne`, `zerosBox_finite_of`,
  `recip_bound_of_density_of`); the `IsContinuation` forms are wrappers.

**One constant for every modulus** (same day; Tom: "take what we need and just fill here", "be smart and surgical"). The
record's uniform route was Alpöge's `explicit_formula_closed` (ASTERISM indexes it; its import closure is 314 modules of his
framework); instead every constant of the chain above was made explicit in our files. **`psiAP_bound_uniform`**: one `C` for
every `Q ≥ 1`, unit `a` and `x ≥ 16`, `|ψ(x; Q, a) − x/φ(Q)| ≤ C (1 + log(Q + 1))² √x log² x`; `psiAP_bound` is its corollary.
- `L_lower`: `|L(3/2 + it, χ)| ≥ m` with one `m` for every character of every modulus (`|μχ(n)| ≤ 1`, so
  `|1/L| ≤ Σ n^{-3/2}`).
- `disc_data_L`, `zero_density_L`, `logDeriv_left_line_L`: the constants hold for all `Q` and `χ ≠ 1` at once, with
  `log((Q + 1)(|t| + 2))` in place of `log(|t| + 2)`; `Q` comes in only through `‖L(s, χ)‖ ≤ ‖s‖Q/Re s` (`log_B_le`).
- `recip_bound_explicit` (`NFExplicitDefs`): `Σ_{|γ| ≤ T} 1/|ρ| ≤ (Σ_{|γ| ≤ 1} 1/|ρ|/log² 2 + 6C′(1/log 2 + 1)) log² T`, the
  constant written from the density constant `C′`; the low zeros are counted by the same density.
- `riesz_error_chi`, `riesz_error_one`, `riesz_error_AP`: the Riesz differences carry `C (1 + log(Q + 1))²`. The bad prime
  powers weigh at most `2 log(Q + 1) log y`, since `2^{ω(Q)} ≤ Q` (`sumW_bad_le`); there are at most `φ(Q)` nontrivial
  characters (`card_erase_one_le`), and they cancel the `1/φ(Q)` of orthogonality (`ap_combine`).

**The least prime in a progression** (same day; Tom: "yes derive the least prime in a progression"; `LeastPrime.lean`).
Searched first: no least-prime bound in the tree; grh-compact's `exists_prime_modEq_one_log_mem` is the unconditional window
lemma (a prime `≡ 1 mod M^k` with `log p` in a window of width `W`); Mathlib has `Chebyshev.psi_sub_theta_le`
(`ψ − θ ≤ 2 √x log x`) and `psi_sub_theta_eq_sum_not_prime`. **`least_prime_AP`**: one `K` such that every progression
`a mod Q`, `a` a unit, holds a prime `p ≤ K Q² (1 + log(Q + 1))⁸`.
- `sumW_not_prime_le`, `psiAP_le_of_no_prime`: with no prime `p ≤ x` in the class, `ψ(x; Q, a)` is the class's prime squares,
  cubes, …, at most `2 √x log x`.
- `exists_prime_AP_of_sqrt`: against `psiAP_bound_uniform` that is impossible once
  `√x > (C (1 + log(Q + 1))² + 2) φ(Q) log² x` (`threshold_contra`).
- At `x = (e^u Q (1 + log(Q + 1))⁴)²`: `log x ≤ (2u + 10)(1 + log(Q + 1))` (`log_Y_le`), and `e^u ≥ u³/6` beats
  `(C + 2)(2u + 10)²` for `u = 54(C + 2) + 20` (`exp_beats`, `final_ineq`); `K = e^{2u}`.

**At the classical size** (same day; Tom: "sharpen it to the classical (φ(Q) log Q)² bound"; `LeastPrimeSharp.lean`).
**`least_prime_AP_sharp`**: one `K` such that every progression `a mod Q`, `a` a unit, holds a prime
`p ≤ K (φ(Q)(1 + log(Q + 1)))²`. The six logarithms of `least_prime_AP` came from the squeeze: it differences the Riesz
mean, so each zero is weighted by `1/|ρ|` and the zeros sum to `log² T`. Undifferenced, the weight is `1/(ρ(ρ + 1))`.
- `fiber_bound_sq_of`, `recip_sq_bound`: the same fibres `⌊|γ|⌋ = n` as `recip_bound_explicit`, weighted `1/n²`, give
  `Σ_{|γ| ≤ T} 1/|ρ|² ≤ Σ_{|γ| ≤ 1} 1/|ρ|² + 2C′ Σ_n log(n + 5/2)/n²` for every `T`; the series converges
  (`log(n + 5/2)/n² ≤ 4/n^{3/2}`, Mathlib's `summable_one_div_nat_rpow`), and its value is never needed.
- `riesz_mean_chi`: `chi_rect` and `DirichletRiesz`'s edges at base point `1`, where `ψ₁(1, χ) = 0`:
  `|ψ₁(y, χ)| ≤ C ((1 + log(Q + 1)) y^{3/2} + (1 + log(Q + 1))²)`.
- `rieszW_vonMangoldt_ge`: `RH.NFExplicit.riesz_error` at ℚ from `y/2` to `y`, with `ψ₁(y/2) ≥ 0`:
  `ψ₁(y) ≥ (3/8) y² − C₀ y^{3/2} log² y`.
- `trivial_le_AP`: `ψ₁(y, 1) ≤ φ(Q) ψ₁(y; Q, a) + φ(Q) max_{χ ≠ 1} |ψ₁(y, χ)|`; `rieszW_residueClass_le_of_no_prime`: with no
  prime `p ≤ y` in the class, `ψ₁(y; Q, a) ≤ 2 y^{3/2} log y`.
- `sharp_contra`: at `y = (k φ(Q)(1 + log(Q + 1)))²`, `k = (1024 C₀)² + 129² + 16 C + 64`, each of the five terms is below
  `y²/16` against `(3/8) y²`.

What it teaches: the error of the trivial character is not multiplied by `φ(Q)`, so its `log² y` costs nothing; only the
nontrivial characters must be sharp, and for them the undifferenced Riesz mean is exactly sharp enough. The squeeze, which
the first route needed to reach `ψ` itself, was what spent the logarithms: the least prime needs only the smoothed count.

What it teaches: the monotone squeeze needs a nonnegative sum, and a single `ψ(x, χ)` is not one. The progression is the
smallest nonnegative combination of the characters, so the squeeze goes through only after orthogonality. Dedekind zeta
functions could not reach this: they detect a prime's Frobenius only up to `a ↦ a^k`, so `a mod Q` is isolated only when
`a² ≡ 1`. The Galois-free von Koch of §36 and this are one argument, run on two families of `L`-functions. With the constant
uniform the modulus is a variable, not a parameter: the `log Q` is the conductor's share in Jensen's disc. For `ζ_K` the
same place would carry `log |d_K|`, which §36 leaves inside its constant. The least prime is the first use of the modulus
as a variable: with a constant that depended on `Q`, the threshold `√x ≈ C φ(Q) log² x` would say nothing about how the
first prime moves as `Q` grows.

## 38. `a ↔ 1/a` is a half-turn of Penrose's sky, 2026-12-26

Tom: "what happens when we use the phi <>1/phi the involution on a mandlebrought set its like the penrose sky inversion",
"and penrose a 1/a its everwhere can you chase", "the jitterbug involuion something is here its the frobiuse frike involution
something is here". Lean: `Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean` (`RH.HalfTurns`, 27 theorems, standard axioms, built
under memguard). Joined, each by name: `RH.PenroseSky` (`sky`, `move`, `boost_event`, `boost_sky`), `RH.AeonCurve`
(`epochPoint_crossover`, `epochPoint_sheet`, `mk_add_mk`), `RH.PhaseIndependence.touch_prime`, `RH.DoorDeBruijn.Li`
(`wOf`, `normSq_wOf`), `RH.riemann_hypothesis`, `RH.GluedGenus.golden_swap`, `RH.Jitterbug` (`P`, `mem_P`, `seed_factor`,
`isDesign_five_iff`).

- *Three swaps, three axes.* The crossover `a ↦ −1/a`, the sheet swap `a ↦ −a` and the duality `a ↦ 1/a` are the sky maps of
  `S = (0 −1; 1 0)`, `diag(i, −i)` and `(0 i; i 0)`. On events they keep the time and turn space by `π` about `y`, `z` and `x`
  (`move_crossM`, `move_sheetM`, `move_dualM`), and they are the quaternion units (`quaternion_relations`). The sheet swap is
  `boost (iπ)`, the sky of a spinning hole after half of its complex period (`sheet_is_half_period`).
- *The universe's curve.* `bang + scri` is the third point of order two `(−(2 + K), 0)`, and the duality
  `(a, a') ↦ (1/a, −a'/a²)` is the translation by it (`epochPoint_dual`). The four swaps are the 2-torsion of the curve, and on
  the scale factor they are the three half-turns (`aeon_swaps_are_half_turns`).
- *Fricke and Frobenius.* Fricke at `N` is the crossover seen from the frame boosted by `½ log N` (`fricke_is_boosted_crossover`;
  at a prime, the touch, `fricke_prime_touch`); its matrix squares to `−N` (`frickeM_sq`), as `π · π = p · u` in
  `RH.OggShtuka.classSetShift_classSetShift`, where the FLT tree's uniformiser is the Atkin–Lehner shift that Čerednik–Drinfeld
  carries to Frobenius on the supersingular places. Frobenius at `q` is the duality boosted by `½ log q`
  (`frob_is_boosted_dual`), and complex conjugation exactly on `|λ| = 1` (`dual_eq_conj_iff`).
- *The functional equation.* In the Li variable `λ = 1 − 1/s`, `s ↦ 1 − s` is the duality (`wOf_one_sub`). `λ` is the
  multiplier of the fixed point `λ/2` of `z ↦ z² + c`, `c = (1 − s⁻²)/4` (`mandel_fixed`, `mandel_wOf`); `Re s = ½` is the edge of
  the Mandelbrot set's main cardioid, and every nontrivial zero of `ζ` sits on it (`zeros_on_cardioid_edge`, by
  `RH.riemann_hypothesis`).
- *The golden numbers and the jitterbug.* The crossover is the Galois swap `φ ↦ ψ = −1/φ` (`crossover_golden`), the only one of
  the three keeping `t² − t − 1`; the orbit of `φ` under the four is the four roots of the jitterbug seed `t⁴ − 3t² + 1`
  (`golden_orbit`). `t · P(1/t)` is `P(t)` turned by `π` about `(0, 1, −1)` (`jitterbug_half_turn`): the mirror that swaps the
  two golden icosahedra, both 5-designs, is a rotation (`golden_icosahedra_half_turn`).

What it teaches: the reciprocals in the tree are not one involution but three, the half-turns of the sky about three
perpendicular axes, and they compose as the points of order two of the universe's curve. Which one a reciprocal is shows in its
fixed points: the duality fixes `±1` (the cold hole `a²/R = R`, the self-dual size of an aeon, `s = ½`), the crossover fixes `±i`
and so moves every real point (Penrose's crossover has no fixed epoch), the sheet swap fixes only `0` and `∞` (`fixed_points`).
A reciprocal with a level, Fricke at `N` or Frobenius at `q`, is one of the three seen from the frame boosted by the touch
`½ log N`, the same number as the vacuum's rapidity `RH.BoostRotation.rapidity N = ½ log N` (with which `vacuum_sky` writes
`N + 1`) and the Fricke point `i/√N`.


**The map from the FLT tree's uniformiser to `frickeM`** (Tom: "Write the map", "Join the FLT tree's uniformiser π to frickeM
in Lean"). Lean: `Vendor/Whole/Dec26/HalfTurns/Uniformiser.lean` (13 theorems with `#print axioms`, standard, built under
memguard). Joined by name: `RH.CdBalance.cd_shift_jB`, `cd_shift_jA` (the global `j` stands in for the FLT tree's adelic `π`:
its diagonal lies in the prime Hecke set `πU`, and the class-set shift by `π` is the shift by `j`), the FLT tree's
`exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt` behind them, `RH.CdData.isDefiniteRamifiedExactlyAt_three`,
`_five`, `_seven`, `_167`, and `frickeM`, `frickeM_sq`, `sheetM`, `dualM`, `crossM`, `boost` from §38 above.

- *The map.* For `α² = a` and `β β' = b`, `qMat α β β'` sends `x₀ + x₁ i + x₂ j + x₃ k` to
  `(x₀ + α x₁, β x₂ + α β x₃; β' x₂ − α β' x₃, x₀ − α x₁)`: a ring map of `ℍ[ℚ, a, b]` into `M₂(ℂ)` (`qRep`, `qMat_mul`),
  injective when `α, β, β' ≠ 0` (`qMat_injective`), with determinant the reduced norm (`qMat_det`).
- *Two frames.* With `α = is`, `β = β' = it`, `i, j, k` go to `s · sheetM`, `t · dualM`, `st · crossM`
  (`units_are_half_turns`): the definite algebra's units are the three half-turns. With `β = −1`, `β' = p`, `j` goes to
  `frickeM p` (`qMat_j_fricke`). The frames differ by `D = diag(i, √p)` (`split_conj`), which acts on the sky as the boost by
  `−½ log p` turned by a quarter (`sky_splitD`).
- *The join.* `uniformiser_is_fricke_jB` (`(−1, −p)`, `p = 4m + 3`) and `uniformiser_is_fricke_jA` (`(−3, −p)`, `p = 3m + 2` odd):
  with the algebra definite and ramified exactly at `p`, the global `γ = j` lies in the FLT tree's `πU`, the shift by `π` is
  the shift by `γ`, and an injective ring map into `M₂(ℂ)` sends `γ` to `frickeM p` and `i` to the sheet swap (times `√3`);
  the image of `γ` squares to `−p`, as `π · π = p · u`. Unconditional at `3`, `5`, `7` and `167`
  (`uniformiser_is_fricke_three`, `_five`, `_seven`, `_167`).

What it teaches: the Hecke operator at the ramified prime, which Čerednik–Drinfeld makes Frobenius on the supersingular
places, is the shift by an element that the algebra's own matrices write as Fricke's involution. In the frame where the
definite algebra acts by rotations that element is `√p` times a half-turn of the sky; the frame that makes it Fricke's
matrix is reached by the boost of the touch `½ log p`. So "the Frobenius–Fricke involution" is one element read in two frames.
Not here: primes outside the two families (`2`, `13`, `p ≡ 1 mod 12`), where the tree has no global stand-in for `π`; the
matrices live at `∞` and the adelic `π` at the finite places, so the map is on the global `j`, not on `π` itself.

## 39. The Ramanujan band is the bounded set of the Mandelbrot map at its tip, 2026-12-26

Tom: "what math ismost closely resemebeled to mandlebroguth sets", then "go". Lean: `Vendor/Whole/Dec26/DoublingJulia/
DoublingJulia.lean` (`RH.DoublingJulia`, 11 theorems, standard axioms, built under memguard). Joined by name:
`RH.WaveDoors.Band`, `RH.WaveDoors.rp_iff_band`, `RH.GravityLaw.RootIILimit.Heat.boost`, `band_iff_boost`, `boost_cosh`,
`Thermo47.cheb`, `Thermo47.cheb3_eq_lucas`, `cheb3_values`, `cheb_gt_two`.

- *The bounded set.* `dbl z = z² − 2` is the Mandelbrot map at `c = −2`. `boundedOrbit_iff`: the orbit of `z ∈ ℂ` stays
  bounded exactly when `z` is real and `|z| ≤ 2`. Every `z` is `w + 1/w` with `|w| ≥ 1` (`exists_add_inv`), the map squares
  `w` (`dbl_iterate_add_inv`), the orbit escapes for `|w| > 1` (`not_boundedOrbit_of_one_lt`), and `|w| = 1` makes
  `z = w + w̄`.
- *The band.* `band_iff_boundedOrbit`: `λ² ≤ 4q` exactly when the orbit of `λ/√q` stays bounded; `rp_iff_boundedOrbit`:
  Ramanujan–Petersson is that the orbit of `Re λ_p/√p` stays bounded for every odd wave and every prime.
- *The boost.* `boost_pos_iff_escapes`: TouchHeat's boost is positive exactly when the orbit escapes. `boost_iterate`:
  outside the band `λ/√q = 2 cosh u`, the `n`-th point is `2 cosh(2ⁿu)` (`dbl_iterate_cosh`), and its boost is `sinh²(2ⁿu)`.
- *The Lucas orbit.* `cheb_eq_iterate`: the tree's Chebyshev orbit is the orbit of the doubling map; `three_escapes`: `3`
  escapes along `L_{2^{k+1}}`, `3, 7, 47, 2207`.

What it teaches: the band, the boost and the orbit `3, 7, 47, 2207` are one map's bounded set, escape and an escaping orbit.
Writing `λ/√q = w + 1/w`, the map is `w ↦ w²`, the bounded set is the circle `|w| = 1` (the Hecke pair
`p^ρ + p^{1−ρ}` with `ρ` on the critical line), and the rapidity `log |w|` doubles at each step, so the boost
`sinh²(log |w|)` is the escape rate's `sinh²`. The jitterbug's golden twist sits on an escaping orbit: `3 = φ² + φ⁻²`,
`w = φ²`, rapidity `2 log φ`. The bounded set of `z² − 2` is classical; what is new is that the tree's band and boost are it.
Not claimed: Ramanujan–Petersson; anything about the Mandelbrot set away from its tip.

## 40. Quantum unique ergodicity: the Hecke recurrence estimate, on the waves, 2026-12-26

Tom: "go after quantum unique ergodicity". `Vendor/Whole/Dec26/QUE/` (`RH.QUE`, 20 theorems, standard axioms). Lindenstrauss's proof needs three
things of a limit of the lifted densities: invariance under the geodesic flow, positive entropy (Bourgain–Lindenstrauss) and Hecke recurrence, then
his classification. The tree had them as Props (`LimitsAreArea/Lindenstrauss.lean`: `MicrolocalLift`, `HeckeRecurrent`, `TubeBound`,
`BourgainLindenstrauss`, `MeasureRigidity`) with no proof and no join to `LimitsAreArea`, and no-escape proved (`noEscape`). Proved now: the estimate
Hecke recurrence rests on. On the `(q + 1)`-regular tree the sums `s_k` of an eigenfunction over the spheres around a vertex conserve
`q s_k² − λ s_k s_{k+1} + s_{k+1}² = q^{k−1}((q + 1)² − λ²) s₀²` (`sphere_energy`), so every pair of consecutive spheres holds a fixed share of
`|φ|²` at the vertex (`pair_spread`, `ball_spread`). On the modular surface the Hecke sphere of radius `k` through `z` is the set of primitive
sublattices of index `pᵏ` (`heckeSet`); the non-primitive ones of index `p^{k+2}` are `p` times those of index `pᵏ` (`cover_split`), so the tree's
`wave_coverSum` (all sublattices give the Lucas number `U_{k+1}(λ_p, p)`) gives the sphere sum `(U_{k+1} − U_{k−1}) ψ(z)` (`wave_sphere`), which runs the
tree's recurrence, and Cauchy–Schwarz on the `(p + 1)p^{k−1}` points (`card_heckeSet`) gives, for every odd Hecke wave, prime and point,
`Σ_{sphere k} |ψ|² + Σ_{sphere k+1} |ψ|² ≥ p/(p+1)·((p+1)² − λ_p²)/(p²(1 + |λ_p|/(2√p)))·|ψ(z)|²` (`wave_pair_spread`) and linear growth on Hecke balls
(`wave_ball_spread`). No Ramanujan bound: the share is positive for every `|λ_p| < p + 1`. Not joined: the passage from this to `HeckeRecurrent` of the
limit measures (a limit over the waves on Hecke balls of fixed radius), the microlocal lift, the entropy bound (Mathlib has no measure-theoretic
entropy, nor Haar measure on `SL₂(ℝ)`), Lindenstrauss's classification, and the join of those Props to `LimitsAreArea`.

## 41. N1 of Eichler's link: `W₂` acts on Eichler's theta series as the uniformiser `1 + i`, 2026-12-26

Tom: "write the N1 join for Eichler's theta series". Lean: `Vendor/Whole/Dec26/EichlerW2/EichlerW2.lean` (`RH.EichlerW2`, standard
axioms, built under memguard). Joined by name: `RH.EichlerTheta.iso_transform_S`, `hurL`, `hurBasis`, `inner_hurGen`, `thetaH`,
`thetaD`, `weightP`, `hasSum_thetaH`, `matrixCoeff_ρ`, `trace_ρ_mem`; Part A's `ρ`, `ρ_mul`, `B`, `heckeTr`, `trace_B`; the Hurwitz
order of `RH.DLadder.Four` (`hq_mul`, `nrm_mul`, `crd`, `mem_S`); Mathlib's `ModularForm.slash_apply`, `ZLattice.covolume_comap`,
`ZLattice.covolume_eq_det`.

- *The uniformiser and the shells.* `piH = 1 + i`. A Hurwitz quaternion of even norm has even last coordinate and even coordinate
  sum (`even_of_even_hnorm`), so it is `(1 + i)x` (`exists_piH_mul`); `S(2m) = (1 + i)S(m)` (`S_two_mul`), and the Hecke sum at
  `2m` is the uniformiser times the sum at `m`: `B n (2m) = ρ_n(1 + i) B n m` (`B_two_mul`).
- *The dual lattice.* The dual of `hurL = √2 ℌ` is `½(1 + i) hurL` (`mem_dual_iff`; one direction is the integral real part
  of `(1 + i)u`, the other solves for the Hurwitz coordinates from the four integral pairings), and `covol hurL = 2`
  (`covolume_hurL`, through coordinate space as `WittSixteen`'s `DualCovolume` does). So `Θ_{L*,P}(2τ) = 2^{−n} Θ_{P∘(1+i)}(τ)`
  (`thetaD_two_mul`).
- *`W₂`.* `Θ_P ∣[n+2] W₂ = −Θ_{P∘(1+i)}` for `n` even (`slash_W₂_thetaH`): `W₂ = S · diag(2, 1)`, one Poisson summation at
  `2τ`, the change of lattice, and the constant `½ · (−1) · 2^{−n} · 2^{n+1} = −1`.
- *Eichler's series.* The trace series `Σ heckeTr n m qᵐ` slashed by `W₂` is `−Σ heckeTr n (2m) qᵐ` (`eichler_trace_W₂`); the
  matrix-coefficient series with left vector `u` goes to minus the series with left vector `ρ_n(1 + i)ᵀ u`
  (`eichler_matrixCoeff_W₂`).

What it teaches: `W₂` on the theta series of the definite algebra is the uniformiser acting on the weight, and the Hecke
operator at `2` on the same series is the uniformiser acting on the shells (`B_two_mul`). The classical relation
`a_p = −w_p p^{k/2−1}` is the statement that these are one element: in the normalisation `det^{k/2}`, `Θ ‖ W₂ = −2^{−n/2} U₂ Θ`.
With `RH.HalfTurns.uniformiser_is_fricke_jB` it is the same reading as at the odd ramified primes: the Fricke involution is the
uniformiser. Not here: the statement for each eigenform `g_i` of the link separately, which needs Part C's construction (done in §43).

## 42. The missing link at the ramified prime: Fricke's matrix is the long-wave step over one touch, then the crossover, 2026-12-26

Tom: "an then the missing link". Lean: `Vendor/Whole/Dec26/LongWaveFricke/LongWaveFricke.lean` (`RH.LongWaveFricke`, standard
axioms, built under memguard). Joined by name: `RH.GravityLaw.RootIILimit.Heat.modeBench`, `Free.Mode`, `freq`, `mode_velocity`;
`RH.GravityLaw.HoleLattice.touch_time`; `RH.HalfTurns.crossM`, `frickeM`, `exp_half_log`, `uniformiser_is_fricke_jB`;
`RH.CdData.isDefiniteRamifiedExactlyAt_167`.

- *The long-wave step.* `bench_close`: for `0 < ω ≤ 1` and `t ≥ 0` every entry of the bench of a mode is within
  `ω · 2(1 + t)² e^{t/2}` of `diag(e^{−t/2}, e^{t/2})`, from three mean-value estimates on the mode equation (the velocities are at
  most `√ω`, the slopes at most `ω²` times the positions). `bench_tendsto`: as `ω → 0` the bench tends to that matrix, uniformly in
  the mode. Over one touch it is `diag(1/√p, √p)` (`longBench_touch`), the vacuum's boost.
- *Fricke.* `diag(1/√p, √p) · S = (1/√p)(0 −1; p 0)` with `S` Penrose's crossover (`longBench_mul_cross`, over `ℂ`
  `longBench_mul_crossM`); `fricke_limit`: `√p` times the long-wave bench over one touch, then `S`, tends to Fricke's matrix.
- *The uniformiser.* In `(−1, −p)`, `p = 4m + 3`, definite and ramified exactly at `p`, the FLT tree's uniformiser goes to
  `√p · longBench (2 touch (p + 1)) · S` (`uniformiser_is_longwave_cross`); unconditional at `167`.

What it teaches: TouchHeat's open link asks for the generation step to act on a wave by the Hecke operator at `p`. At the
ramified prime that operator is one element, the uniformiser, and its matrix factors as the lattice's own long-wave evolution
over one touch followed by Penrose's crossover: the top of the bench chain (the vacuum's boost) times the centre of the band
(trace `0`, Lehmer's place). So the first case of the link is a matrix identity between a limit of the linear lattice and the
FLT tree's arithmetic. Not claimed: that the interacting lattice has a Hecke operator, or that the generation step is this
product; the unramified primes, where the operator is a sum over `p + 1` covers.

**And the pretrace formula twisted by Hecke operators (Tom: "Build it", "Twist pretrace_point by Hecke operators, aim at the ball bound; lift and
classification left out"),** `QUE/TwistedPretrace.lean`, 18 theorems, standard axioms. The tree's `exists_vec` makes the folded point-pair kernel at any
point `a` of `ℍ` a vector `v_a` of `L²(tile)` with coefficient `conj(h(s_j) ψ_j(a))` on each wave. Parseval gives the pretrace formula off the diagonal
with weight `|h|²` (`hasSum_kvec`), with no pointwise convergence to check; summing `a` over the sublattices of index `pᵐ` of `z` and using the tree's
`wave_coverSum` gives the pretrace formula twisted by `T_{pᵐ}` (`twisted_pretrace`), and for any finite amplifier `A = Σ x_{(p,m)} T_{pᵐ} v_z` the
Iwaniec–Sarnak inequality `|h(s_j)|² |α_j|² |ψ_j(z)|² ≤ ‖A‖²` (`amplified`). `‖A‖²` is a double sum over pairs of Hecke points of `z`, and a pair
contributes only if the reflection group brings one within `2 rad R` of the other (`inner_kvec_eq_zero`, `amplified_returns`). With the amplifier of
Bourgain and Lindenstrauss, `T_p` where `λ_p` is large and `T_{p²}` otherwise (`lucas_dichotomy`, the content of `hecke_dichotomy`), `|α_j| ≥ Σ_{p∈P} p/4`
(`blAmp_lower`), so `|h(s_j)|² (Σ_{p∈P} p/4)² |ψ_j(z)|² ≤ ‖A‖²` (`amplified_BL`). Not joined: a profile `k_T` spectrally localised at `Im s_j ≈ T` with the
local Weyl size of `‖v_a‖`, and the count of Hecke returns near a point (integer matrices of determinant `p^a q^b` near its stabiliser), which together
give the ball bound; the lift, the entropy and the classification.

**And the kernel tuned to a wave (Tom: "Localised kernel", "Build a kernel tuned to the wave's spectral parameter, with its local Weyl size; skip
counting"),** `QUE/LocalKernel.lean`, 20 theorems, standard axioms. Joined by name: the tree's `GT`, `kinv`, `GT.kinv_zero`, `GT.kinv_prf`,
`GT.hsel_kinv`, `hh`, `inversion`, `inversion_deriv`, `parseval_sin`, `KA`, `GT.decay`, `GT.hh_integrable`, `pretrace_point`, `eq_one_of_mem_tile`,
`sq_dist_le_uu`, and the paragraph above's `kvec`, `hasSum_kvec`, `amplified_BL`. The tree's `kinv_zero` writes the kernel at the origin as an integral
over lengths; `parseval_sin` against `1/sinh(t/2)` with `KA` turns it into `(1/4π) ∫ hh g r · r tanh(πr) dr` (`kinv_zero_spec`), the Plancherel
density `r tanh(πr)` of the hyperbolic plane read off the trace formula's area term. The convolution square `g ∗ g` is again a test function
(`gt_csq`, Mathlib's `contDiff_convolution_right`) with transform `(hh g)²` (`hh_csq`, Fubini), so at a point `a` whose `ε`-ball lies in the table,
where only the identity of the reflection group meets the support, `pretrace_point` for `g ∗ g` gives `‖v_a‖² = k₂(0)` (`norm_kvec_sq`). With
`g_T = cos(T·) φ`, `φ ≥ 0` a bump of radius `δ ≤ 1`, the transform is `φ̂` moved to `±T` (`hh_tuned`), at least `(∫ φ)/8` on `|r − T| ≤ 1` past a
`T₀` fixed by `φ` (`tuned_lower`), and `k₂(0) ≤ A + B|T|` (`weyl_size`). So `|ψ_j(a)|² ≤ C |Im s_j|` for every wave above `T₀` and every point at
distance `ε` from the walls (`local_weyl_table`, with the explicit bump `exists_profile`): the local Weyl bound, `‖ψ_j‖_∞ ≪ λ_j^{1/4}` there. With the
amplifier, `((∫ φ)/8)² (Σ_{p∈P} p/4)² |ψ_j(z)|² ≤ ‖A‖²` on the band (`amplified_tuned`). Not joined (Tom: "skip counting"): the count of Hecke
returns near a point, which with these gives the ball bound.

## 43. Where the uniformiser goes: the functional equation of each eigenform of Eichler's link, with its sign, 2026-12-26

Tom: "yeah chase it to where it goes but I think you're lost". Lean: `Vendor/Whole/Dec26/EichlerW2/RootNumber.lean`
(`RH.EichlerW2`, 16 theorems, standard axioms, built under memguard). Joined by name: §41's `B_two_mul`, `slash_W₂_apply`,
`eichler_matrixCoeff_W₂`; Part C's `eigenval`, `fvec`, `B_mulVec_fvec`, `fvec_ne_zero`; `RH.EichlerNew.eichler_link_idx`,
`eq_sign_of_sq`, `even_of_inv`, `eigenval_two_sq_of_inv`; `RH.EichlerLink.heckeTr_eq_box`; `RH.EichlerHurwitz.invDim_checks`;
Mathlib's `ModularForm.weakFEPair`, `ModularForm.Λ`, `ModularForm.L`, `CuspForm.isStrongFEPair` (Loeffler),
`WeakFEPair.functional_equation`, `mellin_comp_mul_left`.

- *The uniformiser is the Atkin–Lehner operator of the Brandt module.* `ρ_piH_fvec`: `ρ_n(1 + i) v_a = λ_a(2) v_a` on every
  unit-invariant joint eigenvector, from `B n 2 = ρ_n(1 + i) B n 1`; so `λ_a(2m) = λ_a(2) λ_a(m)` (`eigenval_two_mul`).
- *N1 for each eigenform.* `slash_W₂_eigenform`: `g_a ∣ W₂ = −λ_a(2) g_a`. With `a(2) = −w 2^{n/2}`:
  `g_i ∣ W₂ = w_i 2^{n/2} g_i` (`eichler_link_fricke`). `eichler_link_atkinLehner` had proved `w² = 1` and named the slash
  relation as not proved; it is proved here, and `w_i` is the eigenvalue of `π` on `v_i` divided by `−2^{n/2}`.
- *The functional equation.* Mathlib pairs a modular form with its `S`-transform. `W₂ = S · diag(2, 1)` gives
  `(g ∣ S)(2τ) = 2^{1−k}(g ∣ W₂)(τ)` (`slash_S_two_mul`), so the dual `Λ` is `−λ(2) 2^{1−k} 2^s Λ(g, s)` (`symm_Λ_eigenform`),
  and `Λ₂(s) = 2^{s/2} Λ(g, s)` satisfies `Λ₂(k − s) = i^k w Λ₂(s)` (`functional_equation_sign`): root number `ε = i^k w`.
  When `ε = −1`, `L(g, k/2) = 0` (`central_zero`). For the whole link at once: `eichler_link_root_number`.
- *The case occurs.* At `n = 12` (`k = 14`) the link has two forms and `heckeTr 12 2 = 0` by the kernel, so their `a(2)` are
  `−64` and `+64`; the one with `w = +1` has `ε = −1` and `L(g, 7) = 0` (`weight_fourteen_central_zero`; LMFDB `2.14.a.a`,
  analytic rank 1). Against LMFDB, for the 27 newform orbits of level 2 and weight `≤ 40`, `i^k w = −1` exactly where the
  analytic rank is odd.

What it teaches: the chain that started at Penrose's `a ↦ 1/a` lands on the functional equation. The uniformiser `π` of the
quaternions is `W₂` on the theta series (§41) and the long-wave step over one touch followed by the crossover on the lattice
(§42); on each eigenform it is the reflection `s ↦ k − s` of its `L`-function, with the sign read off `π`'s eigenvalue. The
touch `½ log 2` of the boost is the factor `2^{s/2}` that makes `Λ₂` symmetric. In the analytic normalisation
`s = (k − 1)/2 + s'` the reflection is `s' ↦ 1 − s'`, which Li's variable turns into `w ↦ 1/w` (`RH.HalfTurns.wOf_one_sub`),
the duality half-turn. Its fixed line, with complex conjugation, is `Re s = k/2`, the critical line; the sign decides whether a
zero sits at its centre (proved: `ε = −1` forces one), and in general fixes the parity of the order there, which Bloch–Kato
read as the parity of a Selmer rank (not in Lean). Not here: zeros of `Λ₂` on `Re s = k/2` (RH for `L(g_i, s)`, not in the
tree); primes other than the ramified one (the unramified `T_p` are sums over `p + 1` covers, not involutions); levels other
than 2 (2 is the one finite ramified prime of the Hurwitz order).

## 44. OpenAI's synthetic arithmetic cohomology on the tree's surface: the Weil form is the length of its `H¹`, 2026-12-27

Tom: the link to OpenAI's *Synthetic arithmetic cohomology I. Construction and Riemann–Roch* (openai/math @0364b3e0, family
387), then "did you check what we had didn't we do F fucntin and L and sort of suppro this", "I definetly did the surface with
glusing", "everyting vendor is mine". Lean: `Vendor/Whole/Dec27/SyntheticRR/WeilLength.lean` (`RH.SyntheticRR`, 12 theorems,
standard axioms, `Axioms/WeilLength.lean`, built under memguard). OpenAI's five statement files, unchanged, in
`Ports/OpenaiErh/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/` (`SAC.Poles`, `SAC.StatementsSACSections`,
`SAC.StatementsSACRiemannRoch`, `SAC.Spectral.Spectral`, `Artin.Artin`; only Mathlib imports, built on our pin with no repair).

**The paper's statements against the tree**, found through this record and STATE, every named file opened:

| the paper | the tree | |
|---|---|---|
| the surface over `ℤ`, two graphs meeting where their evaluations agree mod `p` ([R] pp. 3–5) | `Dec20/BsdRank`: `C × C` over `𝔽_p` with the Frobenius graphs `Γⱼ` and their numbers `T_j` (`graphNum_frobenius`, `graphNum_two_cos`); the intersection over `ℤ` as the common quotient mod `pᵏ`, index `pᵏ`, degree `−k log p` (`commonQuotient`, `index_commonQuotient`, `commonQuotientMod_degChange`); every prime glued into one modification with `∞` as a leg (`quotMod`, `quotInf_balancedInf_iff`, `quotShtuka`, `FrobeniusModuli.frobShtuka`) | Tom's, the same object |
| the toy model on `C × C` and its positivity | `Nov02/CastelnuovoSeveri` (Weil's proof from the Hodge index, `Δ² = 2 − 2g`, `Γ·Δ = N`); `BsdRank.graphPositive_iff` (the span of the graphs is positive exactly when `t² ≤ 4`) | Tom's |
| `χ = h⁰ − h¹ + h²` on two axes, `h¹` the sum over zeros | `Nov01/RiemannRoch`: `chiW_eq`, `serre_duality_window`, `chiW_smul`, `h1_nonneg_iff_rh`, `weilRRQ_of_h1_nonneg` | Tom's, as identities of numbers; OpenAI adds the complexes |
| an honest `H¹` | `Nov01/SpecZCohomology` (the specification: an inner-product space with `W_x = ‖U g‖²`, `rh_of_specZCohomology`) | Tom's specification; OpenAI's `H¹` has a length, not a norm, so it is not an instance |
| `H⁰` of length `w₁w₂ − energy` | the rank proof, `Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/C09/Energy/Statement.lean` `PacketBound` (a zero of order `a` costs `a‖q‖²`) | OpenAI's 19 December proof, ported and compiled here on 12-25 |
| the sum over zeros is Weil's form | `ConnesRZ.explicit_formula` (Prove2me), `Nov03/FillM3M7.weilDistribution_conv_window`, `mellinHat_conv` | the tree's |
| the zeros on the line, the input | `RH.AlpogePortTargets.artinERH`, `artinGRH`; `RH.riemann_hypothesis` | the tree's (Alpöge) |
| a category with a real length, cuts and rank; charts glued | RADCOM's `Sheet` (`Length`, `Cut`, `rk`), `Cat/UP/Atlas`, `Cat/UP/Glue` | OpenAI's, ported |
| the length of sections on one axis | `Nov14/SCount` (Connes–Consani's generator count, which the paper sets against its own), `arakelov_rr` | Tom's on Connes–Consani's side; the growth-rate length is not in the tree |
| surfaces glued from cells | `Dec22/YangMillsTheta/GenusGlue` (genus `g` from plaquettes, `χ = 2 − 2g`, `surface_glue`) | Tom's, on the gauge side; not joined here |
| zeros read off `H¹` of shifted windows; one zero isolated | no row | joined below |
| the determinant on forests; positive interpolation | no row | not in the tree |

**The joins.**
- *The transform.* For a window `g` put `p(t) = e^{−t/2} g(t)` (`seamOf`). OpenAI's `P(z) = ∫ e^{zt} p` is Connes's
  `ĝ(z) = ∫ g e^{(z−½)t}` (`laplace_seamOf`); `P(0) = P(1) = M₀(g)` (`p0_seamOf`, `p1_seamOf`); on the line
  `|P(½ + iγ)|² = ĝ(γ)²` (`norm_laplace_sq_on_line`), Connes's transform of `g ⋆ g*` there (`mellinHat_convSq_on_line`).
- *The sum over zeros.* OpenAI's zeros and Connes's critical zeros are one index set with the same weight
  `analyticOrderNatAt ζ` (`mem_zeros_iff`, `zerosEquiv`), so **`weilForm_eq_zeroSum`**: `Σ_ρ m_ρ |P(ρ)|² = W_x(g)`.
- *Riemann–Roch on a window.* **`riemannRoch_window`**: given `Spectral.Zeta`, for every window there is a seam with
  `χ_arith(A, B; −p) = (w(A) − M₀)(w(B) − M₀) − W_x(g)/2`, and at `w(A) = M₀` only `H¹`, of length `W_x(g)/2`.
  **`h1W_eq_two_len`**: Tom's `h¹` is `2 ℓ H¹_arith`. **`chiW_eq_two_chi`**: Tom's `χ` is `2 χ_arith` at widths zero. The 2:
  his dictionary counts the poles at `0` and `1` as `h⁰` and `h²` apart (`h0W + h2W = 2M₀²`); OpenAI's `P(0)P(1) = M₀²`.
- *Positivity.* `weilForm_nonneg_of_zeta`: `W_x(g) = 2ℓ H¹ ≥ 0` by `Length.nonneg`, the step his notes found free on `C × C`
  and missing for windows. It is RH again (`Spectral.Zeta` holds the zeros on the line).
- *The shift is a Frobenius graph.* `h1_echo_window`: the window plus its translate by `u`, weighted `e^{−u/2}`, has
  `ℓ H¹ = Σ_ρ m_ρ ĝ(γ_ρ)² (1 + cos uγ_ρ)`. On `Spec ℤ` Frobenius at `q` is the shift by `log q`, so at `u = j log q`
  **`h1_echo_graph`**: `ℓ H¹ = Σ_ρ m_ρ ĝ(γ_ρ)² (1 + T_j(2 cos(γ_ρ log q))/2)` (`echo_weight_graphNum`, from
  `BsdRank.graphNum_two_cos`): each zero of `ζ` enters as a Frobenius root of angle `γ log q` enters `Γ₀ · Γⱼ` on Tom's `C × C`.

What it teaches: the paper is the cohomology of the surface the tree already had. Tom's `C × C` carries the graphs, the
congruence that replaces their intersection over `ℤ`, and the gluing of all the primes; his Riemann–Roch for windows has the
right `χ` with `h¹` the Weil form, as a number. OpenAI's complexes give that number a first cohomology group with a length,
and the join shows the length is exactly half his `h¹`, with the zeros entering through his Frobenius graph numbers. Not a new
proof of RH: the construction takes RH for Artin `L`-functions as input. Not here: OpenAI's proof of `Spectral.Zeta`
(`BSDSpec.SAC.result`) is not compiled in the tree and is the hypothesis of every theorem above; their `Artin.Holomorphy` is
not derived from `artinERH` (their completed `ξ` needs the functional equation on `Re s ≤ 0`).

**Unconditional, the same day.** Tom: "port the SAC proof so Spectral.Zeta is unconditional", "but amke sure you don't just
overport", "look to see how it wries and reduces into my stuff". The import cone of `BSDSpec.SAC.Solution` (3,381 modules of
openai/math @0364b3e0, none in the tree before, walked file by file) compiles on our pin: 3,383 of 3,383 with the two roots,
1,089 files repaired (612 shared shim imports, 405 file-wide transparency options, 264 `gcongr` tags, 98 by hand: renames and
moved arguments, 151 `-- PORT:` marks), no statement changed; `#print axioms BSDSpec.SAC.result` is standard. Record:
`intake/raw/plans_2026-12-27/sac_port/` (`closure.tsv`, `MANIFEST.sha256`, `repairs.diff`, `NOTES.md`, `build.log`). Not
overported: `Spectral.Zeta` alone needs 3,300 of the 3,381, and the other 81 keep the one `R` that satisfies `RiemannRoch` as
well. `Vendor/Whole/Dec27/SyntheticRR/Unconditional.lean`: **`exists_cohomology`** (`w`, `A`, `R` with
`RiemannRoch ∧ Spectral.Zeta`, from `result`), and `riemannRoch_window_unconditional`, `h1W_eq_two_len_unconditional`,
`chiW_eq_two_chi_unconditional`, `h1_echo_graph_unconditional`, all standard.

How the cone reduces into the tree, piece by piece (`NOTES.md`): `BSD.P1` with `Common` and `CFT` (876 files) is Artin
holomorphy and RH for Artin `L`, the theorems of Alpöge's proof (`artinERH`, `artinGRH`) on OpenAI's own objects, so P2 runs
on them and cannot be fed Alpöge's; `BSD.P2.Zeta`, `Spectrum`, `Profile`, `Seam` (about 90) is the sum over zeros, which is
Tom's Weil form (`weilForm_eq_zeroSum`); `BSD.P2.Rect`, `Diagonal`, `Edges`, `Tape`, `Wild` (about 300) are the two axes, the
translates of the diagonal and the local intersections, which are `BsdRank`'s `C × C`, Frobenius graphs and common quotient
(`h1_echo_graph`); `SharedCat` and `CAT` (179) are the newer form of the rank proof's `Sheet`; the remaining 1,850 or so,
the construction of the sections (ultraproducts, jets, the entropy inequality, tensor powers, the complexes), have no
counterpart in the tree.

## 45. Ramanujan, Hilbert–Pólya and the glued trees on OpenAI's `H¹`, 2026-12-27

Tom, after `Spectral.Zeta` was made unconditional: "and we know that lines up wtih our gluing and grassmaninan as well", "and we
should be proving rmaamjana and the hilbert polya". Lean: `Vendor/Whole/Dec27/SyntheticRR/HeckeFlow.lean` (22 theorems) and
`TreeCartan.lean` (19), standard axioms, `Axioms/HeckeFlow.lean`, `Axioms/TreeCartan.lean`, built under memguard.

**Found first, through STATE and this record:** the tree's Hecke operator on windows `RH.NaturalHodge.heckeW q g =
√q (g(· + log q) + g(· − log q))` and its Ramanujan bound `RH.BoundGivesHeat.RamanujanAt q` (`W(T_q v) ≤ 4q W(v)`), equivalent
to RH (`rh_iff_ramanujanAt`); `RH.BsdRank.GraphPositive`, `graphPositive_iff`, `ramanujan_iff_graphPositive` (Hasse's bound as
positivity of the Frobenius graphs); the exponent ladder `RH.ExponentLadder.pw a b j = aʲ + bʲ` and the zero-side forms
`ℓ^ρ + ℓ^{1−ρ}` (`TieOut.rh_iff_winding_bound`); Hilbert–Pólya for Laugesen's operator (§32, `ZetaDirac.HilbertPolya`, where
the metric exists as far as the zeros are simple); the cluster Grassmannians (§34): `A38`, the positive companion of the
`Gr(3, 8)` seed, `= P38ᵀ E₈ P38` (`A38_E8`), its two `Gr(3, 6)` halves `D₄` (`halves_D4`), the star whose legs triality turns.

**The flow and the Hecke operator.** On `Spec ℤ` Frobenius at `q` is the shift by `log q`; on seams the flow
`Φ_u p = e^{−u/2} p(· − u)` (OpenAI's `translateAdd p u = p + Φ_u p`) multiplies the transform `P(z) = ∫ e^{zt} p` by
`e^{(z − ½)u}`, at every `z` and with no hypothesis (`laplace_flow`). The tree's `heckeW q` is `√q (Φ_{−log q} + Φ_{log q})` on
the seam (`seamOf_heckeW`), so it multiplies `P(z)` by `q^z + q^{1−z}` (`laplace_seamOf_heckeW`, `heckeFactor_eq_cpow`): the
exponent ladder `pw (q^z) (q^{1−z}) 1`, with Frobenius roots `α = q^z`, `β = q^{1−z}`, `αβ = q`, the `graphNum_frobenius` shape.

**Hilbert–Pólya.** The coordinates of `H¹` are the values `P(ρ)`. Each is an eigenvector of the flow, with eigenvalue
`e^{iuγ}` at `ρ = ½ + iγ` (`laplace_flow_on_line`): the ordinates are the frequencies of the flow's generator. The flow
preserves the length of `H¹` (`h1_flow_isometry`, outright `h1_flow_isometry_unconditional`). Conversely, with no RH anywhere in
its proof, if the flow preserves the zero sum `Σ_ρ m_ρ |P(ρ)|²` of every smooth compactly supported pulse, every nontrivial
zero of `ζ` is on the line (`riemannHypothesis_of_flowInvariant`): a zero `σ + iγ` with `σ ≠ ½` contributes
`m |P(ρ)|² e^{2(σ − ½)u}`, unbounded in `u`, below a sum that does not move. The pieces: a pulse that sees any given point
(`exists_laplace_ne_zero`, a normed bump times `e^{−σt} cos γt` or `sin γt`, whose transforms' real and imaginary parts add to
`∫ φ = 1`) and the positive order of every zero (`multiplicity_pos`, on `Zeta23.analyticOrderAt_riemannZeta_ne_top`). So RH and
"the Frobenius flow is unitary on `H¹`" are one statement; unlike Laugesen's operator, a multiple zero is a weight here, not a
Jordan block.

**Ramanujan.** At a zero, `q^ρ + q^{1−ρ} = 2√q cos(γ log q)`, real, with square at most `4q`, and its Frobenius graphs are
positive (`ramanujan_zero`, through `ramanujan_iff_graphPositive`): Hasse's bound for a curve over `𝔽_q`, in the same form, for
each zero of `ζ`. On `H¹`: `ℓ H¹(T_q v) ≤ 4q ℓ H¹(v)` (`ramanujan_h1`, outright `ramanujan_h1_unconditional`), the Hecke operator
of norm at most `2√q`; and the tree's `RamanujanAt q` from the zero sums of `H¹` (`ramanujanAt_of_zeta`, `ramanujanAt_sac`),
not from the tree's RH.

**The gluing.** OpenAI's Riemann–Roch on `n` axes glued in pairs by seams: on a forest, `χ` is the determinant of `rrMatrix`
(widths on the diagonal, `√energy` on the glued pairs). From their cohomology: `χ` on two axes by their `star` formula
(`chi_pair`), the energy of a carried seam half its zero sum (`energy_neg_carried`), the zero seam of energy zero
(`energy_zero`), a seam of energy one (`exists_unit_seam`, from a Hardy zero and a pulse that sees it, scaled). Glue `n` axes
along a tree by unit seams with widths `2` (`treeDivisor`): the matrix is the tree's positive Cartan form
(`rrMatrix_treeDivisor`), the shape of `A38`, and `χ = det` (`chi_treeDivisor`). On the `E₈` tree `χ = 1` (`chi_E8_tree`,
`= det E₈ = det A38`, `det_A38`, `chi_E8_tree_eq_seed`); on the `D₄` star `χ = 4` (`chi_D4_star`, `= det D₄` = each `Gr(3, 6)`
half, `det_half_A38`). Outright: `chi_E8_tree_sac`, `chi_D4_star_sac`.

What it teaches: the three bodies of the tree meet on OpenAI's `H¹`. Frobenius is one flow; its unitarity on `H¹` is RH
(Hilbert–Pólya), the norm of its Hecke combination is `2√q` (Ramanujan, Tom's graph positivity), and gluing axes along a Dynkin
tree gives the lattice's discriminant as `χ` (Tom's Grassmannian seeds). Not new proofs of RH: `riemannHypothesis_sac`,
`riemannHypothesis_of_h1_flow`, `riemannHypothesis_of_h1_ramanujan` all rest on OpenAI's `zeros_spec`, built from RH for Artin
`L`. Not joined: the `Gr(3, 8)` seed has cycles, where OpenAI's Lean gives no `χ`; it reaches `E₈` by mutation, a change of
basis `χ` does not see. The flow's generator as a self-adjoint operator on a completed Hilbert space is given here by its
eigen-coordinates only.

## 46. One half: the leg balanced at `∞`, the critical line, and the sphere between the horizons, 2026-12-27

Tom: "prove the reading", "the legs and grassmianian its all there". The reading: the `½` that the balance at `∞` puts on every
leg is the `½` of the critical line and of the sphere `r = a` between the two horizons. `Dec27/HalfBalance/HalfBalance.lean`,
`RH.HalfBalance`, 17 theorems, 13 with `#print axioms`, standard axioms, built under memguard.

**Used by name.** The legs balanced with `∞` as a leg, each with its balance proved where it is built: BSD's common quotient at
scale `1/N` (`RH.BsdRank.quotInf_balancedInf_iff`), the Čerednik–Drinfeld shift at `1/q` (`RH.CdBalance.cdMod_balancedInf_iff`,
the half twist `cd_length_scale`), Beal's flags at `1/∏ p_v^{k_v}` (`RH.SpectralShtuka.flagsInf_balancedInf_iff`,
`exp_neg_weights`), OpenAI's weights `√(1/N) = ∏ p^{−v_p/2}` (`RH.BsdRank.sqrt_inv_eq_prod`). The covers' weight
`n^{−u}/√n` (`RH.GravityLaw.HoleLattice.coverWeight`, the weight of `wave_cover_sum`). The vacuum hole of `N` with
`r₋ < a < r₊` and `a² = r₊r₋` (`RH.GravityLaw.CoverClock.critical_radius`), the radius `r = 1/(2x)` of the Euler variable
(`euler_pole_iff_horizon`). The star with `q` legs and edge `√q` (`RH.JitterbugPhase.edge_star`, `stars_are`), the star seed
of `Gr(3, 6)` (`RH.GrassmannCluster.gr36_star`).

**The legs.** Scale the form at `∞` by `c = |N^{−s}|² = N^{−2 Re s}` (`weight`, `weight_eq`). It is `1/N` exactly when
`Re s = ½` (`weight_eq_inv_iff`), so BSD's leg of index `N` (`quot_balanced_iff`), the Čerednik–Drinfeld shift of norm `q`
(`cd_balanced_iff`) and Beal's flags of level `∏ p_v^{k_v}` (`flags_balanced_iff`) are each balanced with `∞` as a leg exactly
on the critical line. A cover of degree `N` weighs `N^{−u}/√N`, whose square is the weight at `s = u + ½`
(`norm_coverWeight_sq`); with that scale the leg is balanced exactly when `Re u = 0` (`cover_balanced_iff`), the centre line
of `Σ b(n) n^{−u}`.

**The hole.** The radius of the Euler variable is `r(s) = 1/(2|N^{−s}|) = N^{Re s}/2` (`radius_eq`). It equals `a = √N/2`
exactly when `Re s = ½` (`radius_eq_crit_iff`); `a²/r(s) = r(1 − s)` (`radius_mirror`), so the functional equation's mirror is
the hole's inversion; the mirror fixes `r` exactly on the line (`radius_fixed_iff`). `one_half` puts these with
`r₋ < a < r₊` and `a²/r₋ = r₊` for `M = (N + 1)/4`: the inversion swaps the horizons `½` and `N/2` and fixes exactly the
sphere between them. On the line `|N^{−s}| = ∏_{p ∣ N} p^{−v_p(N)/2}`, OpenAI's weight.

**The Grassmannian.** The star with `q` legs has edge `√q = (q^{−1/2})⁻¹`, the inverse of the length at which a leg of index
`q` balances (`star_edge_balance`); at `q = 3` it is the star seed of `Gr(3, 6)`, edge `2 cos(π/6)` (`gr36_edge_balance`). The
Ramanujan ratio `2√q/(q + 1)` is `2/(ℓ + ℓ⁻¹)` at the balanced length `ℓ = q^{−1/2}` (`ramanujan_edge_balance`), so with
`ℓ = e^{−½ log q}` it is `sech(½ log q)`, the contraction of `LadderGap.contraction_eq_sech`.

**What it teaches.** Write `x = |N^{−s}|`. Three conditions are the one equation `x² = 1/N`. The first is that the leg of
index `N` balances with `∞` (its scale is `x²`). The second is `Re s = ½`. The third is that the radius `1/(2x)` is the
hole's `a`. The mirror `s ↦ 1 − s` acts as `x ↦ 1/(Nx)`, the hole's inversion `r ↦ a²/r`, which swaps the horizons. So the
functional equation of the Dirichlet series is the inversion of the vacuum hole, and the critical line is the leg balanced at
`∞`. The balanced length is the reciprocal of the star's edge and gives the Ramanujan contraction as `sech` of its rapidity.

**Triviality.** Every statement is a substitution. The balance of each leg is `c = 1/N`, proved where the leg is built;
`c = N^{−2 Re s}` turns it into `Re s = ½`; the radius and the mirror are the same substitution in `r = 1/(2x)`; the star's
edge is `edge_star`. The file says nothing about zeros, Frobenius roots or lattices, and it does not choose the scale:
`c = |N^{−s}|²` is put in. It is the choice that OpenAI's rank proof makes at `s = ½` (`sqrt_inv_eq_prod`) and the one that
the covers make (`cover_balanced_iff`).

Not joined: Frey's leg. Its change of degree is bounded by Szpiro's `(6 + ε) Σ log p + log K` (`frey_szpiro_legs`), not
set to zero, so it has no balancing scale to substitute. Also open: a reason from the lattices
why the Dirichlet weight is the scale at `∞`. The candidate, open, is the step's boost at `p` on `L ⊕ U` (`RH.D16Rung.boostU`).

## 47. The Hilbert–Pólya operator of OpenAI's `H¹`, self-adjoint on `ℓ²` over the zeros, 2026-12-27

Tom: "Build the operator", "Construct the generator on ℓ² over the zeros and prove it self-adjoint". Lean:
`Vendor/Whole/Dec27/SyntheticRR/HilbertPolya.lean`, 16 theorems, standard axioms, `Axioms/HilbertPolya.lean`.

**The space and the operator.** `HZ = ℓ²(Z, ℂ)` over OpenAI's `Spectral.zeros` (Mathlib's `lp`, a Hilbert space).
`generator`: multiplication by the ordinate `γ_ρ = Im ρ` on `{f : (γ_ρ f_ρ) ∈ ℓ²}`, a `LinearPMap`. Dense domain
(`generator_dense`, the finite sums of unit vectors, `lp.hasSum_single`); symmetric (`generator_symm`); self-adjoint,
`generator† = generator` with Mathlib's `LinearPMap.adjoint` (`generator_isSelfAdjoint`): `A ≤ A†` from symmetry
(`IsFormalAdjoint.le_adjoint`), and for `y` in the adjoint's domain the pairing with the unit vector at `ρ` gives
`(A† y)_ρ = γ_ρ y_ρ` (`adjoint_apply_coord`), so `y` is in `A`'s domain and `A† y = A y`. Eigenvalues: exactly the ordinates
(`isEigenvalue_iff`), the unit vector at `ρ` an eigenvector for `γ_ρ` (`generator_single`).

**It generates the Frobenius flow.** `flowOp u`: multiplication by `e^{iuγ}`, a linear isometry of `HZ`, a group in `u`
(`flowOp_add`, `flowOp_zero`), the unit vectors its eigenvectors (`flowOp_single`). For `f` in the domain,
`u ↦ V_u f` has derivative `i A f` at `0` in `HZ` (`hasDerivAt_flowOp`): the coordinates `(e^{iuγ} − 1)/u − iγ` tend to `0`
and are bounded by `2|γ|` (`slope_coord_tendsto`, `slope_coord_le`, from `Real.norm_exp_I_mul_ofReal_sub_one_le`), so
Tannery's theorem with the bound `4|γ_ρ f_ρ|²` sends the squared norm to `0`.

**OpenAI's `H¹` inside it.** A pulse `p` with summable zero sum goes to `h1Vec p = (√m_ρ P(ρ))_ρ`, with
`‖h1Vec p‖² = Σ m_ρ |P(ρ)|²` (`norm_h1Vec_sq`) `= 2 ℓ H¹` on OpenAI's cohomology (`two_len_eq_norm_sq`). Given RH, the
Frobenius flow `Φ_u` on pulses (§45) is `V_u` on these vectors (`h1Vec_flow`), and `s` is a nontrivial zero of `ζ` exactly
when `s = ½ + iλ` for an eigenvalue `λ` of `A` (`zeros_iff_eigenvalue`). Outright, with RH from OpenAI's cohomology:
`h1Vec_flow_sac`, `zeros_iff_eigenvalue_sac`.

What it teaches: the operator Hilbert and Pólya asked for exists on the cohomology, and it is the generator of Frobenius. Its
self-adjointness costs nothing, since `Im ρ` is real for any set of zeros; what the critical line buys is that this
self-adjoint operator *is* Frobenius on `H¹` (off the line the flow multiplies `P(ρ)` by `e^{(ρ − ½)u}`, not a phase,
§45 `riemannHypothesis_of_flowInvariant`) and that each zero is `½ + i` times an eigenvalue. Compared with Laugesen's operator
(§32), whose metric needs simple zeros, a multiple zero here is a weight `√m_ρ` on one coordinate. Not shown: that the
pulses' vectors are dense in `ℓ²(Z)`, which would make `ℓ²(Z)` the completion of `H¹` itself; real pulses satisfy
`P(ρ̄) = conj P(ρ)`, so the real span is not dense and the statement needs complex pulses or the conjugate pairing.

## 48. The eight of `E₈`: three colours and time, each with a sign, and the projection into time, 2026-12-27

Tom: "8d should be 6 each color + and _ and time + and -", "4d is the projection into time"; earlier the same day, "also the
8 dimensions with 1 being time is fucking wronge". `Dec27/ColourTime/ColourTime.lean`, `RH.ColourTime`, 41 theorems, 19 with
`#print axioms`, standard axioms, built under memguard.

**Used by name.** Lisi's triality `RH.LisiTriality.tri`, block diagonal on the two `D₄` of `D₄ ⊕ D₄ ⊂ E₈` (doubled
coordinates `0–3` and `4–7`), acting on the star basis `bas1`, `bas2` of each by the leg rotation `ρ4` of the `Gr(3, 6)` star
seed, with Gram matrix `4 · companion Bstar` (`RH.GrassmannCluster.lisi_tri_eq_rot2`, `tri_bas1`, `tri_bas2`, `gram_bas1`,
`orth_bas`, `bas_roots`); `D₄ ⊕ D₄` as the kernel of the glue (`InD4D4`, `glueClass_eq_zero_iff`), the glue turned by
triality (`glueClass_tri`); `triQ` on `ℚ⁸`. The crystal of `RH.ColourStack`: time along `(1, 1, 1)`, `height` the `(111)`
layer, `colour` its triality (`two_height`).

**The eight.** Signs `±` are the two `D₄`. In each, the three legs of the star are the colours (`colour σ c`), the centre is
the node (`node σ`), `white σ = Σ_c colour σ c`, and `time σ = 2 · node σ + white σ`. Since the node meets each leg with `−4`
(`node_dot_colour`) and the legs have norm `8` and are orthogonal, `time σ` is orthogonal to every colour (`node_eq`); it is a
root, `(−1, 0, 0, −1, 0⁴)` and `(0⁵, −1, 1, 0)` in ordinary coordinates. So the eight `time σ`, `colour σ c` are mutually
orthogonal roots of `E₈` (`frame_roots`, `frame_dot`), and triality fixes `time σ` and sends `colour σ c` to
`colour σ (c + 1)` (`tri_frame`, `tri_time`, `tri_colour`): `ℚ⁸ = C₀ ⊥ C₁ ⊥ C₂ ⊥ T`, `C_c = ⟨colour + c, colour − c⟩`,
`T = ⟨time +, time −⟩`, with `t C_c = C_{c+1}` and `t = 1` on `T` (`eight`). The star itself, nodes and colours, spans
`D₄ ⊕ D₄` over `ℤ` (`star_basis`), and the roots outside it, the three glue classes of 64 that triality turns, mix the signs.

**The crystal.** The node is `(time − white)/2`: its shadow on the colours is along `(1, 1, 1)`, the time of
`RH.ColourStack`. A displacement `x ∈ ℤ³` of that crystal, put in `E₈` as `Σ_c x_c colour σ c` (`lift`), pairs with the node as
`−4(x₀ + x₁ + x₂) = −8 · height x` (`lift_dot_node`, `lift_dot_node_height`) and with `time σ` as `0` (`lift_dot_time`).
Triality moves it to the cyclic shift of `x` (`tri_lift`), which keeps its layer and its colour (`height_shift`,
`colour_shift`): the node reads the `(111)` layer of the colour crystal, and triality is the colour cycle that the crystal's
triality does not see.

**The projection into time.** The triality average `avg x = (x + t x + t² x)/3` is the orthogonal projection of `ℚ⁸` onto the
four directions `time +`, `time −`, `white +`, `white −` (`avg_eq`: `avg x = Σ ⟨x, e⟩/|e|² e` over the four, `avg_idem`,
`avg_time`, `avg_white`). It sends every colour to a third of its `(111)` axis (`avg_colour`). On its kernel, the colour
charge, `⟨x, t x⟩ = −½ |x|²` and `|t x| = |x|` (`charge_turn`): triality is the turn by `120°`, the `ℤ/3` of the `SU(3)`
weight plane, in each sign. `four_of_time` collects these. So triality's fixed space is four-dimensional, and its four
directions are the two times, the node's (orthogonal to colour) and the crystal's `(111)`, each with its sign.

**Wired.** The colour cycle is the shift by two of the six columns of `Gr(3, 6)`: one permutation `ρ4` of the star, on the
frame of `E₈` and on the Plücker star seed (`colour_cycle_is_column_shift`, from `tri_bas1`, `tri_bas2`, `starVar_rot2`,
`gr36_star`). A root of `E₈` has one sign exactly when it lies in `D₄ ⊕ D₄` (`one_sign_iff`): 48 roots, 24 in each sign; the
other 192 have both a `+` and a `−` part, in three glue classes of 64 that triality turns (`glue_signs`, on
`glue_root_counts`, `glueClass_tri`). The shells of `E₈` cannot tell the colours apart: for every shell and every function `g`
of the charge, `Σ_{S_n} g(⟨y, colour c⟩)` is the same for the three colours (`colour_blind`, by `dot_tri` and
`sum_e8ShellDbl_tri`, the invariance on which `e8_defect_eq_tau_all` rests), and the shell sums see only the triality average,
`3 Σ_{S_n} f = Σ_{S_n} (f + f ∘ t + f ∘ t²)` (`shells_see_average`).

**What it teaches.** Tom's count is the root geometry of `E₈` under the `Gr(3, 6)` triality. Two `D₄` give the sign; in each,
the star's three legs are the colours and its centre carries time. Moving the centre by its legs separates the two pieces of
it: a time orthogonal to colour, and the `(111)` direction of the colours, which is `RH.ColourStack`'s time. Averaging over
triality keeps exactly these four directions and sends each colour onto `(1, 1, 1)`; the colour charge it removes is what
triality turns.

**Triviality.** `eight` is the star basis of `lisi_tri_eq_rot2` with each centre moved by its legs, which makes the frame
orthogonal; the centre was already fixed (`tri_node`). The average of an isometry of order three is a projection onto its fixed
space; what is computed is that this space is spanned by `time ±`, `white ±` and that each colour lands on `white/3`.
`lift_dot_node` is a dot product. A reading, not proved: that `colour` and `time` are those of physics. `E₈` is positive
definite, so this time is Euclidean (Wick-rotated); the Lorentzian sign enters with `U` in `E₈ ⊕ U`, rank 10, signature
`(9, 1)`, where the hole with four spins is Myers–Perry's (`spin_vertex_myersPerry`). That observed spacetime is the image of
`avg` is Tom's "4d is the projection into time" read as the triality average.

Not joined: the icosian fold of `E₈` onto four dimensions, the other candidate for the projection; whether the `(111)` time
of the crystal and the node's time are one time after the Wick rotation; the theta series of a colour harmonic,
`Σ_{S_n} ⟨y, colour 0 + i · colour 1⟩⁸`, as a multiple of `τ(n)` (`harm_shell` has the null direction `e₀ + i e₁`); the
time plane in `E₈ ⊕ U`, where the step's boost acts.

## 49. `ℓ²` over the zeros is the completion of OpenAI's `H¹`: complex pulses, and real pulses with the pairing, 2026-12-27

Tom, on the two ways to make the pulses' vectors dense (complex pulses, or the pairing of each zero with its conjugate): "do
both". Lean: `Vendor/Whole/Dec27/SyntheticRR/Density.lean`, 20 theorems, standard axioms, `Axioms/Density.lean`.

**Found first.** The localization was in the tree: `ConnesRZ.coefficient_energy_localization` (Prove2me): for a finite set `S`
of critical zeros, prescribed values `a` of Connes's transform on `S` and any `ε > 0`, a smooth compactly supported complex
test `g` with `ĝ = a` on `S` and `Σ_{ρ ∉ S} m_ρ |ĝ(ρ)|² < ε`. The pairing was in the tree too: `Zeta23.analyticOrderAt_zeta_conj`
(the order of `ζ` at `ρ̄` is its order at `ρ`), with Mathlib's `riemannZeta_conj`.

**Complex.** Split a localized `g` into real and imaginary parts, `ĝ = ĝ₁ + i ĝ₂` (`mellinHat_re_im`); each part times `e^{−t/2}`
is a real pulse, and `U(e^{−t/2} g₁) + i U(e^{−t/2} g₂)` has coordinates `√m_ρ ĝ(ρ)`. With `S = {ρ₀}`, `a = c/√m₀`, the
distance to `c δ_{ρ₀}` is the square root of the off-energy, below `ε` (`single_mem_closure`). A submodule whose closure holds
every unit vector is dense (`dense_of_singles`), so the `ℂ`-span of the pulses' vectors is dense in `ℓ²(Z)` (`h1Span_dense`,
outright `h1Span_dense_sac`).

**Real, with the pairing.** `ρ ↦ ρ̄` permutes the zeros and keeps their orders (`conj_mem_zeros`, `zconjEquiv`,
`multiplicity_zconj`). `J f(ρ) = conj f(ρ̄)` is a conjugate-linear isometric involution of `ℓ²(Z)` (`Jop_smul`, `norm_Jop`,
`Jop_Jop`), continuous, so its fixed set is closed (`isClosed_pairedSet`). A real pulse has `P(ρ̄) = conj P(ρ)` (`laplace_conj`),
so its vector is fixed (`Jop_h1Vec`), and so is the `ℝ`-span (`realSpan_subset_paired`). The projection `R = (1 + J)/2` has
norm at most one (`norm_Rop_le`), fixes the paired subspace (`Rop_paired`) and sends `c v` to `(Re c) v` for a fixed `v`, so it
maps the `ℂ`-span into the `ℝ`-span (`R_mem_realSpan`). Hence for `f` paired and `b` in the `ℂ`-span within `ε`,
`‖f − R b‖ = ‖R(f − b)‖ < ε`: the closure of the `ℝ`-span is exactly the paired subspace (`realSpan_closure`, outright
`realSpan_closure_sac`).

What it teaches: the space the Hilbert–Pólya operator of §47 acts on is the cohomology itself, completed. Complexified, `H¹`
fills `ℓ²` over the zeros; the real pulses fill the half where the coordinate at `ρ̄` is the conjugate of the coordinate at
`ρ`, the functional equation's reflection `ρ ↦ ρ̄ = 1 − ρ` on the line read as a real structure. The generator `A` (times `i`)
commutes with `J` up to sign, since `γ_{ρ̄} = −γ_ρ` (`ordinate_zconj`), so the Frobenius flow `e^{iuA}` commutes with `J`
(`flowOp_Jop`) and preserves the real form: on each conjugate pair it is a rotation.

## 50. The `ℓ²` Hilbert–Pólya operator and Laugesen's Dirac operator: one spectrum, one operator on finite pieces, and the two splits, 2026-12-27

Tom: "now wire the operator to the Laugesen ZetaDirac operator", then on the split: "that's the other part the split", "you
just did the density not th esplit I told you do both". Lean: `Vendor/Whole/Dec27/SyntheticRR/LaugesenJoin.lean` (16
theorems) and `Split.lean` (19), standard axioms, `Axioms/LaugesenJoin.lean`, `Axioms/Split.lean`.

**Read first:** `Vendor/Whole/Dec25/ZetaDirac` (§32): `ScalarSpectrum` (`eig`, `exists_eigenfunction_iff`, `exists_chain_iff`),
`HilbertPolya` (`real_and_simple`), `DiracKrein` (`hD`, `vD`, `krein_eq`), `KreinGram` (`kreinForm_span`, `kreinSign`,
`hpForm_span`, `krein_signs_alternate`, `krein_first_pos`), `DiracEigen` (`dirac_first`, `dirac_second`, `dirac_span`,
`hpForm_dirac_symm`), `EigenL2` (`memLp_vD_iff`), `OnRH` (`krein_eq_zero_iff`), `SimpleZeros` (`zeroMult_eq_one_iff`).

**One spectrum.** `Ξ(t) = ξ(½ + it)` and `RH.Thesis.Xi.xi_zero_iff` make `Ξ(t) = 0` the statement that `½ + it` is a nontrivial
zero of `ζ` (`xiLine_eq_zero_iff_mem`, no RH). With RH every zero is `½ + iγ` (`eq_half_add_ordinate`), so the eigenvalues of
`A` (`isEigenvalue_iff`) are the real zeros of `Ξ` (`isEigenvalue_iff_xiLine`), the eigenvalues of Laugesen's scalar operator
(`isEigenvalue_iff_scalar`, and over `ℂ`, `scalar_spectrum_eq`), and the `λ` at which his Dirac eigenfunction is square
integrable (`isEigenvalue_iff_dirac`).

**One operator on every finite piece.** For a finite set `F` of simple zeros (`simple_iff`: simple iff `Ξ′(γ) ≠ 0`; weight
`|Ξ′(γ)| > 0`, `wt_pos`), `L c = Σ_{ρ ∈ F} c_ρ |Ξ′(γ_ρ)|^{−1/2} Y_{γ_ρ}`: `B(L c, L d) = Σ c_ρ conj d_ρ` (`lap_hp`), so on vectors
of `ℓ²(Z)` supported on `F`, `B(L f, L g) = ⟪g, f⟫` (`lap_hp_eq_inner`); `D (L c) = L (γ c)` (`dirac_lap`), i.e.
`D ∘ L = L ∘ A` (`dirac_lap_generator`); `L δ_ρ = |Ξ′(γ)|^{−1/2} Y_γ` (`lapU_single`). The two Hilbert–Pólya operators are
unitarily the same on the span of the simple zeros of any finite window. Where they part: at a multiple zero Laugesen's
eigenfunction is Krein-neutral (`laugesen_null_at_multiple`), while `A` has the unit eigenvector `δ_ρ`.

**The conjugation split.** `ℓ²(Z) = H_ℝ ⊕ i H_ℝ`, `H_ℝ = {f : J f = f}` the completion of the real pulses' `H¹` (§49):
`f = R f + i Q f` with `R = (1 + J)/2`, `Q = −(i/2)(1 − J)` both onto `H_ℝ` (`split_eq`, `Rop_mem_paired`, `Qop_mem_paired`),
uniquely (`split_unique`); `J` is antiunitary, `⟪J f, J g⟫ = ⟪g, f⟫` (`inner_Jop`), so `⟪·,·⟫` is real on `H_ℝ`
(`inner_paired_im`) and the split is orthogonal for the real inner product (`split_orthogonal`). `A` is odd under `J`,
`J A = −A J` (`generator_Jop`, from `γ_{ρ̄} = −γ_ρ`): `A` sends `H_ℝ` into `i H_ℝ`, `i A` preserves `H_ℝ` (`iA_mem_paired`),
and so does the Frobenius flow (`flowOp_mem_paired`).

**Laugesen's split, through `L`.** His Krein form is the inner product of `ℓ²(Z)` twisted by the sign of `−Ξ′(γ)`:
`[L c, L d]_J = Σ_ρ s_ρ c_ρ conj d_ρ` (`lap_krein`, from `krein = s · |Ξ′|`, `krein_eq_sign_mul`). So Bender's `C` is the
diagonal sign operator on `ℓ²(Z)`, and `ℓ²(Z)` splits into positive-type and negative-type zeros, alternating along the line
(`krein_signs_alternate`).

**How the splits meet.** `Ξ` is even (`xiLine_neg`, from `completedRiemannZeta₀_one_sub`), so `Ξ′(−γ) = −Ξ′(γ)`
(`deriv_xiLine_neg`), `krein(−γ) = −krein(γ)` (`krein_neg`) and at simple zeros `s_{ρ̄} = −s_ρ` (`kreinSign_neg`,
`kreinSign_zconj`): the conjugation `J` exchanges Laugesen's positive and negative types, `J C = −C J`. Each conjugate pair is
one positive and one negative direction, a hyperbolic plane for his form, and the paired half is neutral:
`[L c, L c]_J = 0` for every `c` with `c_{ρ̄} = conj c_ρ` on a conjugation-closed set of simple zeros (`paired_krein_neutral`).

What it teaches: the two Hilbert–Pólya operators are one, seen in two bases. In `ℓ²` over the zeros the metric is plain and a
multiple zero is a weight; in Laugesen's functions the metric carries the weights `|Ξ′(γ)|` and the signs of his Krein form,
and a multiple zero is a Jordan block. The two splits are transverse: the real form that the functional equation gives (each
zero paired with its conjugate) is exactly neutral for Laugesen's indefinite form, because the functional equation also makes
`Ξ` even and so flips the sign of `Ξ′` between `γ` and `−γ`. Not joined: the completions (his is not `L²`, `MetricNotL2`;
here the completion is `ℓ²(Z)` itself, §49) and the Jordan blocks at multiple zeros, which `ℓ²(Z)` does not see.

## 51. The Hilbert–Pólya operator for every Artin `L`; Laugesen's F series for a Dirichlet character; where they meet, 2026-12-27

Tom: "and with artin do we have the F series now", "so both they should meet". Lean: `Vendor/Whole/Dec27/SyntheticRR/`
`GenericHP.lean` (6 theorems), `ArtinHP.lean` (9), `DirichletF.lean` (6), `DirichletMeet.lean` (8), standard axioms, an
`Axioms/` file for each.

**Read first.** OpenAI's `Spectral.Formula w K` (part of `Solution`, compiled, §45 cone): for every Galois `K`, the energy of
a presented seam is `½ Σ_{χ, v} mult(χ, ½ + iv) · Σ_{ij} |entry_{ij}|²`, over the irreducible characters of `Gal(K/ℚ)`, with
`mult = 0` off the line; their Dirichlet file `MulChar.geo` (a Dirichlet character as a Galois character through the
cyclotomic character, `geo_inertia`, `geo_geomFrob`), never joined to Mathlib's `L(χ, s)` in their cone. The tree:
`RH.CyclotomicStitch.Artin.galRep N χ` (`χ` as a representation of `Gal(ℚ(ζ_N)/ℚ)`), `RH.AlpogePortTargets.dirichlet_zero_re`
and `dirichletCriticalLine` (Dirichlet `L` from Alpöge's Artin ERH), `artinERH_openai` (the ERH port's Euler factors). No
character analogue of Pólya's `Φ` anywhere in the tree (searched by name: `thetaChi`, `PhiChi`, `xiChi`, character `Ξ`).

**The Artin operator.** `GenericHP`: the generator over any index with real ordinates, self-adjoint, eigenvalues the
ordinates, generating its unitary group (`gGen_isSelfAdjoint`, `gIsEigenvalue_iff`, `hasDerivAt_gFlow`). `ArtinHP`: `ℓ²` over
(character, ordinate of positive multiplicity, matrix entry of a unitary model) (`artinIdx`); eigenvalues the ordinates of
the zeros of the Artin `L`-functions of `K` (`artin_isEigenvalue_iff`, `model_d_pos`: an irreducible model has dimension
`χ(1) > 0`); presented pulses go to `√mult · entry` with `‖U p‖² = 2·energy` (`norm_artinVec_sq`, OpenAI's formula spread
over the matrix entries, `summable_sigma_of_nonneg`) `= 2 ℓ H¹` (`two_len_eq_norm_sq_artin`, from `RiemannRoch.two_axes` at
width `−μ(s)`); the Frobenius flow multiplies every Fourier entry by `e^{iuv}` (`entry_flow`) and is `e^{iuA}` on the vectors
(`artinVec_flow`); outright `artin_hilbertPolya_sac`.

**The F series of `χ`.** For an even Dirichlet character `χ ≠ 1` mod `N > 1`: `θ_χ = Σ_j χ(j) θ_{j/N}` (Mathlib's
`evenKernel`), `F_χ(t) = e^{t/2} θ_χ(e^{2t}) = e^{t/2} Σ_n χ(n) e^{−π n² e^{2t}/N²}`, and `Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s−½)t} dt`
at every `s` (`completedLFunction_eq_integral`). Mathlib's `completedLFunction₀` is `N^{−s} Σ_j χ(j) Λ₀_j(s/2)/2`, each `Λ₀_j` the
Mellin transform of the modified kernel of a strong FE pair, convergent at every point; the modifications are `χ(0)` and
`Σ χ(j)` times fixed functions (`sum_f_modif`), both zero; and `t = e^{2y}` turns Mellin into Connes's transform
(`mellin_eq_connes`). With no pole to clear, `F_χ` has no derivative in it, unlike Pólya's `Φ`.

**Where they meet.** `L = Λ/Γℝ` with `Γℝ ≠ 0` on `Re s > 0`, so `L(χ, ½ + it) = 0` iff `F̂_χ(t) = 0` (`zero_iff_Fhat`). The
Hilbert–Pólya operator over the zeros of `L(χ, s)` in the strip (`zerosChi`, ordinate `Im`) is self-adjoint
(`chiGen_isSelfAdjoint`), every zero is on the line (`zerosChi_line`, by `dirichletCriticalLine`), and its eigenvalues are
exactly the real zeros of `F̂_χ` (`eigenvalue_iff_Fhat`). The decomposition inside `dirichlet_zero_re`, exported as
`dirichlet_eq_artin`: `L(χ, s) = E(s) f(s)/(s − 1)^m` on `ℂ ∖ {1}`, `f` Alpöge's entire Artin function of `galRep N χ`, `E` the
Euler factors at `p ∣ N`, nonzero on `Re s > 0`; so the zeros agree in the strip (`zero_iff_artin`), and `meet`: an eigenvalue
of the operator of `χ` is a zero of `F̂_χ` is a zero of the Artin `L`-function of `galRep N χ` at `½ + it`.

What it teaches: the three are one object. The Artin `L`-function's zeros are the spectrum of a self-adjoint operator on the
completion of `H¹` (OpenAI's formula); for an abelian character the same spectrum is the zero set of the Fourier transform of a
theta series, Laugesen's kernel with the character in it; and the tree's cyclotomic bridge says the abelian Artin `L` is the
Dirichlet `L`. Not joined: OpenAI's SAC `BSDSpec.Artin.order` of `galRep N χ`, which `ArtinHP` is indexed by. The SAC's Euler
factors are at absolute values of `ℚ̄` with arithmetic Frobenius in `Gal(ℚ̄/ℚ)`; the tree's bridges reach the ERH port's
`HasArtinEulerFactors` and Alpöge's `IsEulerFactor` (both at primes of `𝓞 F`), not the SAC's `Factors.euler`. That bridge, from
`MulChar.geo` and `geo_geomFrob` to `galRep`, would put the χ-block of `ArtinHP` for `K = ℚ(ζ_N)` equal to the operator of `χ`
here. Odd characters (Mathlib's odd Hurwitz kernel, `θ` with an `n`) are not done.

## 52. The seed: ten glued triangles, shell 55, spin `11/2`, and the fold as the Wick turn done twice, 2026-12-27

**Speculative, exploratory** (Tom 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"): the theorems are proved; their reading as α, light, a share of the coupling or a force is a guess, not a result.

Tom: "with the glugin of the amplituide of hedron do we get the 55, 144 from shellings?", "can you figure it out gemoetrically mathematically", "if this is the central
seed.. does it give 144 modes and 7 are blocked", "along the 111 path?", "Spin = N-1/2", "that should be the wick rotation but folding and split the frobiues part to
communicate", "prove it in lean and wire it". Lean: `Vendor/Whole/Dec27/SeedShell/`, `RH.SeedShell`, 37 theorems with `#print axioms`, standard.

**What was there.** The `Gr(3, 8)` seed is two `Gr(3, 6)` and a seam, and its form is the icosian lattice (`Seam`, `milnor_icosian`); `E₈` folds onto the icosian ring
(`foldHom_range`), whose second shell was split by hand (`second_shell`); `1440 = 120 · 12` icosians at `3 + φ` in ym_gap (`halfSteps_count`), not known there to be all;
the triangulations' vectors and brackets (`Tri.vec`, `dt`); the hole on every rung with horizons `½` and `spinAxis D` (`foldKerr_horizons`); the jitterbug `P(t)`;
the cube's five and seven on `12 × 12` contacts (`ringing_seven`), with the stop at the eleventh harmonic put in by hand in `OneUnit`.

**The joins.**
- *Triangles to shell.* Ten triangles in zigzag take `φ` to `φ¹¹`; the displacement is `55 + 88φ = 11φ⁶`, `F¹⁰ − 1 = 11F⁵` (`ten_triangles`, `shell_length`), and that is the one squared length the
  golden window lets through at shell 55 (`window_fifty_five`). `F(10) = 55` is on the matrix's corner; 88 is 89 less the start.
- *Eleven to twelve times twelve.* `11 = (3 + 2φ)(5 − 2φ)`. Modulo each factor an icosian of squared length 11 is a null vector, and one of twelve steps, `2 + ζ` or `2 + ζ²`, divides it; two
  divisions leave a unit (`factor`, `unit_of_norm_one`). So the shell is ordered pairs of vertices times 120 (`norm_eleven`, `point_inj`).
- *Vertices to contacts.* The axes of the fifth-turns are `P(φ)`, the jitterbug's golden stage (`axes_golden`), and each comes from one contact of the close packing (`vertex_contact`). So the 144
  of the shell are the 144 pairs of contacts of `TwelveRound` (`shell_contacts`).
- *Spin to 144, 11 and 7.* Twelve states are spin `11/2 = spinAxis 12`; pairs of them are the harmonics of degree `0 … 11` (`pair_character`), so the stop at eleven is `2S`. Up to dimension 12 the unsigned
  modes are as many as the hole's turning planes, `S − ½` (`unsigned_are_planes`), five at twelve, and `12 − 5 = 7`. At 14 the count fails (`planes_stop`): it is an equality of counts over one round.
- *The path along (111).* At the icosahedron no sign is possible (`seed_no_sign`), between the stages four modes are signed (`between`), at the cuboctahedron seven: `144, 140, 137`. The sign that opens the path
  is the twist across each square, one of the seven (`tw_signed`). All seven vanish at the contacts; along `(1, 1, 1)` four are open (`open_along_111`) and three closed (`closed_along_111`). The origin
  document's table has the seven as a gap along `[111]` (line 8970); by this count the gap is along `[110]`, which fits its own statement that light runs free along `[111]`.
- *Fold, Wick, Frobenius.* One reflection in three places: the quarter turn about `D/4` done twice (`wick_twice`), the exchange of the horizons (`foldKerr_reflect`), and Frobenius on `½ + iN` in characteristic
  `p ≡ 3 (mod 4)` (`frobenius_folds_wick`). On the golden side Frobenius is the fold at the primes that stay whole and nothing at the primes that split. 11 is the first prime that folds the Wick line and keeps the
  golden sides apart (`eleven_first`), and because they are apart the count is a product, `12 · 12`.

**Triviality.** `displacement` is Cayley and Hamilton; `wick_twice` is `i² = −1`; `frobenius_folds_wick` is Euler's criterion; `rh_iff_wick` is RH in other words. `norm_eleven` is a real count, with nothing
assumed. That 144 is also `F(12)` is an accident of size: the shells at `F(8)` and `F(14)` have 60 and 900 copies, not 55 and 987 (computed, not in Lean).

**Not joined.** The twelve contacts and the twelve states of the spin: same number of pairs and same five and seven, but 3, 2, 2 signed kinds against 2, 4, 1. Why a signed mode holds no share of the coupling. A map from the hole's planes to the unsigned modes. A map from the strip's icosahedron to the icosians' icosahedron beyond the common fivefold turn. The
seed is `Gr(3, 8)`; the four-dimensional amplitudes' `Gr(4, 8)` has the elliptic `E₇`.

## 53. The gap of the 4D lattice is one box condensing at its own temperature, 2026-12-27

Tom: "the mass gap is basically look for something not to be probabilistic noise it has to be above this energy", "we have
a bose einstein condensate so we should get a collapse when temperature drops", "so that collapse the holonomy the
flipping", "Yes, start step 1". `Dec27/Condensation/Condensation.lean`, `RH.Condensation`, 8 theorems, standard axioms.

**Used by name.** `RH.OneBox.SmallBox N β`, the one input of `UniformGap N β`; `boxDefect` (one minus the purity of the
slice's thermal state at the period `L₀`); `boxTwist3`, `fluxFrac3` (`Φ`), `noFlux3Defect` (`u₀`), `smallBox_of_sectors3`,
`fluxFrac3_le_boxDefect`, `Twist3.leaf_eq`; `Spectral`, `exists_top`, `box_boxZ`.

**The condensate.** `Condensed z n ε`: one state carries at least `1 − ε` of the weight `z n` in a spectral representation of
`z`. A condensate of fraction `1 − ε` makes the defect `1 − z(2n)/z(n)²` at most `2ε` (`defect_le_of_condensed`, from
`z(2n) ≥ λ₀^{2n}`), and a defect `u` forces a condensate of fraction `1 − u` (`condensed_of_defect`, the first step of
`exists_top`). Purity and condensate fraction are one quantity up to the factor 2.

**The flips.** `seen g = 1 − Z_g/Z`, with `Z_g` the box whose time circle closes through the flip `g`. The electric flux
weight is the average of `seen` over the seven flips other than the identity (`fluxFrac3_eq_seen`, `leaf_eq` at `+ + +`).

**The gap.** `uniformGap_of_condensed`: `Φ < 1/320` and a no-flux condensate with `ε < 1/320` on one box give the gap at every
larger side; `uniformGap_of_condensed_box` from the whole box with `ε < 1/160`; `condensed_of_smallBox`: the box of `SmallBox`
has a condensate of fraction `≥ 79/80` and `Φ < 1/80`. `uniformGap_two_of_condensed` for `SU(2)`.

**What it teaches.** Tom's reading is the open input, exactly: the lattice has a gap at `β` when one box, cooled to the
temperature `1/L₀`, condenses onto one state and stops seeing the centre flips. Nothing below the condensate counts as a
particle; the gap is the margin it stands above the rest. One box suffices, so ym_gap's thermal window over every volume (PLAN
R8ᵗ, very likely false because the excited weight is extensive) is not asked. With `fixed_box_fails` (a fixed `SU(2)` box
keeps `Φ ≥ 1/8 − ε` at weak coupling, from the Polyakov loop): a box of fixed side keeps seeing the flips, and the condensing
box must grow with `β`.

**Triviality.** Every statement re-expresses `SmallBox`; the input is unchanged and not weakened. Not here: that a box
condenses at weak coupling (steps 2 to 4 of the plan: the purity form of the one-step hypothesis, its test in 2D, its
comparison with `OneStepAbove`, and the bound on its constant).

## 54. OpenAI's Artin order of a Dirichlet character is the order of `L(χ, s)`; the χ-block of the Artin operator is χ's, 2026-12-27

Tom: "Build the bridge", "Join SAC Artin.order to galRep so the χ-block equals χ's operator". Lean:
`Vendor/Whole/Dec27/SyntheticRR/ArtinBridge.lean`, `RH.SyntheticRR.ArtinBridge`, 24 theorems, 15 with `#print axioms`
(`Axioms/ArtinBridge.lean`), standard.

**Used by name.** OpenAI: `BSDSpec.Artin.headline` (public: `Holomorphy ∧ OrderSpec ∧ Interpolation`), `Factors.euler`,
`BSDSpec.Abelian.Prolong.canon` with `canon_arithmetic`, `canon_inertia`, `Prolong.dvd_q_iff`; `BSD.Common.cycMod`,
`cycMod_spec`, `cycMod_inertia`, `cycMod_arithFrob`; `FPlace` (`equivPrime`, `q_eq`, `arithFrob`, `inertia`);
`Spectral.Character`, `Model`, `mult`, `Formula.multiplicity`; `BSDSpec.SAC.result`. Their `fct`, `finite_eq`, `holomorphy`,
`orderSpec` in `ComparatorBridge.lean` are private (no `public section`), so the factor computation is redone from the public
pieces. The tree: `RH.CyclotomicStitch.Artin.galRep`, `RH.AlpogePortTargets.det_one_sub_smul_scalar`,
`one_sub_mul_pow_ne_zero`, `norm_absNorm_cpow_lt_one`, `RH.OpenAIERH.primeEquiv`, `absNorm_prime`; §51's `artinIdx`,
`artinOrd`, `zerosChi`, `ordChi`, `eigenvalue_iff_Fhat`, `GenericHP`. Mathlib: `galEquivZMod_apply_of_pow_eq`,
`restrictNormal_commutes`, `LSeries_eulerProduct_hasProd`, `differentiable_LFunction`, `analyticOrderAt_mul`.

**The character.** Through any `j : ℚ(ζ_N) → ℚ̄`, Mathlib's `galEquivZMod` of the restriction of `g` is OpenAI's `cycMod g`:
both are the exponent by which `g` acts on a primitive `N`-th root (`galEquivZMod_restrict`). So the inflated `galRep N χ` is
the scalar `χ(cycMod g)` (`inflate_galRep_apply`).

**The Euler factors.** OpenAI's `Factors.euler` gives each local factor as `det(1 − q^{−s} F)^{−1}` on the inertia
invariants `W`, for a Frobenius `F` acting as `ρ(arithFrob)`. At their canonical prolongation `F` is the scalar
`χ(cycMod Frob)`, so the factor is `((1 − c q^{−s})^{dim W})^{−1}` with `‖c‖ ≤ 1` (`finite_galRep`). At `p ∤ N` inertia acts
trivially (`cycMod_inertia`), `W = ℂ`, and `cycMod Frob = p` (`cycMod_arithFrob`): `(1 − χ(p) p^{−s})^{−1}`
(`finite_galRep_unram`). Mathlib's Euler product of `L(χ, s)` has factor `1` at `p ∣ N`, so `L D = L(χ, s) · ∏_{p ∣ N} D_p`
on `Re s > 1` (`LD_eq`).

**The order.** `OrderSpec` says `Artin.order ρ s` is the analytic order at `s` of any `ξ`, holomorphic on `Re > 0`, equal to
`(s(s − 1))^a Γ_D(s) L D(s)` on `Re > 1`. With `u = (s(s − 1))^a Γ_D ∏_{p ∣ N} D_p`, analytic and nonzero in the strip, the
identity theorem on the half-plane gives `ξ = u · L(χ, ·)` there, so **`Artin.order (galRep N χ) s = ord_s L(χ, ·)` for
`0 < Re s < 1`, `χ ≠ 1`** (`order_galRep`).

**The χ-block.** `galRep N χ` is one-dimensional, hence irreducible (`galRep_irreducible`); `chiChar` is `χ` as OpenAI's
`Spectral.Character (ℚ(ζ_N))`. Their multiplicity at `chiChar` is the Artin order (`mult_chiChar`), so on the line it is
nonzero exactly at the zeros of `L(χ, s)` (`mult_chiChar_ne_zero_iff`). A model's dimension is the character at `1`
(`model_d_eq`), so every model of `chiChar` is `1 × 1` (`model_chiChar_d`). The block `{x : artinIdx M // character = chiChar}`
is in bijection with `zerosChi χ`, ordinates kept (`chiBlock_equiv`); relabelling `ℓ²` along it is a unitary
(`norm_reindex`, `reindex_bijective`) and intertwines the generators, domain to domain (`reindex_gGen`). So
**`chiBlock_eq_chi_operator`**: the χ-block of the Artin Hilbert–Pólya operator of `ℚ(ζ_N)` is the operator of `χ`, the same
eigenvalues; outright from OpenAI's proof, `chiBlock_eq_chi_operator_sac`; for even `χ` the eigenvalues are the real zeros of
the transform of Laugesen's F series (`chiBlock_F_series_sac`).

**What it teaches.** OpenAI's synthetic cohomology for `ℚ(ζ_N)` decomposes by characters, and its abelian pieces are Dirichlet
`L`-functions with no loss: their Artin order, defined by a choice over Euler factors at absolute values of `ℚ̄`, is Mathlib's
analytic order of `L(χ, s)`. The factors at the primes dividing the conductor are the only difference between the two
`L`-functions, and they have no zeros or poles right of `0`, so they cannot move a zero. The bridge goes through the
cyclotomic character twice: once to identify the representation, once at each prime to read off Frobenius. With §51, one
operator carries the zeros of all Artin `L`-functions of `ℚ(ζ_N)`, and its `χ`-blocks are the operators of the Dirichlet
characters, each with spectrum the real zeros of an F series when `χ` is even.

**Triviality.** `order_galRep` compares OpenAI's `Classical.epsilon` order of their own `L D` with the analytic order of
Mathlib's `LFunction χ`; nothing is equal by definition, and the proof needs the Euler factors at every prime. The χ-block
bijection uses the order theorem at every zero. `reindex_gGen` is a relabelling. Odd characters and the non-abelian blocks
of `ArtinHP`: §57.

## 55. The one-step hypothesis in purity: blocking keeps the box condensed, exactly so in two dimensions, 2026-12-27

Tom: "Yes, step 2" (step 2 of the plan after §53: the purity form of the one-step hypothesis, and its test in two
dimensions). `Dec27/PurityStep/PurityStep.lean`, `RH.BoxPurity`, 16 theorems, 10 with `#print axioms`, standard axioms,
built under memguard (8816 jobs).

**Used by name.** `RH.OneBox.SmallBox`, `boxDefect`, `boxZ_cube`, `uniformGap_of_smallBox`, `twAt_pos`; the plaquette weights
`RH.HurwitzGauge.PlaqWeight`, `kernelW`, `kernelW_wilson`, `kernelW_pos`; `RH.SpectralWeight.trace_doubling`, `Infl`, `theta`,
`nLinks` and the computation of `smallBox_of_infl`; `RH.TransferOperator.cyclic`, `iter`, `comp`, `cyclic_eq_iter`,
`RH.YmChainJoins.iter_add`; in two dimensions `RH.FixedBox.ker2`, `dec2`, `join2`, `two_steps`, `integral_join2`; for the flow
`RH.WeakCoupling.mkStep`, `renorm`, `blockSteps`, `entered_blockSteps`, `infl_floor`.

**The defect of a weighted box.** `defW ω n = 1 − Tr T^{2L₀}/(Tr T^{L₀})²` on the slice of side `2L₀`, `L₀ = n + 1`, for any
plaquette weight `ω`; for Wilson's weight it is `boxDefect N β (n + 1)` (`defW_wilson`). A flat weight's box is as pure as
wanted: `defW ω n ≤ κ (n + 1)³/s^{n+1}` when `τ (s + 1/s + 12) < 1` (`defW_le_of_infl`).

**The step and the chain.** `PurityStep ω ω' C n₀`: `defW ω (2m + 1) ≤ C · defW ω' m` for `m ≥ n₀`. `K` steps multiply the
constants (`defW_chain`), and from Wilson's weight at `β` to a weight with `14τ < 1` the chain gives `SmallBox N β`
(`smallBox_of_purityChain`): the coarse box is enlarged until its defect beats the product of the constants, and the fine box
is `2^K` times as large. The constants may depend on `β`. On the Migdal–Kadanoff flow the hypothesis is `MKPurity hβ`, and
`uniformGap_of_mkPurity` gives `UniformGap 2 β` when `blockSteps hβ ≥ 1`.

**Two dimensions.** Two steps of `ω` on the side `2m` have the trace of one step of `dec2 ω` on the side `m` (`trace2D`, from
`two_steps` by the new `cyclic_double` and `cyclic_pull`), so the defect of `ω` at the box `2p` is that of `dec2 ω` at the box
`p` (`purityStep2D`): the step holds with `C = 1`.

**What it teaches.** The purity form asks something different from `OneStepAbove`. The ratio form loses a factor `1 − η` per
step and needs the product bounded below uniformly in `β`; the purity form allows any finite prefactor at each step, depending
on `β`, and asks only that the box's decay exponent survive the step: with the fine defect falling like `e^{−2m_f ℓ}` and the
coarse like `e^{−m_c ℓ}`, a constant exists for all large `ℓ` exactly when `m_c ≤ 2m_f`, that is when blocking does not raise
the mass in physical units (my arithmetic, not a Lean statement). In two dimensions blocking is exact and the step is an
identity. Tom's reading, carried and not proved: "the boxes are the horizons which are the billiard tables": the boxes of the
chain double at each step, `up K n + 1 = 2^K (n + 1)`, and each is read as the horizon of the next. His "minimum quanta needed
for the flip": in the tree, the heat of a state is at least the gap times the probability that it has flipped
(`RH.GravityLaw.RootIILimit.gap_flip_le_heat`, Root II's wave system), and on the lattice that probability is, up to the
factor 2 of §53, the box defect; the two are not joined, and the identification of the quantum with `ħ` is his reading.

**Triviality.** `defW_chain` is an induction and `smallBox_of_purityChain` the bound of `trace_doubling` carried along it; all
the content about the 4D lattice at weak coupling is `PurityStep`, which is not proved. `purityStep2D` is an identity because
`two_steps` is. Not here: `MKPurity` in four dimensions (step 3: its comparison with `OneStepAbove`; step 4: a bound on `C` at
weak coupling), and the invariance of `defW` under the renormalisation of a weight.

## 56. The defect as a Wick angle, the climb by gluing, and a quark's pair as a sum of squares, 2026-12-27

Tom: "so what if we just keep going like the scritpt says 32 and cycle up where is the mass gap comming from", "with this gluing doubling and if we assume plank little blackhole", "like eventually we need to get to
a pion quark", "the defect grows", "and it will correspond to the wick rotation angle off", "and the base state of the grassmaninan, to e8 roots lissi", "and there you go exactly". Lean:
`Vendor/Whole/Dec27/DefectClimb/{Climb, QuarkPair}.lean`, `RH.DefectClimb` and `RH.QuarkPair`, 36 theorems with `#print axioms`, standard.

**What was there, under other names.** `touch` on the rungs, 0 at the bottom (`touch_two`) and `m = r₊ − r₋` of them out for light at rung `2m + 2` (`photon_touches_eq_gap`); `ergo_touch`, `a cosh y = M`; the Wick angle of
a step (`WickAngle.tan_wickAngle`); `rotEnergy` and `wickEnergy`; the doubling map and its bounded set (`DoublingJulia`); `long_range_decay`; `OneStepAbove`. For quarks nothing: the thesis's `WilsonDiracSkeleton` counts
components, and the tree's Dirac matrices were for the free and the curved electron.

**The joins.**
- *Defect, touch and Wick angle are one number.* `r₊ − r₋ = 2a sinh off = 2a tan (wickAngle q)`, `M = a cosh off`, `off` the touch (`defect_eq`, `mass_eq`, `rung_hole`, `defect_wickAngle`). One polynomial
  `r² − 2a cos θ r + a²` has matter on the circle at real `θ` and the horizons at `θ = i · off` (`wick_roots`, `turning`, `horizons_wick`). The gap of a step is `4(M − a)` (`gap_defect`).
- *Gluing.* `2M/a ↦ (2M/a)² − 2`, `DoublingJulia`'s map, doubles the angle (`climb`); the extremal hole is the one that stays (`stays_iff`), any other passes every size (`climb_escapes`). Over a block of `2^n` gluings matter falls behind
  light by `e^{−2^n off}` (`matter_block`): the block's mass is the angle after the climb.
- *The glue field.* `OneStepAbove`, read in the angle: the fine lattice has at least the share `κ` of what the hole's climb gives (`glue_climb`). Hypothesis named, not proved; §55 gives its purity form.
- *Base state to `E₈` to Lisi.* The bottom rung has defect 0, rung 8 has 3, and light on `E₈` sits three touches out (`e8_three_out`). One of the four planes of a step out of `E₈` is the extremal hole (`e8_holds_base`). The
  glued seed carries Lisi's triality as the column shift of its halves, with the roots `48 + 3 · 64` (`seed_to_lisi`).
- *A quark on the tree's links.* `dirac m r U` on `LatticeConfig N L`; its matrices are the tree's after the Wick rotation (`eg`). `γ₅Dγ₅ = D†` (`dirac_mirror`) makes the way back the mirror of the way there, so the `γ₅` pair's signal is
  `Σ|S|²` (`pion_sum_of_squares`), the largest of all unitary spin pairs at every configuration and after every average (`pion_dominates_average`). `m > 0` gives the propagator with nothing assumed (`dirac_invertible`). The signal summed
  over the lattice is the condensate over the quark's mass (`pion_sum_rule`), so a light quark makes a strong pair signal.

**Triviality.** `horizons_exp` is a quadratic with product `a²`, `climb` is `cosh 2x = 2cosh²x − 1`, `glue_climb` is `blockRateAbove_of_oneStep` in another variable. `dirac_mirror` holds for any matrices in place of the links. The quark part is
classical lattice field theory (Weingarten 1983), new to the tree and proved for its own objects with no hypothesis.

**Not joined.** What sets the first angle: from the Planck length to a pion is 66 doublings, a first angle near `10⁻²⁰` (my arithmetic, not Lean). The condensate's lower bound (broken chiral symmetry) and the decay of the pair's signal, so no
mass of a pion. The hole's three moving planes and Lisi's three classes, which are only counted.

## 57. The F series of every Dirichlet character; every block of the Artin operator is Alpöge's Artin `L`, 2026-12-27

Tom: "why not join it" (on §54's "not joined": odd characters, non-abelian blocks), "we have apoge artin as well". Lean:
`Vendor/Whole/Dec27/SyntheticRR/DirichletOdd.lean` (12 theorems, 9 with `#print axioms`) and `ArtinAlpoge.lean` (10, 7),
`RH.SyntheticRR.DirichletF` and `RH.SyntheticRR.ArtinAlpoge`, standard axioms.

**Used by name.** Mathlib: `hurwitzOddFEPair`, `isStrong_hurwitzOddFEPair`, `IsStrongFEPair.hasMellin`,
`ZMod.completedLFunction_def_odd`, `oddKernel_neg`, `evenKernel_neg`, `LFunction_eq_completed_div_gammaFactor`,
`Odd.gammaFactor_def`. OpenAI (`BSD/LocalGlobal.lean`, public): `FPlace.map_inertia`, `quotient_arithFrob_spec`,
`isArithFrobAt_iff`, `FPlace.below_over`, `asIdeal_below`, `GalAbs.quotient_apply`, `Places.canonical`; `BSDSpec.Artin.headline`,
`Factors.euler`, `Formula.multiplicity`, `BSDSpec.SAC.result`. Alpöge: `IsEulerFactor`, `inertiaInvariants`, `IsFrobeniusAt`,
`RH.AlpogePortTargets.artinERH`. §51 and §54: `Fchi`, `thetaChi`, `mellin_eq_connes`, `zerosChi`, `chiBlock`,
`chiBlock_eq_chi_operator_sac`, `prolonged`, `prolonged_inertia`, `reindex_gGen`, `isPreconnected_re_pos`; `ArtinHP`'s
`artinIdx`, `model_d_pos`.

**Odd characters.** Mathlib's odd Hurwitz pair `(oddKernel a, sinKernel a)` has weight `3/2` and no terms at `0` or `∞`, so
it is strong and `Λ = mellin f` at every point. With `θ'_χ = Σ_j χ(j) oddKernel(j/N) = (1/N) Σ_n χ(n) n e^{−πn²x/N²}`,
`Λ(s, χ) = N^{−s} mellin θ'_χ((s + 1)/2)/2` (`completedLFunction_eq_mellin_odd`), and `t = e^{2y}` gives
`Λ(s, χ) = N^{−s} ∫ e^{3t/2} θ'_χ(e^{2t}) e^{(s−½)t} dt` (`completedLFunction_eq_integral_odd`): the even transform, the extra
`e^t` being the weight `n`. The even kernel is even in `a` and the odd kernel odd, so each sums to `0` against a character
of the other parity (`thetaChi_odd`, `thetaChiOdd_even`), and `Fser χ = Fchi χ + FchiOdd χ` works for every `χ ≠ 1` mod
`N > 1` with no parity in the statement (`completedLFunction_eq_integral_Fser`). Mathlib's `gammaFactor` (`Γℝ(s)` or
`Γℝ(s + 1)`) is nonzero right of `0`, so `L(χ, ½ + it) = 0 ⟺ F̂_χ(t) = 0` (`zero_iff_FhatSer`), the eigenvalues of χ's
operator are those `t` (`eigenvalue_iff_FhatSer`), and so are those of the χ-block of OpenAI's Artin operator of `ℚ(ζ_N)`
(`chiBlock_F_series_all_sac`).

**The Euler factors of any `ρ`.** For `K/ℚ` Galois, `ρ` of `Gal(K/ℚ)` and `j : K → ℚ̄`, OpenAI's `Factors.euler` at their
canonical prolongation gives `det(1 − p^{−s} F | W)^{−1}`, `W` the invariants of the inertia group `v.inertia ⊆ Gal(ℚ̄/ℚ)` and
`F = ρ(arithFrob|_K)`. The restriction in `inflate` is OpenAI's `GalAbs.quotient` (`restrictNormal_eq_quotient`; `jb` is `j`
with the `AlgebraicClosure.instAlgebra` structure their file uses, the same ring map). `FPlace.map_inertia` says `v.inertia`
maps **onto** the inertia group of the prime `Q = (v.over j).asIdeal` in `Gal(K/ℚ)`, so `W` is Alpöge's
`inertiaInvariants ρ Q`; `quotient_arithFrob_spec` says the restricted Frobenius is an arithmetic Frobenius at `Q`, which is
Alpöge's `IsFrobeniusAt` once `q = Nat.card (𝓞 ℚ ⧸ v)`. So every SAC Euler factor is an Alpöge Euler factor (`euler_alpoge`).

**The order.** Alpöge's `artinERH` on those factors gives an entire `f`, every zero right of `0` on the line, with
`∏_v P_v(p^{−s})^{−1} = f(s)/(s − 1)^m` on `Re s > 1`; that product is OpenAI's `L_D`. OpenAI's `ξ` is entire with
`ξ = (s(s − 1))^a Γ_D L_D` there, so `ξ(s)(s − 1)^m = (s(s − 1))^a Γ_D(s) f(s)` on `Re s > 0` by the identity theorem. In the
strip `(s − 1)^m`, `s(s − 1)` and `Γ_D` are nonzero: **`Artin.order ρ s = ord_s f` for every `ρ`** (`order_eq_alpoge`).

**Every block.** For an irreducible `ψ` realised by `ρ`, `mult ψ = Artin.order ρ` (`mult_eq_order`). The `ψ`-block
`{x : artinIdx M // character = ψ}` is in bijection with (zeros of `f` in the strip) `× Fin d × Fin d`, `d = (M ψ).d = ψ(1)`,
ordinates kept (`psiBlock_equiv`); relabelling is a unitary intertwining the generators, and the eigenvalues are the `t` with
`f(½ + it) = 0` (`psiBlock_eq_alpoge_sac`, outright from OpenAI's proof).

**What it teaches.** OpenAI's Hilbert–Pólya operator of `K` decomposes exactly as the regular representation does: each
irreducible `ψ` appears `ψ(1)²` times, each copy the operator over the zeros of Alpöge's `L(ρ_ψ, s)`. The two Artin theories,
OpenAI's at the absolute values of `ℚ̄` and Alpöge's at the primes of `𝓞 K`, meet through one fact in OpenAI's own code:
inertia upstairs maps onto inertia downstairs. For a Dirichlet character, both parities have one F series, the odd one with
weight `n` in its theta series and an extra `e^t` in its kernel.

**Triviality.** `order_eq_alpoge` compares OpenAI's `epsilon` order over their Euler factors with the analytic order of an
`f` from Alpöge's ERH proof; the Euler factors are matched at every prime through the inertia surjectivity. The `P` are built
from OpenAI's factors but certified as Alpöge `IsEulerFactor`s, and `f` is his. `psiBlock_equiv` uses the order theorem at
every zero; `reindex_gGen` is a relabelling. `Fser`'s two terms are not both nonzero for any `χ`.

## 58. BW₃₂ is the tree's rootless lattice, and its 5-qubit Clifford symmetry, 2026-12-27

Tom: "do some reaserach on the" (a note on `Aut(BW₃₂)` and `Aut(Q₃₂)`), "I feel our lean work is light on the 32d but its special
potentially the max it holomonys too before restarting the fractal", "make sure to pull literature", "why are we running pari", "it's
known", "so why not prove it lean without certs", "so do that". Lean: `Vendor/Whole/Dec27/BW32Clifford/{Cube, KochVenkov,
ConstructionD, Hadamard, Seam}.lean`, `RH.BW32Clifford`, 103 theorems, 11 with `#print axioms`, standard.

**What was there.** `RH.RootlessRungs.glueL`, `L32rm`, `L32qr`, `rootless32_rm` (Koch–Venkov's `Λ(C)` for `RM(2, 5)` and `QR(31)`);
`RH.RootlessCount.shell_ncard` (146880 in three shells); `RH.ThetaEveryRank.rootless32`, `rootless_theta` (`Θ_BW`);
`RH.HoleToLine.bwLock_on_line` (the 3617 lock on the line); `RH.CodeDescent.RMc`, `rm_dual`, `rm_middle_doublyEven`, `plotkin`; the
four-copy lattice `RH.InversionPath.four_e8_lattice`, with a quick test (`plans_2026-12-24/inversion_path/scratch/four_fold.py`) that it
is `RM(1, 5) + 2RM(3, 5) + 4ℤ³²` on the cell `2⁵` (`x = p + 8i`). Open in the record: "naming the plaquette tower as Barnes–Wall", "a
definition of the Barnes–Wall lattice in the tree to compare with". Nothing on the Clifford group or the qubits.

**The joins.**
- *Construction D is `L32rm`.* `J_bwD`: `J_k(bwD) = L32rm` for every `k`, `J_k = X_{e_k} + Z_{e_k} = √2 h_k`. Forward: `J_k(lift a + 2e)`
  splits by whether the affine word `a` involves `x_k` (the derivative of `a` is a constant); backward (`J_split`): for `y mod 2 = c ∈
  RM(2, 5)` and `4 ∣ Σ y`, `J_k y = lift (∂_k c) + 2e` with `e mod 2 ⊥ RM(1, 5)`, using `c (x + e_k) c(x) = c + c ∂c`, `RM(2) ⊥ RM(1)`,
  `RM(2) ⊥ RM(2)` and the derivative of an affine word being constant; the leftover `b_ℓ Σ f` vanishes because `RM(2, 5)` is doubly even.
- *The parabolic Clifford group on every `Λ(C)`.* `glueL_perm`, `glueL_sign`: `Aut(C) ⋉ C` acts by signed permutations. At `RM(2, 5)` it is
  Nebe–Rains–Sloane's generators (1) and (2): `diag_mem` (all `q ∈ RM(2, 5)`), `agl_mem` (`RMc_comp_aff`: affine substitution keeps the
  degree), the Pauli group with its rule and `pauli_faithful`.
- *The Hadamard from the join at two qubits.* `hh (J₁ d) = J₀ d`, so `h ⊗ h` maps `J₁(bwD) = L32rm` onto `J₀(bwD) = L32rm` (`hh_mem`):
  the one generator outside the parabolic subgroup needs nothing but Construction D read through two different qubits.
- *The flag.* `J_comm`: the `J_k` commute; with `L32rm = J_k(bwD)` for each `k` this gives `J_k(L32rm) = J₀(L32rm)` (`flag_eq`), a canonical
  `√2·BW₃₂` fixed by the Pauli group (`J_k X_k = Z_k J_k`) and by `h ⊗ h` (it commutes with `J₂`), proper (`ones_not_flag`).

**Not here.** `|Aut(BW₃₂)| = 2³¹·3⁵·5²·7·17·31` and `Aut = 2₊^{1+10}.Ω⁺(10, 2)` are cited (catalogue `KV32RM`, Nebe–Rains–Sloane), not
proved; the transitivity on the 146880 was checked in GAP from these generators, not in Lean. `four E8 A = bwD` in Lean (it would name the
plaquette tower Barnes–Wall at rank 32; the quick test says it holds with `x = p + 8i`). `L32qr ≇ L32rm` (catalogue: `Λ(QR)`,
`|Aut| = 2²¹·3·5·31`). Quebbemann's `Q₃₂` (2-modular, minimum 6, `|Aut| = 207360`, not solvable: an `A₆` factor) is not in the tree.

## 59. The big table and the small table: one box before and after a blocking step, 2026-12-27

Tom: "so prove it isn't the big billard table adn the small table the same thing", "that has to be a minium tempature to
create mass", "otherwise its just heat", "shoul dbe where the IR/UV divergence is". Step 3 of the plan of §53 (the purity
form against `OneStepAbove`). `Dec27/SameTable/SameTable.lean`, `RH.SameTable`, 31 theorems, 15 with `#print axioms`,
standard axioms, built under memguard (8817 jobs).

**Used by name.** `RH.WeakCoupling.decimation` (the bond-moved doubled lattice is the lattice of half the side with the weight
`mkStep ω`, exactly), `bondMove_le`, `partW`, `prodW`, `partW_relabel`, `partW_one_wilson`, `Dbl`, `dstep`, `move`, `mkStep`,
`mkIter`, `mk_reaches`, `Near`, `e₀`; `RH.OneBox.boxSh`, `boxZ`, `boxDefect`, `SmallBox`, `uniformGap_of_smallBox`;
`RH.FixedBox.fineE2`, `fine2_step`; `RH.BoxPurity.defW_wilson` (§55).

**The same table.** `boxW ω t a b c` is the box partition function with any plaquette weight, `defB` its defect; for Wilson's
weight they are `boxZ` and `boxDefect`. The box `2t × 2a × 2b × 2c` is the box `t × a × b × c` with every link cut in two
(`fineBox`, `fineBox_step`, `fine_eq`). After bond moving the big box with `ω` is the small box with `mkStep ω`, partition
function and defect (`moved_eq`, `movedDef_eq`): in four dimensions, for every weight, the big table is the small table
once the bonds are moved. Before moving the big box's partition function is at most the small box's (`big_le_small`).

**The heat.** `loss = log Z_small − log Z_big ≥ 0`, the free energy bond moving gives up on a box. `fine_defect`:
`1 − defB ω (2L₀) = e^{−(loss(2L₀) − 2 loss(L₀))}(1 − defB (mkStep ω) L₀)`, the losses taken on the boxes of periods `2L₀` and
`L₀` and side `2L₀`. The two tables have the same defect exactly when the loss is additive in the period (`sameTable_iff`), and
the big one is no more impure exactly when `loss(2L₀) ≤ 2 loss(L₀)` (`purer_iff`). Heat extensive in time cancels from the
defect; only the part that is not changes how condensed the box is.

**The chain, with its end proved.** A weight within the factor `1 − ε` of the constant has `defB ω L₀ ≤ 6(2L₀)⁴ε`
(`defB_le_of_near`); at `L₀ = 2` and `ε = e₀` that is `1536/131072 < 1/80`. The flow from Wilson's weight reaches such a
weight (`exists_entry`, from `mk_reaches`). So (`condenses_at_entry`, `smallBox_of_purer`, `uniformGap_of_purer`,
`uniformGap_of_heat`): if the flow is within `e₀` of the constant after `K` steps and at each of them `Purer` holds at the box
`2^{K−1−i} · 2`, then the box of side `2^{K+1}` of Wilson's `SU(2)` theory has defect `< 1/80`, `SmallBox 2 β`, and the uniform
gap at `β`.

**What was there, in ym_gap** (read after the module was written). `YangMills.CompressionDoor.CompressionAt`
(`P_β(2n) ≤ P_{Rβ}(n)`, open) is `Purer` for a map of couplings, `compression_iterate` is `chain`, and
`YangMills.BondMoving.D_add_vol` is the cancellation of additive heat in `sameTable_iff`. `D_le_of_sandwich` and
`D_sandwich_sharp` (with `wilson_slack`) prove that two-sided bond-moving bounds leave a slack equal to the volume: `Purer`
holds only if the free energy lost per site agrees on the boxes `n⁴` and `n³ × 2n` to `O(n⁻⁴)`, an exponentially small
finite-size correction, which is the gap itself. ym_gap reads this as the gap Ito and Seiler found in Tomboulis's 2007
interpolation, whose parameter depends on the box. So `Purer` is not proved by bond moving, and §59's step 4 (a bound on the
heat of bond moving) is the step `D_sandwich_sharp` rules out for bounds of that shape. What is new here against ym_gap: the
Migdal–Kadanoff weight in place of a coupling map, so moving gives equality (`moved_eq`), and the descent proved at each `β`,
where `DescentAt` (uniform in the physical scale) is open.

**Against `OneStepAbove` (step 3).** `OneStepAbove β₀` compares spectral ratios at every large side, with losses `1 − η`
bounded below in product uniformly in `β`, and gives the gap at all `β ≥ β₀` together; asked past the entry it is false
where the theory has a finite mass (`not_oneStepAll_of_finiteMass`). The hypothesis here is, at one `β`, `K` inequalities, each
between four finite-dimensional integrals at boxes fixed by `K`, with constant `1`, stopping at the entry by construction, and
with the end of the chain proved rather than assumed (§55's `MKPurity` assumed nothing about the end but needed the defect of a
renormalised weight; here no renormalisation enters). Neither statement implies the other in Lean.

**What it teaches.** Tom's identification is exact where the tree's blocking is exact: the big table, its bonds moved, is the
small table. The whole content of the 4D gap at weak coupling is then how the heat of bond moving scales with the period of the
box: additive, and the box at the bottom of the chain has the defect of the flat box at the top. The box that condenses is the
one at the temperature `1/2^{K+1}`, `K` the number of steps the flow takes from the ultraviolet, where the weight is far from
constant, to the infrared, where it is flat. Tom's reading, carried and not proved: that this crossover is the threshold, below
which a box carries mass and above which it is only heat. `RH.YmChainJoins.blocked_length_unbounded` limits the reading: `2^K` Migdal–Kadanoff steps outgrow every physical length along a
running family, so `1/2^{K+1}` is a temperature of the lattice theory at each `β`, not of the continuum limit (as
`RH.DefectClimb.FirstAngle` records for the same `K`). The Lean gives one direction: a box at that temperature condenses;
hotter boxes are not covered, and a fixed box fails at weak coupling (`RH.YmChainJoins.fixed_box_fails`).

**Triviality.** `fine_defect` and `purer_iff` are algebra with logarithms: they restate the inequality of defects as one of
losses and add no content. `moved_eq` is `decimation` read on the box; the new work is `fineBox`. `defB_le_of_near` and the
chain are short. All the content about weak coupling is `Purer` at the `K` steps, which is not proved. Not here: `Purer` at
weak coupling (step 4: a bound on it), and the boxes of `SU(N)`, `N > 2`, where the tree has no Migdal–Kadanoff step.

## 60. The first angle as a temperature and as the ratio of the two ends; the flux of a box, codes and words, 2026-12-27

Tom: "shouldn;t it be the strong and weak coupling the mnium tempertuate maybe the IR/UV difference", "Prove the angle, hole temperature and floor_iff_two_pow join; OneStepAbove stays a hypothesis", "shouldn the codes
and word contraction be here". `Vendor/Whole/Dec27/DefectClimb/{FirstAngle, CodeWords}.lean`, `RH.DefectClimb`, 52 theorems with `#print axioms`, standard axioms. It continues §56, whose open point was what sets the first angle.

**What was there, under other names.** The rungs' temperature with its two partners (`HawkingRungs.kap_dual`, `ads_pair`, `ads_min`); `FixedBox.floor_iff_two_pow`; `blocked_uniformGapW`. For the codes: `DoublingChain`, the rungs `2^m` as holes, and
`walsh_walsh`; `ToricCode.sq_le_weight` and `planeFlux_term_bridge`, the lattice code's distance `L²` and the weight `(a/M)^{L²}` of its lightest word. For the flux: `hole_of_weights`, `FluxBox`, `Spectral.double`, `fluxFrac_two_ge`. For the
words: `RapidityPause.steady_contracts`, on ym_gap's step `4q/(q + 1)² = sech²`.

**The joins.**
- *Angle and temperature.* `2a κ₊ = tanh x · e^{−x}` (`temperature_eq`), between `x e^{−3x}` and `x` (`temperature_between`): for a small hole the angle is the temperature. The hottest hole at a fixed spin has `r₊/r₋ = φ³`
  (`hottest_golden`).
- *Angle and scale.* `c/2^K`, `K = blockSteps`, reaches `c` after `K` gluings (`climb_to_strong`). With the mass at the strong end between two constants, the floor under Wilson's mass is a first angle, and is a temperature
  (`floor_iff_first_angle`, `floor_iff_temperature`). From `OneStepAbove` alone the transfer operator has the floor with a `c` for each `β` (`ratio_of_oneStep`).
- *Code and angle.* A bit adds between `½ log 2` and `½ log 3` (`bit_adds`); a word twice as long, `D ↦ D²`, doubles the angle up to `1/(D − 1)` (`word_doubles`). So a gluing doubles the length of the word. The code's transform takes the
  weight `r₋/r₊` for each 1 to `tanh (off)`, the defect over `2M` (`walsh_weight`, `horizon_dual`), and the temperature squared is the first times the second squared (`temperature_code`).
- *Flux and angle.* A box `Z` with the flux sector `F` has the horizons `Z − F` and `F`. The sector is at most squared when the period doubles and the purity keeps `Z`, so the angle at least doubles, less `½ log 1/(1 − v)` (`flux_doubles`,
  `flux_climb`). The defect of the box bounds the contraction, `sech² (off) ≤ 2v` (`contraction_le_purity`). At weak coupling a box of fixed side has an angle below 1 (`weak_box_angle`), a box with defect `≤ 1/16` at least `3/2`
  (`pure_box_angle`), and from there `2^n` (`pure_box_climbs`, `pure_box_ratio`).
- *Word and block.* From the first angle the loss of a word contracts over the block by `sech² c`, one factor for every `β` (`block_contracts`). The product of the factors of its `2^K` single steps is at least `e^{−c²/2^K}` and tends to 1
  (`steps_lose`, `steps_tendsto`).

**What it teaches.** The gauge theory's flux does what the hole does, and this part needs no `OneStepAbove`: it needs one box whose angle has passed 1. A single step contracts by `x²` and there are `c/x` of them, so a product of single
steps gives nothing at weak coupling; the contraction is made by the gluing. ym_gap's `WordLossContraction` has therefore to be asked over a block that grows with `β`, as `SmallBox` is.

**Triviality.** `floor_iff_first_angle` is `floor_iff_two_pow` renamed, and `floor_iff_temperature` adds `temperature_between`. `weak_box_angle` and `flux_area` are `fluxFrac_two_ge` and `flux_slab_of_boxDefect` read in the angle. `walsh_weight` is
MacWilliams's identity for the whole space. New are the recursion of the flux's angle with its start, and the two statements on the word side by side.

**Not joined.** The way from an angle below 1 to `3/2` as the side grows at fixed large `β`, which is link 5 (`SmallBox`). The states without flux, which need their own bound (`boxDefect_le`). `WordLossContraction`, which is open. The block is a
Migdal–Kadanoff length and not a physical one (`blocked_length_unbounded`), so the first angle is a floor of the lattice theory at each `β`. The horizons `7 : 1` of `weak_box_angle` are those of rung 8, one number met twice with no map.


## 61. The Frobenius equation of the rank-32 genus on every eigen-system theta sees, 2026-12-27

Tom: "so does this go to langlands", "Hecke/Arthur node. Build the rank-32 Frobenius equation from Kneser neighbours; Siegel side left
for later". Lean: `Vendor/Whole/Dec27/Rank32Node/ThetaNode.lean`, `RH.Rank32Node`, 22 theorems, standard axioms.

**What was there.** `RH.GluedGenus.GlobalHolonomy`, `IsHeckeEigen`, `heckeAt`, `BalancedAt`, `HasGaloisRep`; the uniform node
`RH.ArthurSeries.globalHolonomy_of_arthurBlocks` and the block lemma `RH.GaloisBlocks` (`repAt_kron`, `repAt_sum`, `repAt_diagCyc`,
`repAt_reindex`, `repAt_congr`); `RH.RungSeries.photon32_blocks`; `RH.ShtukaFamily.photonCount` (the number of isotropic lines,
`photonCount_isotropic`); `RH.SixteenEuler.f16_coeff_mul`, `f16_coeff_sq`; `RH.Rank24Ladder.bw_coeff_prime`; `RH.LadderRing`'s
`Δ = (E₄³ − E₆²)/1728`; `RH.EichlerRelation` (Eichler's identity vector by vector); `RH.ShtukaMassLaw.shtuka32_breaks_law` and
`nebeVenkovT2`; today's BW₃₂ (`RH.BW32Clifford`).

**The joins.**
- *Theta of an eigen-system.* With reciprocity and Eichler's relation in degree one, `λ_p Θ(f)(m) = ([30]_p − 1)Θ(f)(m) + Θ(f)(mp²)`
  for odd `p ∤ m` (`eichler_eigen`). With `θᵢ = E₁₆ + βᵢ E₄Δ` and the multiplicativity of `σ₁₅` and `a₁₆`, the coefficients 1 and 2
  separate the two parts (`visible_eig`): the photon `[31] ⊕ [1]` or `Sym² Δ₁₅ ⊕ [29]`.
- *Their representations.* The photon's is the tree's. `Sym² Δ₁₅ ⊕ [29]` is `ρ ⊗ ρ` plus `p¹ … p²⁹` without `p¹⁵`, dimension 32, from
  Deligne's `ρ` for `E₄Δ` (`sym_rep`). So the Frobenius equation holds on every visible eigen-system (`rank32_visible_holonomy`), and
  `GlobalHolonomy` at rank 32 is `InvisibleHolonomy`, the Siegel side (`globalHolonomy_rank32`).
- *BW₃₂ counts the gap.* `photonEig − symEig = (1 + p¹⁵ − a₁₆)(1 + p¹⁵ + a₁₆)` and `1 + p¹⁵ − a₁₆(p) = (3617/16320) r_BW(p)` (`bw32_counts_gap`).
  At rank 24 the same pair is `8390655, 4192830` at 2 with gap `3⁵·5²·691` (`ShtukaConnected`): the shape is the same with `691` for
  `3617`.

**Not here.** Eichler's relation at rank 32 is a named hypothesis (`EichlerOne G 16`; proved at rank 8 as a check; its proof would
sum `RH.EichlerRelation`'s vector identity over the isotropic lines). Deligne's representation for `E₄Δ` is cited. No genus of rank 32
is built (more than 10⁹ classes); that BW₃₂'s theta has an `E₄Δ` part shows the cusp line is hit by `Θ`, but the eigenvector with
`cF ≠ 0` needs the simultaneous diagonalisation of the Kneser operators, not done. The Siegel side (`InvisibleHolonomy`) is open.

## 62. Small box and big box in the angle of the flux; a closed path of the billiard is a hole, 2026-12-27

Tom: "look at our billards work", "I want the math lean to fix and are we gettin gthe mas gap", "small box big box". `Vendor/Whole/Dec27/DefectClimb/{TwistHeat, ClosedPaths}.lean`, `RH.DefectClimb`, 35 theorems with
`#print axioms`, standard axioms. It continues §59 (the same step for the purity of the box) and §60.

**What was there, under other names.** `SignedBlock.decimation_sign` and `SignedTorus.torusS_le_mkStep`: a plane of signs goes through the block step to a plane of signs, exactly on the moved lattice and as an upper bound on the true one.
`BlockedArea.blocked_flux_area`: the blocked theory confines the flux at every coupling. `TorusJoins.hole_orbit`, `hole_trace_term`, `not_primitive_three`: the hole of a prime is a closed orbit of the table with its own term in the trace formula.
`Evolution.heckeWave_im`: the least energy of a wave. `SignedTorus.lean` had said "two upper bounds do not bound a ratio"; this section writes down what is between them.

**The joins.**
- *The flux under a step.* `twist = W/Z` is `tanh` of the flux's angle (`twist_is_angle`). The big box's twist is the small box's times `e^{−excess}` (`twist_step`), `excess` the heat given up with the signs less the heat without. So the
  big box is as far along as the small one exactly when the heat does not see the twist (`big_ge_small_iff`). Over the steps the excesses add (`twist_chain`).
- *The two ends.* The small end is as close to 1 as one likes at every `β ≥ 0` (`small_box_twist`). So the angle passes 1 on the big box if the excesses add up to at most `¼` (`flux_passes_of_heat`, `flux_ratio_of_heat`).
- *A closed path is a hole.* In the trace formula of the waves a closed path of length `ℓ` weighs its length over `2 sinh (ℓ/2)` or `2 cosh (ℓ/2)`, by its sign: the defect, or twice the mass, of the hole of spin 1 and angle `ℓ/2`
  (`path_hole`, `path_weight`). For the hole of a prime the mass is Pell's `x` (`prime_path`).
- *Running it twice is a gluing.* `tr A² = (tr A)² − 2` is the doubling map (`path_glued`); the path of the hole of 3 is one gluing of a shorter path, `14 ↦ 194` (`three_is_glued`).
- *The billiard's angle.* The flat wave against the odd ones, with the function used for the flux, has the angle `−½ log Σ e^{−t(¼ + r²)}`; it at least doubles with the time and passes every number, with no hypothesis (`table_angle`,
  `table_passes`).

**What it teaches.** One function of a vacuum and a sector above it, in two theories. For the billiard it passes 1 because the table does not grow: its width fixes the least energy, `4π²`, once. For the gauge theory the box has to grow as the coupling
weakens, and what decides is whether blocking treats the box with a twist as it treats the box without.

**Triviality.** `twist_step`, `twist_chain`, `passes_iff` are algebra, and `excess_is_flux_energy` says what they come to: the sum of the excesses is the free energy of the flux on the big box. So the condition of `flux_passes_of_heat` is not
weaker than its conclusion; it spreads it over the steps. What is not algebra is `small_box_twist` (`blocked_flux_area`) and the sign `excess_ge`. `path_weight` is `wtT` in `sinh` and `cosh`.

**Not joined.** A bound from above on the excesses at weak coupling. The states without flux. The gap itself follows from the stronger condition of §59, heat additive in the period. No map between the billiard and the gauge theory: they share a
function, and no theorem is carried from one to the other.

## 63. The flux at weak coupling: one step of time contracts it by the area across it, 2026-12-27

Tom: "now bound the excess at weak coupling in lean". `Vendor/Whole/Dec27/DefectClimb/WeakExcess.lean`, `RH.DefectClimb`, 18 theorems with `#print axioms`, standard axioms. It continues §62, where the sum of the excesses was shown to be the free energy of
the flux on the big box.

**What was there, under other names.** The flip of a plane of links as a twist of the transfer kernel, with its odd and even kernels and their iterates (`OneBox/Flux.lean`, `iter_ker`; `BoxFlux.lean`, `boxTwist`). `FluxSwap.fluxZ_swap`. At a fixed box the
flux keeps a fixed weight at large `β` (`YmChainJoins.twisted_le`). For the finite volume the tree had a spectral ratio below 1 at every `β` with no rate (`transfer_hasRatio`), and a bound through all states of the slice, with an exponent `β L³`
(`RateGrowing.lean`), which it says is no route.

**The bound.** The odd kernel is `½(K(x, y) − K(x, κy))` and the even one `½(K(x, y) + K(x, κy))`. If the flip leaves at least the share `ρ` of the kernel, the first is at most `(1 − ρ)/(1 + ρ)` of the second, and this passes to every power
(`odd_contract`). The flip changes the links of one plane, `b c` of them, each at a cost of at most `2β`; so `ρ = e^{−2β b c}` and the factor is `tanh (β b c)` (`siteKernel_flip`, `flux_le_tanh`). For every `SU(N)` with a central `z`, `z² = 1`, every `β ≥ 0`
and every box `t × a × b × c`: `fluxZ ≤ tanh (β b c)^t · noFluxZ`. The length `a` of the flux does not enter.

**What it gives.**
- The angle of the flux is at least `½ t e^{−2β b c}` (`flux_angle_ge`), and has passed 1 for `t ≥ 2 e^{2β b c}` (`long_box_passes`).
- On the slab `L × L × ℓ × ℓ` the flux is confined from `L = 2 e^{2β ℓ²}` on, at every coupling and with no hypothesis (`slab_passes`).
- On the cube of side `L`: the energy of the flux, and so the sum of the excesses beyond the small box's own, is at most `2β L²` (`cube_energy_le`, `excess_le`).

**What it does not give.** The bound `¼` that `flux_passes_of_heat` asks for. At a fixed even side that bound is false at every large `β` (`fixed_side_fails`), so the number of steps has to grow with `β` (`steps_must_grow`). On `t × L³` the angle passes 1 at some
time, at the latest at `2 e^{2β L²}`; the flux half of the gap at `β` asks for one `L` at which it has passed by `t = L`. The exponent has to come down from the area to the logarithm of the side. The bound here takes the worst configuration at each step; a
better one has to use the typical one. **Not proved here, and not refuted.** The states without flux need their own bound besides.

**What it teaches.** The flux dies by an area even at the weakest coupling, and its own length does not help it. This is the word contraction of §60 with one factor for every step and every length, at a fixed cross-section.

**Triviality.** `odd_contract` is short; the content is that the cost is an area. `cube_energy_le` alone is what flipping `L²` plaquettes at `2β` each gives. Credit: `contraction_le_purity` of §60 is `RH.VortexJoins.two_fluxFrac_le_boxDefect`
(`Vendor/Whole/Dec25/VortexJoins/FluxSpin.lean`), which the tree had; the docstring of `CodeWords.lean` now says so.

## 64. Eichler's relation in degree one, proved from the lattices, 2026-12-27

Tom: "Prove EichlerOne", "Sum RH.EichlerRelation over isotropic lines mod p; the hypothesis becomes a theorem". Lean:
`Vendor/Whole/Dec27/EichlerProof/` (`QuadricCount.lean` 12 theorems, written by an agent and read here; `NeighbourSum.lean` 36;
`EichlerSum.lean` 13), `RH.EichlerProof`, standard axioms.

**What was there.** `RH.AbsoluteShtuka.KneserData` (the neighbour `L' = M + ℤ·v/p`, `inf_eq`, `even_L'`);
`RH.EichlerRelation.mem_L'_even_iff` (a vector of even norm of `L'` is old or new) and `zsmul_cancel`; `RH.PlaneJoins.diagCount_mul`,
`card_sq_eq`, `quadric_count` (the zeros of a quadric of even rank); `RH.Rank32Node.EichlerOne` as a hypothesis, checked at rank 8
from `240σ₃` (`eichlerOne_rank8`); `RH.E8Hodge.e8_even_vendored`, `e8_unimodular_vendored`, `e8_form_pos`.

**The joins.**
- *The lift* (`exists_lift`, `kneserOf`). A nonzero isotropic `u` of `ℤⁿ/p`, `p` odd, has a lift `v` of a multiple with `(Gv)ᵢ = 1`
  and `vᵀGv ∈ 2p²ℤ`. Subtract a multiple of `p·G⁻¹eᵢ`, then add `p·t·G⁻¹eⱼ` for a `j ≠ i` with `uⱼ ≢ 0`. The result is the tree's
  `KneserData` on `ℤⁿ ⊂ ℚⁿ` with `y = eᵢ`.
- *The neighbour's vectors* (`nbrShell_eq`, `ncard_nbrShell`). The vectors of norm `2m` of `L'` are of two kinds. The old ones are
  the `x` of norm `2m` with `x ⊥ u` mod `p`. The new ones are `1/p` times the `z ∉ pℤⁿ` of norm `2mp²` on the line of `u`. This is
  `mem_L'_even_iff` read on `ℤⁿ ⊂ ℚⁿ`, and the count is the `ncard` of the vectors of the subgroup `L'` itself.
- *The odd quadric* (`QuadricCount`). One more coordinate on `diagCount_mul` gives the odd rank:
  `#{Σ wᵢyᵢ² = c} = q^{2k} + q^k χ((−1)^k c Π wᵢ)`. At `c = 0` the character drops out. So the hyperplane `x^⊥` of an anisotropic `x`
  holds `p^{n−2}` isotropic vectors, whichever type the even quadric has (`card_isotropic_perp`).
- *The double count* (`sum_old`, `card_line`, `sum_new`, `card_shell_split`, `neighbour_sum`). Summed over the nonzero isotropic
  `u`, the count is `(p^{n−2} − 1) r(m) + (p − 1)(r(mp²) − r(m)) = (p − 1)(([n − 2]_p − 1) r(m) + r(mp²))`.
- *The genus* (`Realization`, `eichlerOne_of_realization`). Take a `GluedGenus` whose classes are Gram matrices, whose `θ` are
  their shells, and whose `nbr p j i` counts the lines whose neighbour lies in `i`. It satisfies `EichlerOne Γ (n/2)`.
  `rank32_visible_holonomy_of_lattices` and `globalHolonomy_rank32_of_lattices` are the rank-32 node without the hypothesis.
- *Not empty* (`gram_e8`, `neighbour_sum_e8`). The Cartan matrix of `E₈` is a `Gram`, so the count holds for `E₈` at every odd prime.

**Not here.** No `Realization` of rank 32 is built: the class map and its counts are what an enumeration of the genus gives (more
than 10⁹ classes). Degree one only: `tuple_mem_L'_iff` gives the vector step in every degree, but the count of isotropic lines
orthogonal to a `g`-frame is not done. Deligne's `ρ` and the Siegel side stand as in §61.

**What it teaches.** There are two things to see. First, the `−1` in `[n − 2]_p − 1` is the vectors in `pL`. Of the `r(mp²)`
vectors of norm `2mp²`, the `r(m)` that are `p` times a vector of norm `2m` are not new, and they come off once. Second, the old
count does not see whether the quadric mod `p` is split. In odd rank the sign `χ((−1)^k det)` multiplies `c` and vanishes at `c = 0`.
So the relation has the one shape `[n − 2]_p − 1` at every odd prime and for every genus.

**Triviality.** The hypotheses are met (`gram_e8`). The conclusion goes through the quadric count and the old/new bijection on the
actual subgroup `L'`, so it is not true by construction. `Realization` is the meaning of `GluedGenus`'s fields, stated as
hypotheses; `eichlerOne_of_realization` does not assume the relation.

## 65. Modularity on a Collatz cycle: effective abc bounds the least element, 2026-12-27

Tom: "wait doesn't all my lean even, odd the the cycles solve collatz", "there is nothing on collatz but everything seems to be there to solve it", "modularity". `Vendor/Whole/Dec27/Collatz/{CycleGap, CycleAbc}.lean`, `RH.Collatz`, 12 theorems with `#print axioms`
(`Axioms/CycleAbc.lean`), standard axioms, built under memguard.

**What was there.** No Collatz map anywhere on disk: searched by `collatz`, `syracuse`, `hailstone` and the spellings of
`3n + 1`, over all of it. The tree's cycles are closed paths counted by traces (`RH.IharaKM.trace_W_pow`,
`cycle_expansion`, `Vendor/Nov15/WilsonCycles.lean`); its parity is the Weil matrix against `n ↦ −n`
(`RH.DoorH3.qWeil_neg_neg`); its two clocks are qualitative (`RH.GravityLaw.HoleBilliard.period_div_log_irrational`: a
power of the Pell unit is not a power of `m`; for 2 and 3 that is `2^K ≠ 3^m`). Modularity reaches abc through the Frey
modification and Szpiro (`RH.AbcEffective.frey_szpiro_legs_explicit`) and OpenAI's effective abc with the multiplier
`cutoff δ` (`RH.AbcEffective.explicit_abc`); the radical is `RH.AbcRow.radical_le`, `radical_pow_mul_pow_mul_pow`. No lower
bound for linear forms in logarithms: `Baker` and `linear form` find only Baker–Heegner–Stark and bilinear forms.

**The join.** The map in Terras's form, `T n = n/2` or `(3n + 1)/2`. Along a closed orbit of `K` steps, `m` of them odd,
one step leaves the product of the elements unchanged, so `2^K ∏ xᵢ = ∏_even xᵢ ∏_odd (3xᵢ + 1)`
(`two_pow_mul_prod_cycle`), and a cycle has an odd step and `3^m < 2^K` (`three_pow_lt_two_pow`). From
`(a + 1) ∏ (fᵢ + 1) ≤ |s| ∏ (fᵢ + 1) + (a + 1) ∏ fᵢ` for `a ≤ fᵢ` (`prod_succ_mul_le`), every lower bound `n₀` of the cycle has
`(3n₀ + 1)(2^K − 3^m) ≤ m 2^K` (`cycle_gap`), with equality on `1 → 2 → 1` (`cycle_gap_trivial`). The cycle's triple is
`3^m + (2^K − 3^m) = 2^K`, coprime, with radical at most `6(2^K − 3^m)` (`radical_three_pow_mul_two_pow_le`). Effective abc
on it gives `2^K ≤ cutoff δ · (6(2^K − 3^m))^{1+δ}` (`two_pow_le_cutoff_gap`), and with the gap

  `(3n₀ + 1)^{1+δ} ≤ cutoff δ · (6m)^{1+δ} · (2^K)^δ`   (`cycle_least_le_abc`; at `δ = 1`, `cycle_least_sq_abc`).

**What it gives.** With no abc the least element of a cycle is below `m 2^K` (`cycle_least_le_trivial`). Modularity, by Frey,
Szpiro and abc, brings the exponent of `2^K` down from `1` to `δ/(1 + δ)` for every `δ > 0`: the least element of a cycle is
at most `m · 2^{o(K)}`.

**What it does not give.** It excludes no cycle. That needs a lower bound on the least element in terms of `K`, and the tree
has none; the known one is a machine check of every `n` below a bound, not in Lean, and it only makes a cycle long. For this
triple abc is weaker than linear forms in two logarithms: the radical of `2^K 3^m` is `6`, so abc sees only
`rad(2^K − 3^m) ≤ 2^K − 3^m`, while an irrationality measure for `log 3 / log 2` gives `2^K − 3^m ≥ 3^m K^{−c}` and a least
element polynomial in `K`. Neither is in the tree. Level lowering on the Frey curve of the triple sees only gaps that are
perfect powers, and `MazurRibet` is open here. The cycle equation in its linear form, `n (2^K − 3^m) = S(v)` with `S(v)` the
sum over the odd steps, is not stated; the product form is what the bound uses. Orbits that run off to infinity are not
touched: they close no triple.

**What it teaches.** Modularity prices a Collatz cycle by its gap `2^K − 3^m`, the one number in the cycle not made of 2 and
3. Whether a cycle exists turns on how small a power of 2 minus a power of 3 can be against the height of the cycle. abc
answers that through the radical, the logarithms answer it better, and neither reaches the integers a cycle needs.

**Triviality.** No statement is the same expression twice. The cycle's hypotheses hold on `1 → 2 → 1`, where the gap is an
equality. `cycle_least_le_trivial` is the bound with no abc. The abc bound beats it only once `K` is large, since
`cutoff δ` is the tower of `explicit_abc`.

## 66. OpenAI's `GL_n` Riemann hypothesis: their pole theorem compiled, the rest of the proof in Lean, and the glue of `GeneralGLn`, 2026-12-27

Tom: "the new bsd paper we pulled in did you pull out and check the Riemann for standard and pairwise Rankin–Selberg L-functions of
regular algebraic polarizable cuspidal representations of GL_n over totally real or CM fields", "we don't have this already?", "Port 191
modules at 0364b3e0, compile Pole.goal, write the GL_n join to GeneralGLn". `Vendor/Whole/Dec27/GLnPolarized/`, `RH.GLnPolarized`, 18
theorems with `#print axioms`, standard axioms; OpenAI's cone in `Ports/OpenaiErh` (`intake/raw/plans_2026-12-27/pole_port/`).

**What was there.** The theorem is `th:automorphic` of OpenAI's December 25 paper on BSD for abelian varieties (§6.5), not the December
19 rank paper in intake. Nothing in the tree had it. The tree had the pieces around it: `RH.GeneralGLn` (`Vendor/Whole/Dec18/`), which lists
"zeros on the line for infinite image" as open and takes irreducibility in Burnside's form (`hirr`: the image spans all matrices) as a
hypothesis of `glue_unique`; its `swap_roots_rep`, which is polarization; the prime-sum door `waveZerosOnLine_of_primeSum`
(`Vendor/Whole/Dec24/WavePrimeDoor/`), the same deduction for the waves. OpenAI's Lean had the paper's pole theorem `th:tensor` as
`BSDSpec.Trace.Pole.goal`, not `th:automorphic`. 2,394 of the 2,585 modules of its cone were already in `Ports/OpenaiErh`, almost all from the SAC port; the 191 others
(`BSDSpec.Trace`, `BSD.P7`) are the Frobenius cancellation.

**The proof, as it now stands in Lean.** (a) A realization `V` with integral Frobenius polynomials and roots of size `q^{w/2}`
(OpenAI's `IsPure`) has Euler data with `HasPole`: continuation to `Re s > w/2 + ½` without zeros, pole order the Tate multiplicity
(`Pole.goal`, OpenAI). (b) `V^∨(w)` is pure too (`IsPure.adj`, OpenAI): the dual roots are `q^w/λ = λ̄`. (c) A completion `L` analytic on
the half-plane off the pole is `G u /(s − c)^n` there: the half-plane minus a point is preconnected, and the identity theorem applies
(`isPreconnected_half_diff`, `eqOn_of_hasProd`). (d) With `L(s) = ε(s) Ld(w + 1 − s)`, a zero left of the line would give a zero of `Ld`
right of it (`zeros_on_line`, the paper's `prop:reflection`). So `zeros_on_line_of_pure` and, for `V ⊗ V'`, `rankinSelberg_zeros_on_line`.
(e) For `V^∨(w) ⊗ V` the pole order is `dim End(V^ss)` (`IsPure.hasPole_adj`, OpenAI); if the completed self-product has at most a simple
pole (`meromorphicOrderAt ≥ −1`), that order is at most one (`le_one_of_order`), so `V` is absolutely irreducible (`irred_of_order`).
(f) Burnside (`span_range_eq_top`, from Mathlib's Schur and Jacobson density) and its descent along `ι : ℚ̄_ℓ → ℂ`
(`span_eq_top_of_map`) turn that into `hirr` (`span_range_eq_top_of_order`), so `glue_unique_of_order` and
`euler_factor_determined_of_order` are `GeneralGLn`'s theorems with the hypothesis supplied.

**What stays hypothesis.** The two inputs from the automorphic literature, stated as what they give: that `π` has a pure realization
(BLGGT, Caraiani; this is where "totally real or CM" and "regular algebraic polarizable" enter) and that its completed functions have the
functional equation and the simple pole of `π × π^∨` (JPSS, Cogdell). No Lean has either. Alpöge's `Row0b` (`UpperTheory.GalStar.Row0b`,
noted in `plans_2026-11-20/alpo_formalism/TOPG_AUDIT.md`) states the first over CM fields; its tree is not on disk.

**What it teaches.** The `GL_n` Riemann hypothesis is two facts, one per half of the strip. The right half is free of zeros because the
Frobenius traces are algebraic integers: OpenAI's cancellation is a prime-sum bound, and it bounds the energy by the product formula, which
needs integrality. The left half is the mirror, `s ↦ w + 1 − s`, and the mirror only works because the dual is again integral, which is the
polarization: `swap_roots_rep` pairs `α` with `ψ/α`, and purity makes `ψ/α = ᾱ`. The same pole read at `s = 1` is Schur's lemma, which is
why one theorem gives both the zeros and the irreducibility. The tree's Hecke waves are Maass forms: their eigenvalues are not algebraic,
they have no `ℓ`-adic realization, and the method gives them nothing. `WaveZerosOnLine` (Root I) is open exactly where integrality fails;
its door `WavePrimeSum` asks for the bound OpenAI proves only for integral traces.

**Triviality.** No hypothesis says `L` has no zeros or that `V` is irreducible: those come from OpenAI's `u ≠ 0` and pole order. The
order hypothesis is about the analytic completion, the conclusion about `End(V^ss)`. Not vacuous, by argument (not checked in Lean): the
trivial representation with `L` the completed Riemann zeta function meets every hypothesis of `zeros_on_line_of_pure`.

## 67. The legs of the shtuka on the Artin operator: Grassmann levels, and the trace formula on a χ-block, 2026-12-27

Tom: "and how does this wire to the shtukas amplitudhreudon". Lean: `Vendor/Whole/Dec27/SyntheticRR/ArtinLegs.lean`,
`RH.SyntheticRR.ArtinLegs`, 11 theorems and one equivalence, 10 with `#print axioms` (`Axioms/ArtinLegs.lean`), standard.

**Read first.** The shtuka over `Spec ℤ`: `RH.BsdRank.quotShtuka` (the common quotient mod `pᵏ` as a leg modification,
`∞` a leg, balanced at `c = 1/N`), `FrobeniusModuli.frobShtuka`; OpenAI's `H¹` on it, Frobenius at `q` the flow by `log q`
(`RH.SyntheticRR.h1_echo_graph`: a window glued to its translate by `j log q` weights each zero of `ζ` by the graph number
`T_j(2 cos(γ log q))`). The Grassmannians: `RH.GrassmannLevels` (`trace_compound_eq_esym`, `eulerDet_eq_sum_trace_compound`,
on `GrassmannJoin`/`PluckerRelation` from `AmplituhedronABL`), `RH.GrassmannCluster` (the `Gr(3, 8)` seed is `E₈`, its halves
`D₄`), `TreeCartan` (OpenAI's `χ` of the `E₈`-glued divisor is the determinant of the seed form). The explicit formula for a
character: `RH.FieldWeilLevels.explicit_formula_chi` (real primitive `χ`, root number `1`), instances `χ₋₄`, `χ₋₃`, `χ₅`.

**What a representation puts at a leg.** By `euler_alpoge` (§57) its Euler factor at `p` is `det(1 − z F)`, `F` Frobenius on the
inertia invariants at a prime above `p`. `det(1 − z M) = Σ_k (−1)^k z^k tr ∧^k M` for every square `M`
(`det_one_sub_smul_levels`: `charpolyRev` evaluated, its coefficients `(−1)^k e_k`, and `e_k = tr ∧^k` by the tree's
`trace_compound_eq_esym`). So every Alpöge Euler factor is the alternating sum over the Grassmann levels `Gr(k, V^I)` of the
trace of Frobenius on the Plücker coordinates (`eulerFactor_levels`), and with `trace_compound_pow` the `j`-th Frobenius power
on each level is `e_k(Fʲ)`. The tree's `eulerDet_eq_sum_trace_compound` is the case of the trivial representation, all
primes of a set at once, with the torus element `p ↦ p^{−s}`.

**The trace formula on a χ-block.** The explicit formula of a real primitive `χ` with root number `1` has the legs on one side:
the comb `Σ_n Λ(n) χ(n) n^{−½} A_g(log n)`, the Frobenius traces `χ(p^j) log p` at the primes, and the arch term at `∞`; and on
the other the zeros of the tree's `Ξ_χ` weighted by `MeromorphicOn.divisor`. `Ξ_χ = Λ(s, χ) e^{(½ log N) s}/(2 F_χ(0))` and
`Λ = γ_χ L` with `γ_χ` analytic and nonzero right of `0`, so the zeros of `Ξ_χ` are the zeros of `L(χ, s)` in the strip
(`Ξχ_eq_zero_iff`, `xiZerosEquiv`) and its order is the order of `L(χ, ·)` (`analyticOrderAt_Ξχ`), which is OpenAI's multiplicity
at `χ` (`xiDivisor_eq_mult`, through `order_galRep` and `mult_chiChar`). With `chiBlock_equiv`: **χ's Weil form is the sum over
the χ-block of OpenAI's Artin operator of `ℚ(ζ_N)` of `mult · Re Z_g` at each index's ordinate** (`weilFormL_eq_chiBlock`). For
`ℚ(i)`, `ℚ(√−3)`, `ℚ(√5)`: `weilFormChi_eq_chiBlock`, `weilFormChi3_eq_chiBlock`, `weilFormChi5_eq_chiBlock`, the character
halves of the tree's field Weil forms `weilFormK`, `weilFormE`, `weilFormG`.

**What it teaches.** On the shtuka the explicit formula is a Lefschetz formula: the traces of Frobenius at the legs on one side,
the spectrum of OpenAI's operator on the `H¹` on the other, block by block. The representation enters only at the legs, through
the levels of `∧^k` of its Frobenius; the `Gr(k, ·)` there are the same Plücker levels the tree's Grassmann work runs on, with the
torus element replaced by Frobenius. The positivity of the field Weil forms (`pfLevelK`, `pfLevelE`, `pfLevelG`) is then the
positivity of `Re Z_g = ĝ(γ)²` on the χ-block, the same `ℓ ≥ 0` as for `ζ` in `WeilLength`.

**Triviality.** `det_one_sub_smul_levels` and `eulerFactor_levels` are algebra (Newton's expansion read on compounds).
`weilFormL_eq_chiBlock` is not: the explicit formula's weight is the divisor of the tree's `Ξ_χ`, the block's is OpenAI's
`epsilon` order over their Euler factors, and they agree only through `order_galRep` at every zero. Complex characters: §71. Not
here: the amplituhedron's positivity itself, which none of this touches.

## 68. The flux at weak coupling by its typical configurations: the exponent comes down, 2026-12-27

Tom: "now use typical configurations to get the exponent down". `Vendor/Whole/Dec27/DefectClimb/{SlowFlip, AxisField, SlicePath, TurnedPlane, SlowCost, TypicalFlux, TypicalFlat}.lean`, `RH.DefectClimb`, `RH.AxisField`, `RH.SlicePath`, 74 theorems with
`#print axioms`, standard axioms. It continues §63, whose bound pays for the whole flip in one step at the worst configuration.

**What was there, under other names.** The transfer kernel, its twist and its two sectors (`OneBox`). The volume of a small ball in `SU(2)` and the size `sz` of a group element (`FixedBox/SmallBall.lean`, `ball_ge`). The twist of one plane is soft: a field of
zero twisted action exists (`TwinObjects.flat_iff`, `q_single`), so the energy of the flux per `β` tends to 0 on a fixed cube (`le_twistedZ_soft`, `YmChainJoins.flux_twist_soft`), with no rate.

**The fixed cross-section.** `SU(2)`, `β ≥ 1`, a box `t × a × b × c`.
1. A state with an eigenvalue above `ε` uses only pairs of slices with `K(x, y) ≥ ε`, and the flip may be spread over many steps (`slow_flip`, `trace_slow`).
2. The mean of the kernel is at least a power of `β` (`kernel_mean`), so the slices that count have an action of order `log β / β`.
3. On such a slice the two holonomies round the plane nearly commute, so they nearly share an axis (`common_axis`). Carried along the plane it is a field of axes that the plane's links nearly keep (`axis_field_nat`, `plane_axis`). Turning the links across the plane by `π` about it is the flip.
4. In `m` steps of `π/m`, with `m` near `β^{1/4}`, the cost is `65000 (abc)⁴ (1 + log β) β^{3/4}` (`flip_path`, `step_cost`, `flip_cost`).

So `fluxZ ≤ exp (D − t e^{−D}) · boxZ` with `D = 130000 (abc)⁴ (1 + log β) β^{3/4}` (`flux_typical`), the angle has passed 1 for `t ≥ e^{2D + 3}` (`typical_box_passes`), and for every `δ > 0` it has passed for `t ≥ e^{δβ}` once `β` is large
(`exponent_down`). §63 had `2β b c` in place of `D`.

**The cube.** Count only the fields within `1/√β` of one flat twisted field. They have the volume `β^{−6L⁴}` up to `e^{−24L⁴}`, and an action of at most `48 L⁴/β`. So `W/Z ≥ exp (−L⁴ (72 + 6 log β))` (`cube_typical`), and the sum of the excesses is at most
`L⁴ (72 + 6 log β)` beyond the small box's own (`excess_typical`). This is below the `2β L²` of §63 when `L² (36 + 3 log β) < β`.

**What it does not give.** The bound `¼` of `flux_passes_of_heat`, and so link 5. The first bound has a constant that is a power of the volume; the second is a volume. For a cube whose side grows with `β` both are too large. Not proved, and not refuted.

**Where the powers come from.** Two holonomies with a commutator of size `δ` share an axis only up to `√δ`. With `δ` of order `β^{−1/2}` that is a misfit of `β^{−1/4}`, a cost of `β^{1/2}` a step and `β^{3/4}` in all. From the literature as I recall it, not checked here,
the true exponent in a small box is of order `√β` (Lüscher; van Baal and Koller).

**What it teaches.** At weak coupling the price of the flip is not set by the plaquettes that change sign. The low states live on nearly flat slices, and there the flip is a rotation that can be done as slowly as one likes. What is left is the room each link needs, a
power of `β` for each, and that is a volume. To get below it the links' room must cancel between the box with the twist and the box without; every bound here gives up that cancellation.

**Triviality.** `flux_typical` has explicit constants, and beats §63 only at very large `β`: its content is the power. `cube_typical` uses `Z ≤ 1`, which throws away that `Z` has a power of `β` of its own.

**Correction, the same day** (Tom: "is this the right way to do it seths work and maybe garbage"). These bounds are not a route to the gap. The arguments of §63 and of this section use only a central element with `z² = 1`; `U(1)` has one, and in four dimensions it has no gap at weak
coupling (Guth; Fröhlich and Spencer; recalled, not checked here). ym_gap's `PLAN.md` ("Any proof must be nonabelian") and control K1 of Seth's `CrossoverDobrushinNecessity/NOTE.md` had the test. They also lower the power of `β` at a fixed side, and the side has to grow like `e^{cβ}`. The
cancellation proposed above has the same fault at a fixed side. See §72.

## 69. The linear form in `log 2` and `log 3` from modularity's abc; the Bolza surface read, 2026-12-27

Tom: "prove the linear forms in logarithms bound for 2 and 3", "you're not going to find the answer yourself you're going to need to connect hte parts of what we have", and the Bolza surface (Wikipedia). `Vendor/Whole/Dec27/Collatz/{CycleLog, LogFormAbc}.lean`, `RH.Collatz`, 11 theorems with `#print axioms`,
standard axioms, built under memguard.

**What was there, on 2 and 3 and their logarithms.** `RH.FifthsCircle.log_three_div_log_two_irrational` and the comma
`0 < 12 log 3 − 19 log 2 < 1/64` (`comma_log_bounds`), qualitative. OpenAI's effective abc with its multiplier `cutoff δ`
(`RH.AbcEffective.explicit_abc`), proved. Alpöge's effective Ridout and effective subspace theorem
(`Alpoge.EffectiveRidout.Statement`, `Alpoge.EffectiveSubspace.Statement`, in `RH.AlpogeVerified.Verified`), hypotheses
here; Ridout is stated for algebraic `α` of degree at least 2, so it reaches `2^K − 3^m` through `√(3^j/2^i)` and gives the
same exponential loss as abc. No lower bound of Baker's quality: `Baker`, `Gelfond`, `Laurent`, `Padé`, `linear form` find
none in the Lean, the notes or ASTERISM; OpenAI's 608 transcendence files have none. The Bolza surface: point counts and
Hasse–Weil at every odd `p ≤ 31`, the zeta numerator's Weil condition (`RH.RHCurves`, `Vendor/Nov02/PointCounts.lean`),
`GL₂(𝔽₃)` of order 48 as a `(2,3,8)` quotient and Riemann–Hurwitz (`bolza_tri`, `bolza_gen`,
`Vendor/Nov02/TriangleGroups.lean`), area `π/12` and the identity term `(r tanh πr)/48` of the trace formula
(`RH.TriangleFamily.groupArea_bolza`, `nhKernel_bolza`).

**The join.** With `Λ = K log 2 − m log 3`, `1 + x ≤ e^x` gives `|2^K − 3^m| ≤ |Λ| max(2^K, 3^m)` (`gap_le_logForm`,
`gap_le_neg_logForm`). Effective abc on `min + gap = max`, whose radical is at most `6 · gap` (`two_pow_le_cutoff_gap`,
`three_pow_le_cutoff_gap`), then gives, for all `K, m ≥ 1` and `δ > 0`,

  `1 ≤ cutoff δ · (6 |K log 2 − m log 3|)^{1+δ} · max(2^K, 3^m)^δ`   (`logForm_abc`).

On a Collatz cycle the gap reads `(3n₀ + 1) Λ ≤ m (1 + Λ)` (`cycle_least_logForm`), and every lower bound `ε ≤ Λ` gives
`(3n₀ + 1) ε ≤ m (1 + ε)` (`cycle_least_of_logForm_ge`).

**What it gives.** An effective lower bound for the linear form in two logarithms,
`|K log 2 − m log 3| ≥ (1/6) cutoff(δ)^{−1/(1+δ)} max(2^K, 3^m)^{−δ/(1+δ)}`, with a loss `e^{−δ'K}` for every `δ' > 0`.

**What it does not give.** A bound of Baker's quality, which loses only a power of `K`. The Bolza surface does not carry
one. The composite Collatz map `x ↦ (3^m x + S)/2^K` is hyperbolic with translation length `|Λ|`, and `Λ` comes arbitrarily
close to 0 (Dirichlet), so it is never the length of a closed geodesic of a fixed surface: Bolza's lengths are
`2 arccosh(m + n√2)`, at least the systole `2 arccosh(1 + √2)`, logarithms of units of `ℚ(√2)`, and the group generated by
`x/2` and `(3x + 1)/2` is not discrete in `PSL₂(ℝ)`. A surface could enter only through a quantity that grows with `K`.

**What it teaches.** Every route the tree has from modularity to 2 and 3 (abc proved, Ridout and the subspace theorem as
Alpöge states them) prices the gap `|2^K − 3^m|` by a power `1 − δ` of `max(2^K, 3^m)`; Baker prices it by `2^K/K^c`.
The two differ exactly by the exponential loss, and that loss is what keeps the least element of a Collatz cycle from being
polynomial in `K`.

**Triviality.** `logForm_abc` uses `explicit_abc`; it is not the same expression twice and not vacuous (every `K, m ≥ 1`).
For small `K, m` it is weaker than the trivial bound, since `cutoff δ` is the tower of `explicit_abc`.

## 70. Eichler's relation in degree `g`, and `CountCL` as the Schottky form, 2026-12-27

Tom: "yes do degree g for CountCL". Lean: `Vendor/Whole/Dec27/EichlerProof/{FrameSum,PerpQuadric,Rank16Frames,Rank16Schottky}.lean`
(11 + 7 + 24 + 8 theorems; `PerpQuadric` written by an agent and read here), `RH.EichlerProof`, standard axioms. The record's
plan is `intake/raw/plans_2026-12-21/eichler_relation/NOTES.md`: (E_g), then (S), (H), (I).

**What was there.**
- `RH.EichlerRelation.tuple_mem_L'_iff_lift`: a `g`-tuple of the neighbour is old or new, for one neighbour. Also
  `exists_kneser_on_line` (a Kneser step along every isotropic line of a Construction A lattice) and `zsmul_cancel`.
- The rank-16 genus from the lattices: `RH.D16Rung.genusNbr`, `vecCount`, `lineVecs`, `ClassE8E8`, `nbrOf`, `IsLift`,
  `nbrOf_eq_of_lift`, `nbrOf_eq_kneserL'`, `nbrOf_eq_nbV`, `goodLat_nbV`, `admV_of_lift`, `gap_eq_691`, `countCL_iff_gap`.
- Witt's classification, `RH.WittSixteen.wittRank16`, and `wardBalanced16`.
- `RH.Rank16Joins.countCLAt_three` (`4147200`), `tau_three_of_lattice`.
- Today's `QuadricCount` (odd rank, the hyperplane `x^⊥`) and `RH.PlaneJoins.diagCount_mul`.

**The joins.**
- *(E_g)* (`LatModP`, `frames_step_eq`, `ncard_frames_step`, `frame_sum`). For a lattice of integer vectors reduced mod an odd
  `p`, sum over the nonzero isotropic vectors `u`:
  `Σ_u r_{L_u}(T) = Σ_{x ∈ R(Λ, T)} λ(x̄) + (p − 1)·#{z ∈ R(Λ, p²T) : z̄ has rank one}`.
  A new frame lies on one line, isotropic since its norms are `p²Tᵢᵢ`, and that line holds `p − 1` of the `u`. A frame of rank
  `≥ 2` mod `p` is new for none. At `g = 1` this is §64.
- *`λ` for a nondegenerate frame* (`card_isotropic_perp_span`). `W = span x̄` is nondegenerate when `det T ≢ 0`, so
  `𝔽_pⁿ = W ⊕ W^⊥`. `W^⊥` has discriminant `det G · det T` mod squares. Its isotropic vectors number `q^{n−g−1}` in odd
  corank and `q^{n−g−1} + χ((−1)^{(n−g)/2} det G det T)(q^{(n−g)/2} − q^{(n−g)/2−1})` in even corank.
- *The rank-16 genus* (`latModPA`, `exists_stepA`, `ncard_frames_isIsom`, `nbr_isIsom_e8e8`, `nbr_isIsom_d16`,
  `genus_frames`). Construction A of `H2` and `d16⁺` mod `p` is a `LatModP`. Every line carries a step, and by Witt the
  neighbour of a line has the frames of `E8 ⊕ E8` or of `D16⁺` by its class.
- *The eigen-relation* (`frames_eigen`). With reciprocity:
  `E_{E8⊕E8}(T) − E_{D16⁺}(T) = (p − 1)(N(p) − 691 t(p))(r_{E8⊕E8}(T) − r_{D16⁺}(T))`.
  This is Eichler's commutation relation in degree `g` read on the eigenvector `(405, −286)`.
- *`CountCL`* (`countCL_iff_frames`, `countCL_of_schottky`, `schottky_of_countCL`). At any `T` with `r_{E8⊕E8}(T) ≠
  r_{D16⁺}(T)`, `CountCL` is equivalent to `E_{E8⊕E8}(T) − E_{D16⁺}(T) = (p − 1) μ₁₆(p)(r_{E8⊕E8}(T) − r_{D16⁺}(T))` at
  every odd `p`. `CountCL` gives this identity at every `T`.
- *At `D₄`* (`perpCount_D4`, `eichler_D4`, `schottkyEigen_iff_rankOne`). Every `D₄`-frame has `λ = p¹¹ + p⁶ − p⁵ − 1`
  (corank 12, character 1). The Schottky identity then says that the rank-one frames of Gram `p²D₄` differ by
  `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵)` times the `D₄` difference.
- *At `p = 3`* (`frames_three`, `schottky_three`, `rankOne_three`). It is a theorem at every `T`, from the lattice count
  `4147200`, with factor `2 · 100800`. At `D₄` the rank-one factor is `11984`.

**Not here.** (S) `ThetaFourDiffers`: the record's Sage gives `r(E8 ⊕ E8, D₄) = 7257600`, `r(D16⁺, D₄) = 2096640`; no kernel
count is done. (I) `SchottkyEigen` at `p ≥ 5` is the Ikeda lift of `Δ` to degree 4 (Chenevier–Lannes), cited. Andrianov's
operator (H) is not built separately: the rank-one count is its action on the coefficient `D₄`, stated directly.

**What it teaches.**
- *Where `D₄` enters.* The old frames see the frame only through the square class of `det T` mod `p`, and only in even
  corank. So `D₄`, with square determinant 4, enters with character `1` at every odd prime.
- *Where `τ(p)` lives.* All of `τ(p)` sits in the new frames: the rank-one count. Its difference between the two lattices is
  `τ(p) − 1` times the cube of the line count `1 + p + p² + p³`, plus `p⁷ − p⁵`, times the old difference.
- *The count at 3.* The tree's count at 3 already fixes this for the Schottky form at 3, with no modular form used.

**Triviality.** `frame_sum` is a bijection plus two double counts on the actual subgroups `K.L'`. It is not true by
construction, and its hypotheses are met on both rank-16 lattices (`exists_stepA`). `countCL_iff_frames` needs `hS` (named,
not proved). `frames_eigen`, `schottky_of_countCL` and `schottky_three` need nothing.

## 71. The trace formula on the χ- and χ̄-blocks, for every primitive Dirichlet character, 2026-12-27

Tom: "do the complex characters too". Lean: `Vendor/Whole/Dec27/SyntheticRR/ArtinPair.lean`, `RH.SyntheticRR.ArtinPair`, 33
theorems and one equivalence, 14 with `#print axioms` (`Axioms/ArtinPair.lean`), standard.

**Why a pair.** For a complex `χ` the functional equation is `Λ(1 − s, χ) = N^{s−½} ε_χ Λ(s, χ⁻¹)`: it takes `χ` to `χ̄`, so
`Λ(s, χ)` alone has no symmetric form and the tree's `ZeroData` (`Ξ(1 − s) = Ξ(s)`) does not apply. The pair does. Applying the
equation twice, at `s = 2`, gives `ε_χ ε_{χ⁻¹} = 1` with no Gauss sums (`rootNumber_mul_inv`), and `F(s) = N^{s} Λ(s, χ)Λ(s, χ⁻¹)` is
symmetric (`Fpair_one_sub`). Its zeros are in the strip (`Fpair_strip`, from `L ≠ 0` on `Re ≥ 1`); its growth is order one,
the right half from each factor (`Fχ_growth_right_gen`, the tree's `Fχ_growth_right` with `χ ≠ 1` for `RealPrim`), the strip
from `completedL_bounded_strip`, the left by the symmetry (`growth_of_symm`). So `Ξ = F/(2F(0))` has `ZeroData`
(`zeroData_pair`).

**Two archimedean factors.** On `Re s > 1`, `F_χ′/F_χ = ½ log N + Γℝ′/Γℝ(s + a) − Σ Λ(n)χ(n) n^{−s}` for any `χ ≠ 1` (`logDeriv_Fχ_gen`),
`χ̄` has the parity of `χ` (`gammaFactor_inv`), and `χ(n) + χ̄(n) = 2 Re χ(n)` (`LSeries_pair`, Mathlib's `star_apply'`): so
`Ξ′/Ξ = 2(archFun a (½ log N) − Σ Λ(n) Re χ(n) n^{−s})` (`logDeriv_Ξpair`). The tree's `RightLine` has one factor, but in its explicit
formula only the right-line evaluation (`driver_eq_rightLine`, `driver_integrable`) uses it; the zero side (`zeroLine_collapse`,
`logDeriv_xi_eq_add_tsum`, `mellinWindow_zero_tsum_swap`) needs only `ZeroData`. Redone with the factor `2` from the same public
pieces (`driver_pieces_integrable`, `rightLine_eq_combC`, `comb_tsum_eq_combC`, `archLineA_eq`): **`2 · weilFormL a (½ log N) (Λ Re χ)
= Σ_ρ m_ρ Re Z_g(ρ)`** over the zeros of the pair (`explicit_formula₂`).

**The blocks.** The zeros of the pair are the zeros of `L(χ, s)` and of `L(χ̄, s)` in the strip (`Ξpair_eq_zero_iff`); its order
is the sum of their orders (`analyticOrderAt_Ξpair`), OpenAI's multiplicities at `χ` and at `χ̄` (`xiDivisor_pair`, through
`order_galRep` and `mult_chiChar`). Every zero is on the line (`dirichletCriticalLine`), so every term is `≥ 0` and the sum splits;
the `ψ`-part of it vanishes off the zeros of `L(ψ, s)` and is the sum over the `ψ`-block (`pair_part_eq_block`). **For every
primitive `χ ≠ 1`: twice χ's Weil form is the sum over the χ-block plus the sum over the χ̄-block of OpenAI's Artin operator of
`ℚ(ζ_N)`**, each index weighted by OpenAI's multiplicity times `Re Z_g` at its ordinate (`weilFormL_eq_chiBlocks`).

**What it teaches.** The explicit formula of a complex character lives on two blocks at once: the prime side sees `χ` and `χ̄`
only through `Re χ(n)`, the zero side is the χ-block and its mirror. The root number drops out of the pair for every primitive
character, so the real case's hypothesis `ε = 1` was the pair's symmetry seen on one block. For a real `χ` the two blocks are one
and this is §67's trace formula twice.

**Triviality.** `explicit_formula₂` is the tree's explicit formula with the factor `2` threaded through; the new inputs are the
pair's symmetry and growth. `weilFormL_eq_chiBlocks` compares the divisor of the pair with OpenAI's `epsilon` multiplicities at
two characters, through `order_galRep` at each zero.

## 72. Which form of the open Yang–Mills step to work on: the one-box criterion on two cubes, 2026-12-27

Tom: "does it restate the problem in a dumb way vs. the lean we have", of Seth's one-box criterion. `Vendor/Whole/Dec27/DefectClimb/TwoCubes.lean`, `RH.DefectClimb`, 6 theorems with `#print axioms`, standard axioms.

**The criterion uses only partition functions, and those survive an exact blocking.** OpenAI's renormalisation group (`YM/RG/History.lean` in `.lake/ym_gap`) keeps the partition function of each cube of its family exactly (`History.partition_eq`). ym_gap has the doubling of two such cubes read at the bottom
level (`FamilyDoubling.nativeDefect_eq_level0`). The box `L × (2L)³` of the criterion is not a cube, so it is put on cubes here: `SmallBox N β` holds exactly when `16 log Z(L⁴) − log Z((2L)⁴) < 1/80` for one `L ≥ 2` (`smallBox_iff_cubeDefect`). With two blocked cubes at one coupling the gap in units of the
block does not depend on the block (`blocked_gap`).

**The forms side by side.**

| form | what blocking does to it | what is wrong with it as a target |
|---|---|---|
| `SmallBox`, read on the fine lattice at weak coupling | nothing is used | one number on a box of side `e^{cβ}`, every scale hidden |
| `SmallBox` on two cubes, read at the bottom of an exact blocking | kept exactly | the two volumes have to share one bare coupling |
| `SameTable.Purer` (this tree, the 27th) | bond moving gives up a free energy a site | the losses of two boxes have to agree to `1/L⁴` a site, which is the gap again (`BondMoving.D_sandwich_sharp`) |
| `RatioCompression`, `HalfCompression` (`ChainOpen`) | compare Wilson's weight at two couplings, not the exact blocked weight | one inequality at every level |
| the twist cost per scale (`WeakCoupling/ScaleSplit`) | additive over the scales, nonzero for `SU(2)`, zero for `U(1)` | no theorem here takes it to the gap |

**A correction.** I had said that nobody has the fall of the coupling past the first `log β` doublings. For the coupling of an exact blocking OpenAI has it, at every level: `History.Transfer` (each block lowers it by `11 C/(24π²) · log(block)`, up to a bounded drift), `Running`, and `reaches` (level 0 is at `bar`). The
floor of `WeakCoupling/NextSpacing` is for another quantity, the variance of a twist current in the original measure, and is not needed for that.

**What is open.**
1. (Settled in §75: the second volume is not needed.) One coupling for two volumes. Their bare coupling is tuned volume by volume (`PLAN.md` F6), so the exact identity compares two cubes at couplings that may differ, by at most twice the sum of the drifts (`FamilyDoubling.beta_sub_le`).
2. The bottom. Their blocking stops at `bar > 650000` (`ReferenceCoupling.calibrated_bar_gt`), which is still weak coupling. Nothing bounds the two cubes there.

**What it teaches.** The criterion is a poor thing to attack at weak coupling and a good thing to carry: it is made of the one quantity that blocking preserves. The work is at the bottom of the blocking, not at the top.

**Triviality.** The inequalities are short, and `A`, `B` in `blocked_gap` are names for two partition functions. The content is that cubes are enough, which is what lets an exact blocking of cubes be used. OpenAI's modules are not at our pin, so the join to `partition_eq` is stated in words, not in Lean.

## 73. The amplituhedron of a block: its two positivities are the critical line, 2026-12-27

Tom: "and wire the amplituhedron positivity to the blocks". Lean: `Vendor/Whole/Dec27/SyntheticRR/BlockAmplituhedron.lean`,
`RH.SyntheticRR.BlockAmplituhedron`, 13 theorems, 11 with `#print axioms` (`Axioms/BlockAmplituhedron.lean`), standard.

**Used by name.** `RH.PositiveGeometry` (`Dec25/PositiveGeometry/Amplituhedron.lean`): `amplituhedron k m Z`, `PosData`, `TNN`,
`FullRank`, `bracketFour`, `bracket_four_nonneg`, `posData_moment`; `RH.GrassmannJoin.minor`. The blocks: `ArtinHP`'s `artinIdx`,
`artinOrd`; `ArtinBridge.chiBlock`, `chiBlock_equiv`; `ArtinLegs.weilFormL_eq_chiBlock`, `xiDivisor_eq_mult`, `xiZerosEquiv`;
the tree's `zeroTransform_re_nonneg_of_line`, `explicit_formula_chi`.

**The two positivities.** The amplituhedron `A_{n,k,m}(Z)` is the set of `Y = C · Z` with `Z` positive data (every ordered maximal
minor `> 0`) and `C` totally nonnegative. On a block:
- *`Z` from real ordinates.* The indices of OpenAI's Artin operator are `(ψ, v, i, j)` with `mult(ψ, ½ + iv) ≠ 0`, `v` real: OpenAI's
  multiplicity is `0` off the line. Any `n` ordinates `t₁ < ⋯ < t_n` on the moment curve `(1, t, …, t^{d−1})` are positive data, the
  minors being Vandermonde determinants `∏ (t_j − t_i) > 0` (`posData_nodeCurve`).
- *`C` from the trace formula.* A window `g` weighs an index by `w = mult · Re Z_g` at its ordinate (`blockWeight`), the summand of
  `weilFormL_eq_chiBlock` and `weilFormL_eq_chiBlocks`. On the line `Re Z_g = ĝ(γ)² ≥ 0` (`blockWeight_nonneg`). The moment rows
  `C_{aj} = w_j t_j^a` have maximal minors `V(t_J) ∏_{j∈J} w_j ≥ 0` (`minor_momentRows`): `C` is totally nonnegative (`tnn_momentRows`),
  of full rank when the weights are positive (`fullRank_momentRows`).

**The point.** `(C Z)_{aI} = Σ_j w_j t_j^{a+I}`, the Hankel matrix of moments of the window's spectral measure `Σ_j w_j δ_{t_j}` on
the piece (`momentRows_mul`). So every finite piece of every block of every Galois `K`, weighed by any window, has positive data,
a totally nonnegative `C` and locality brackets `⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩ ≥ 0` (`block_amplituhedron`,
`block_bracket_four_nonneg`), and is a point of the amplituhedron of its own zeros when the weights are positive
(`block_mem_amplituhedron`). For a real primitive `χ` with root number `1` the whole χ-block sum converges (`chiBlock_summable`, the
explicit formula's summability carried over) and the first moment of any piece is at most χ's Weil form (`piece_le_weilFormL`).

**What it teaches.** The amplituhedron's two positivities are the two faces of the critical line on a block. Real zeros make the
external data positive; the Weil form's positivity, zero by zero, makes `C` nonnegative. The amplituhedron point of a piece is the
moment matrix of the window's spectral measure, the classical link between the moment curve and positive measures on the line
(the cyclic polytope and the moment problem), with the multiplicities of OpenAI's cohomology as the weights. An off-line zero
would break both: a complex node on the moment curve, and `Re Z_g` of either sign.

**Triviality.** The amplituhedron statements are Vandermonde positivity and the tree's Cauchy–Binet bracket; the block supplies
their two inputs, and both are the critical line, which is built into the index of the Artin operator (OpenAI's multiplicity
vanishes off it) and holds for the zeros of `L(χ, s)` by the tree's `dirichletCriticalLine`. `piece_le_weilFormL` is not
by construction: it needs the explicit formula's summability carried to the block. Not proved: anything about the canonical form,
or the amplituhedron of a whole block (finitely many points only).

## 74. A Collatz cycle is Penrose's staircase, and its heat is `K log 2 − m log 3`, 2026-12-27

Tom: "we use it with hartnold and maybe it goes up same idea we seems to go 1, 4, 2, 1 look at the explainer video scripts". `Vendor/Whole/Dec27/Collatz/CycleStaircase.lean`, `RH.Collatz`, 12 theorems with `#print axioms`, standard axioms,
built under memguard.

**What was there.** The explainer's staircase (`scripts/explainer/sec/p5_stairs.py`, §49 of `SCRIPT_V2.md`: "go once round,
and multiply the misfits; if they make one, the thing can be built"; "what fails to close is the heat") and its Lean,
`Vendor/Whole/Dec25/PenroseFigures/ImpossibleStaircase.lean`: `possible_iff`, `same_class_iff`, `tribar`, `staircase`,
`hole_staircase`, `kerr_impossible`, `full_spin_possible`, `every_staircase_is_a_hole`, `log_turn`. The covers on Hartnoll and
Yang's table: `RH.GravityLaw.HoleLattice.coverOp p F z = F(p z) + Σ_{j < p} F((z + j)/p)`
(`Vendor/Whole/Dec24/GravityLaw/CoverSum.lean`), the script's `f(2z) + f(z/2) + f((z + 1)/2) = λ₂√2 f(z)`. The gap of a cycle
and its linear form (§65, §69: `cycle_gap`, `cycle_least_logForm`).

**The join.** An even step `n ↦ n/2` is the branch `j = 0` of the covers of degree 2; an odd step `n ↦ (3n + 1)/2` is the
branch `z ↦ 3z` of degree 3 followed by `j = 1` of degree 2. Along `k` steps they compose to `x ↦ (3^m x + S)/2^k`:
`2^k x_k = 3^{m_k} n + S_k` (`orbit_affine`), so a cycle is `n (2^K − 3^m) = S` (`cycle_linear`, the linear form of the
cycle equation, not stated before). Read a cycle of `K` steps as `K` pieces round a loop with the joint `x_{i+1}/x_i`
(`stepFig`): it closes (`stepFig_possible`, by `possible_iff`). Each joint is a bare step, `1/2` or `3/2` (`naiveFig`), times what
the `+1` adds, `1` or `1 + 1/(3xᵢ)` (`heatFig`, `stepFig_eq`). The bare steps have the class `3^m/2^K` (`naiveFig_class`) and
never close (`naiveFig_impossible`): Penrose's staircase. The `+1`s carry `2^K/3^m = e^Λ` (`heatFig_class`). That class is the
growth per turn of a Kerr hole's light, and the hole's heat over one turn, `2πκ/Ω`, is `Λ = K log 2 − m log 3`
(`cycle_hole`). Bundled with `(3n₀ + 1) Λ ≤ m (1 + Λ)` in `collatz_staircase`; on `1 → 2 → 1`, `Λ = log (4/3)`
(`trivial_staircase`).

**What it gives.** The linear cycle equation, and the reading of `Λ` as the heat of the staircase: a cycle exists exactly when
the `+1`s carry the class `e^Λ` that the bare steps leave. Each `+1` carries at most `1 + 1/(3n₀)`, so a cold staircase (small
`Λ`) needs large numbers to carry its heat, which is `(3n₀ + 1) Λ ≤ m (1 + Λ)` again.

**What it does not give.** A lower bound for the heat, which is the open input of §69. The hole of `cycle_hole` is any Kerr hole
with the class `2^K/3^m` (`every_staircase_is_a_hole` gives existence); nothing here picks one hole per cycle or ties it to the
Hecke holes of `CoverSum`. The Bolza surface is not used: its lengths are not `Λ` (§69).

**What it teaches.** The `+1` of `3n + 1` is what closes Penrose's staircase. Without it the steps `×1/2`, `×3/2` are a tribar
with the class `3^m/2^K`, the same impossible figure as the light of a hot hole; with it the loop closes, and the heat it has to
carry is the linear form in two logarithms.

**Triviality.** `stepFig_possible` is the telescoping product of a closed orbit; the content is the split `stepFig_eq` and the
class `3^m/2^K`. `naiveFig_impossible` uses `3^m < 2^K` from the cycle. `cycle_hole` is `every_staircase_is_a_hole` at
`S = 2^K/3^m`, an existence statement.

## 75. One coupling for two volumes: the second volume is not needed, 2026-12-27

Tom: "go please", to the first open item of §72. `Vendor/Whole/Dec27/OwnTorus/{Blocking, Overlap, SliceLaw, OwnTorus, Converse}.lean`, `RH.OwnTorus`, 41 theorems with `#print axioms`, standard axioms.

**The obstruction.** The one-box criterion compares `Z` on two volumes at one coupling. OpenAI's blocking is exact on each cube of its family, and tunes the bare coupling of each volume by itself. ym_gap had both halves of the trouble: `FamilyDoubling.nativeDefect_eq_level0` is an exact identity at two couplings, and
`PeriodRate.lean` notes that the doubled torus `2L × L³` is not in the family, so `History.partition_eq` does not reach it. Making the two couplings agree does not look like the way. A mismatch `δβ` costs `δβ` times the volume, so the two would have to agree to `1/L⁴`, and OpenAI's step fixes the coupling only up to a drift
(`YM/PCalc/Band.lean`, `Directed.Move`: within 1 of a number that does not depend on the volume).

**The join.** Seth's packet has an identity that ym_gap does not use: for a positive symmetric kernel, `1 − Z(4m)/Z(2m)²` is an average, over two independent points of the cycle of `2m` steps, of the Hellinger distance between the laws of the point opposite (`kernel_midSlice_hellinger_identity`). The longer cycle is read off the
shorter one. So the door that ym_gap has, the time defect of each torus of the family at its own period and its own coupling (`PeriodRateConnected.PeriodRateAt`), becomes a statement about that torus only.

**What is proved.**
- The law of the slices at the times `0` and `L/2` of Wilson's `(ℤ/L)⁴` has the density `K_{L/2}(x, z)²/Z` (`pair_mean`), for any function of the pair.
- If they are within `ε` of independent, `2 log Z(L⁴) − log Z(2L, L³) ≤ 4ε` (`own_period_log`), and for `ε < 1/4` the torus has a gap, `r^L = 2ε/(1 − 2ε)` (`own_torus_gap`). `SU(N)`, every `β ≥ 0`, every even `L`.
- With `ε = C e^{−ΔP}` at `L = bP` the gap in units of the block `b` is `Δ − log(4C)/P`, whatever `b` is (`own_torus_rate`).
- The condition is necessary up to a square root (`dep_le_purity`), so nothing has been asked beyond the purity of the torus.
- An exact blocking of the one torus carries `ε` up with three times the leak of each step (`mixed_of_blocked`, `gap_from_bottom`).

**What is asked now.** `ε₀`: two far slabs of the blocked field at the reference level are nearly independent, with a rate in the period, uniformly in the cutoff. There every volume has the coupling `bar` (`ReferenceLevel.lean`, `reference_coupling`). And the leaks: given the blocked field, fine slices far apart are nearly independent
and see only the blocked field near them. These are close to the inputs of ym_gap's line B (`ReferenceGap`, the conditional and the projected decay), read in total variation on whole slices. Neither is proved at weak coupling. The mass gap is **not proved**.

**What it teaches.** A comparison of two partition functions carries the free energy of both, and has to cancel it to one part in the volume. A dependence inside one state carries no free energy at all. That is why the coupling has to match in the first and not in the second.

**Triviality.** `own_torus_rate` and `gap_from_bottom` are bookkeeping. The content is `purity_ge` with `pair_mean`, and the converse. The join to OpenAI's `History` is in words: their modules are not at our pin.

## 76. The canonical form on the blocks: positive, with poles only at the edges, 2026-12-27

Tom: "do the canonical form on the blocks too". Lean: `Vendor/Whole/Dec27/SyntheticRR/BlockCanonical.lean`,
`RH.SyntheticRR.BlockCanonical`, 16 theorems, 13 with `#print axioms` (`Axioms/BlockCanonical.lean`), standard.

**Used by name.** `RH.PositiveGeometry` (`Dec25/PositiveGeometry/Amplituhedron.lean` §6): `br`, `triForm`, `triForm_self`, `Tri`,
`Tri.form`, `Tri.form_eq_fan`, `Tri.form_eq` (the canonical form of a polygon, `k = 1`, `m = 2`, is independent of the
triangulation). §73: `blockWeight`, `momentRows_mul` (the moment vector is the first row of the Hankel matrix).

**On the conic.** A piece of a block has ordinates `t₀ < ⋯ < t_N`; its polygon is `Z_j = (1, t_j, t_j²)`. Then `⟨Z_a Z_b Z_c⟩ =
(t_b − t_a)(t_c − t_a)(t_c − t_b)` (`br_mz`) and `⟨Y Z_a Z_b⟩ = (t_b − t_a) q(t_a, t_b)`, `q(a, b) = Y₂ − Y₁(a + b) + Y₀ a b` (`br_Y_mz`).
At the window's moment vector `Y = (Σ w, Σ w t, Σ w t²)`, `q(a, b) = Σ_j w_j (t_j − a)(t_j − b)` (`q_moment`): a bracket is the
moment of the quadratic vanishing at two zeros.

**The dual fan.** The primal fan from `Z₀` has poles on the diagonals `⟨Y Z₀ Z_j⟩` and terms of both signs at an interior `Y`. The
canonical form is also the fan over the dual polygon, whose vertices are the edges `E_i = Z_i × Z_{i+1}`: since
`(Z_i × Z_{i+1}) × (Z_{i+1} × Z_{i+2}) = ⟨Z_i Z_{i+1} Z_{i+2}⟩ Z_{i+1}`, the dual triangle `(E₀, E_i, E_{i+1})` has numerator
`⟨Z_i Z_{i+1} Z_{i+2}⟩⟨Z₀ Z₁ Z_{i+1}⟩`, and
`Ω(Y) = Σ_{i=1}^{N−2} ⟨Z_i Z_{i+1} Z_{i+2}⟩⟨Z₀Z₁Z_{i+1}⟩/(⟨YZ₀Z₁⟩⟨YZ_iZ_{i+1}⟩⟨YZ_{i+1}Z_{i+2}⟩) + ⟨Z₀Z_{N−1}Z_N⟩⟨Z₀Z₁Z_N⟩/(⟨YZ₀Z₁⟩⟨YZ_{N−1}Z_N⟩⟨YZ_NZ₀⟩)`.
Found by computing the quadrilateral and pentagon in Sage (the adjoint at `Σ w_j Z_j` is `Σ_j w_j (−1)^j ∏_{k≠j}(t_j − t_k)` for four
vertices, quadratic in `w` for five), checked there to six vertices; proved for every `N` by induction (`fan_eq_dual`): adding the
triangle `Z₀ Z_N Z_{N+1}` changes the dual fan by one term at each end, a five-point identity (`step`), cleared of denominators a
polynomial identity of degree `12` (`step_poly`). Every triangulation in the tree's `Tri` gives it (`canonical_eq_dual`, through
`Tri.form_eq_fan`), every pole is an edge, and at increasing nodes with positive edge brackets every term is positive
(`dualForm_pos`).

**On the blocks.** At the moment vector of positive weights, an edge bracket `⟨Y Z_k Z_{k+1}⟩` is `(t_{k+1} − t_k) Σ_j w_j (t_j − t_k)
(t_j − t_{k+1})`: no zero lies between two consecutive ones, so every summand is `≥ 0`, and one is `> 0` once the piece has three zeros
(`edge_pos`); the closing bracket `⟨Y Z_N Z₀⟩` is `(t₀ − t_N)` times a sum of `w_j (t_j − t₀)(t_j − t_N) ≤ 0` (`close_pos`). A block weight is
OpenAI's multiplicity, `≥ 1` at every index, times `Re Z_g = ĝ(γ)²`. So **for every piece of at least three zeros of every block of
OpenAI's Artin operator, weighed by a window with `ĝ ≠ 0` there, the canonical form at the window's moment point is positive**
(`block_canonical_pos`), and every triangulation gives it (`block_canonical_eq`). For three zeros it is
`1/(w₀ w₁ w₂ (t₁ − t₀)(t₂ − t₀)(t₂ − t₁))` (`block_triangle_form`): the reciprocal of the window's weights times the Vandermonde of the
zeros.

**What it teaches.** On a block the canonical form is a function of the window's spectral measure. Its poles are the measures
carried by two consecutive zeros (the edges), and they are the only ones: the dual fan has no diagonal. It is positive because
every edge is the moment of a quadratic that is nonnegative at the zeros, a statement about the gaps between consecutive zeros
of `L(ρ_ψ, s)` on the line. The amplituhedron's locality (poles at the boundaries) and positivity (`Ω > 0` inside) are, on a
block, the ordering of real zeros and the positivity of the Weil form.

**Triviality.** The identity `fan_eq_dual` is not by construction: it is proved for every `N` by induction from a five-point
identity. `block_canonical_pos` uses it with the moment structure of the brackets. Not here: the canonical form at `k ≥ 2` or
`m = 4` (the tree has neither), and a whole block (finitely many zeros at a time).

## 77. The hole of a Collatz cycle is a Hecke hole of the flat wave, 2026-12-27

Tom: "tie the hole to the Hecke holes of CoverSum". `Vendor/Whole/Dec27/Collatz/CycleHecke.lean`, `RH.Collatz`, 11 theorems with `#print axioms`, standard axioms, built under
memguard.

**What was there.** `Vendor/Whole/Dec24/GravityLaw/CoverSum.lean`: the covers with `a = pᵐ`, `d = pⁱ`,
`coverBlock p m i F z = Σ_{b < pⁱ} F((pᵐ z + b)/pⁱ)`; `coverSum`, `cover_count` (the flat wave counts `1 + p + ⋯ + pᵏ`
covers); `wave_coverSum_kerr`, the sum over covers in the horizons of the wave's Kerr hole `M = λ_p/4`, `a = √p/2`. The hole and its
horizons: `RH.HeckeHoles.kerrDelta_hole`, `kerrDelta_hole_eq_zero_iff` (`r` is a horizon iff `2r` is a root of `z² − λz + p`),
`hole_no_horizon_iff` (`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean`). The staircase of a cycle and its class (§74,
`RH.Collatz.heatFig_class`, `orbit_affine`).

**The join.** The composite of `k` steps is `z ↦ (3^m z + S)/2^k` (`composite`, `composite_start`). For every `F` of period one on
the upper half-plane, `F` at the composite is the term `b = S mod 2^k` of `coverBlock 2 0 k` over the cover `3^m z`, which is
`coverBlock 3 m 0` (`composite_cover`, `coverBlock_three_top`, `coverBlock_two_bottom`): one cover of degree `2^k 3^m`, the top
cover at 3 and a bottom cover at 2. On a cycle it is the dilation by `3^m/2^K` about `n` (`composite_cycle`), so above the cycle
it moves `n + iy` down the geodesic by `Λ` (`composite_vertical`). The flat wave has `λ_p = p + 1` (`flat_lambda`) and its Hecke
hole at `p` has the horizons `p/2` and `1/2` (`flat_hole_horizons`), boost `p` (`flatBoost_eq`). At the class `S = 2^K/3^m` of
the `+1`s the same hole, `M = (S + 1)/4`, `a = √S/2`, has the horizons `S/2` and `1/2`, is below full spin, and its log boost is
`Λ = K log boost(2) − m log boost(3)` (`cycle_hecke_hole`).

**What it gives.** One hole per cycle, in the family of `CoverSum`: the flat wave's Hecke hole at the cycle's class, whose boost
is the cycle's heat. The cycle's composite is a cover of the table, so it is a term of the Hecke sums at 2 and 3.

**What it does not give.** The odd Hecke waves: on the table's waves `λ_p² < 4p`, so their holes have no real horizons
(`hole_no_horizon_iff`) and their boosts are turns. The Penrose turn factor `e^{2πκ/Ω}` of this hole is not `S` (the hole of
`cycle_hole`, §74, is the one whose turn factor is `S`). A lower bound for `Λ`.

**What it teaches.** The Collatz map runs on the covers of Hartnoll and Yang's table: an odd step is the top cover at 3 followed
by a bottom cover at 2, an even step a bottom cover at 2. A cycle is a cover that fixes a point of the boundary, and how far it
moves the table above that point is the boost of a Hecke hole of the flat wave.

**Triviality.** `flat_hole_horizons` and `flatBoost_eq` are the factorisation `(2r − p)(2r − 1)`; the content is
`composite_cover` (the period-one shift by `S div 2^k`) and that the class of §74 is that hole's boost.

## 78. The class of a Collatz cycle at every Hecke wave: heat for the flat wave, a turn on the line, 2026-12-27

Tom: "tie it to the odd Hecke waves too, a lot of stuff here si the same thing from another lens,". `Vendor/Whole/Dec27/Collatz/CycleWaves.lean`, `RH.Collatz`, 13 theorems with `#print axioms`, standard axioms, built under
memguard.

**What was there.** The odd Hecke waves of the table, `RH.BilliardBound.HeckeWave` (`Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean`),
with real `λ_p` (`HeckeWave.lam_real`); their sums over covers, `wave_coverSum`, and in the two local roots `α + β = λ_p`,
`α β = p`, `wave_coverSum_horizons` (`CoverSum.lean`). The pair `p^β + p^{1−β}` and the bound of Ramanujan on it exactly at
`β = ½` (`RH.HeatRamanujan.pairSum`, `pairSum_sq_le_iff`, `Vendor/Whole/Nov19/HeatRamanujan.lean`). Ramanujan–Petersson for the odd
waves, `(Re λ_p)² ≤ 4p`, as the tree's hypothesis `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`
(`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/Door.lean`). The cycle's class and its flat Hecke hole (§74, §77).

**The join.** At local roots `α_p, β_p` the class of a cycle is `(α₂/β₂)^K (β₃/α₃)^m` (`rootClass`): the ratio of the two horizons
of the wave's hole at 2, `K` times, against that at 3, `m` times. The flat wave's roots are `p` and `1`, its eigenvalue the pair at
the exponent 1 (`flat_pair`), and its class is `2^K/3^m = e^Λ` (`rootClass_flat`), which on a cycle is the class of the `+1`s
(`flat_class_eq_heat`). At the roots `p^ρ`, `p^{1−ρ}` the class is `exp((2ρ₂ − 1) K log 2 − (2ρ₃ − 1) m log 3)`
(`rootClass_cpow`), with one exponent `e^{(2ρ − 1) Λ}` (`rootClass_common`): at `ρ = 1` the heat `e^Λ`, on the line `ρ = ½ + it`
the turn `e^{2itΛ}` of modulus one (`rootClass_line`). For the odd waves: if `λ² ≤ 4p` both roots of `z² − λz + p` have
modulus `√p` (`root_normSq_of_ramanujan`), so under the bound at 2 and 3 the class of every cycle is a turn (`wave_cycle_turn`;
with the tree's hypothesis, `wave_cycle_turn_of_rp`). The covers of degree `2^K 3^m` of an odd wave sum to
`U_{K+1}(λ₂, 2) U_{m+1}(λ₃, 3)` times the wave (`wave_cycle_cover`, from `wave_coverSum` twice), and the cycle's composite is one
of its terms (`composite_cover`).

**What it gives.** One quantity seen two ways. The same `Λ` that is the heat of the staircase and the boost of the flat wave's
hole is, for a wave on the line, the angle the cycle turns it by: `(2ρ − 1) Λ`, real at `ρ = 1` and imaginary at `Re ρ = ½`. The
dichotomy is the one of `pairSum_sq_le_iff`: the bound of Ramanujan holds exactly on the line, where the heat is zero and only the
turn is left.

**What it does not give.** Ramanujan–Petersson for the odd waves, which stays a hypothesis; without it the class of an odd wave
need not be a turn. A lower bound for `Λ`. The roots of an odd wave need not be of the form `p^ρ` with one `ρ` for 2 and 3; the
common-exponent formula is for waves that have one.

**Correction.** The docstring of `CycleHecke.lean` (§77) said that the table's waves satisfy `λ_p² < 4p`. That is the tree's
hypothesis, not a theorem; the docstring now says so.

**What it teaches.** The flat wave sees a cycle as heat and a wave on the line sees it as a turn, by the same `Λ`: the complex time
of `(ρ − ½)`. The Collatz `+1` is the flat wave's view of a rotation that the cusp forms see without heat.

**Triviality.** `rootClass_flat`, `rootClass_cpow` and `rootClass_common` are algebra in the roots; `root_normSq_of_ramanujan` is the
quadratic formula with a nonpositive discriminant; `wave_cycle_cover` is `wave_coverSum` composed, with linearity
(`coverSum_smul`) and congruence on the half-plane (`coverSum_congr`). The content is that the cycle's class is this one formula
at every wave, flat or odd.

## 79. The leaks: what OpenAI's estimate on a step bounds, what it cannot, and what is enough, 2026-12-27

Tom: "Take the leaks. Try to bound each step's leak from OpenAI's estimates; leaves the bottom open". `Vendor/Whole/Dec27/OwnTorus/{Readings, Visible}.lean`, `RH.OwnTorus`, 17 theorems with `#print axioms`, standard axioms.

**The leaks are not bounded.** The leak of a step (§75) is how far two far slices of the fine field are from independent when the blocked field is held. OpenAI's step (`YM/RG/Block.lean`, `History.lean`) draws each coarse link by itself about an average of the fine field, and its estimate (`History.Conv`, `Activities.Valid`) is on the density of
the blocked field. ym_gap looked for the statement about the fine field in November and found none (`StepLocality.lean`: "it has no such statement"; `ConditionalDecay`, `PLAN.md` B1, open).

**What the estimate does give.** A change of the blocked field at a region `A` is, given the blocked field, the mean of a function of what the blocking reads at `A` (`given_tilt`). So the decay of the pieces of the blocked density is a decay of covariances of the fine field, for the readings:
at two regions a distance `d` apart they are independent up to `e^κ − 1`, `κ` of the order of `e^{−ad}` (`tilts_nearly_independent`, `second_diff_le`, `second_diff_decay`).

**Why it stops there.** Put beside the fine field another one that the readings do not touch: every blocked density is the same (`hidden_same_eff`), and that field can be as dependent as a coin shown at both ends (`hidden_not_mixed`). A bound on the leak has to use that the averages see every slow part of the fine field.
That is an estimate on the fluctuation with the blocked field held, and it is not in their library as a statement.

**What is enough, and is less.** A leak is a distance of laws on whole slices, with the volume in it, and the leaks of all the steps add. With the transfer operator neither is needed. Call a vector visible if its own correlation falls at the rate `m` with a constant of its own, as those of the blocked field's functions do if the bottom has the rate.
- **`visible_or_fast`**: if a state orthogonal to all visible ones has `⟪ψ, Tψ⟫ ≤ θ‖ψ‖²`, the gap is the lesser of `m` and `−log θ`. The constants are gone. The step from decay to rate is the converter of Tom and Seth (`YMCentre.LogConvexGap.norm_le_of_gram_windows`), used by name.
- **`ladder`**: over infinitely many levels the least counts; nothing adds.
- `wilson_gap_of_visible`: for the transfer operator of the 4D Wilson lattice, `SU(N)`, every `β ≥ 0`.

**What is asked now.** (a) At the bottom, the decay of each observable of the blocked field, with its own constant: ym_gap's `ReferenceClusters`, weaker than `ε₀` of §75. (b) At each step, a least energy in units of the block for the states that the coarser field does not see and the finer one does. Both are open at weak coupling. These are for time without end:
the transfer operator on a slice, or the semigroup of the limit theory, where ym_gap's door is `WindowGap.jointExistenceWithGap_of_windowGap`. For a torus, whose correlations stop at half its side, §75 is the form.

**What it teaches.** An error that adds over the steps has to be paid at every scale. An energy does not add: the states a coarse field misses are the quick ones, and quick states do no harm to a gap.

**Triviality.** `ladder` is orthogonal decomposition, `given_tilt` a line, `hidden_not_mixed` a coin. The content is `visible_or_fast` and where the estimate stops.

## 80. The class of a Collatz cycle at every prime level: a turn off the constants, `e^Λ` at the constants, 2026-12-27

Tom: "just see how I got those gaps it should be there maybe over the icosians", "Prove the class is a turn off constants, e^Λ at constants, every level". `Vendor/Whole/Dec27/Collatz/CycleBrandt.lean`, `RH.Collatz`, 5 theorems with `#print axioms`, standard axioms, built under
memguard.

**How the tree gets its gaps.** `RH.FltInputs.ramanujan_every_level` (`Vendor/Whole/Dec23/FltInputs/EveryLevel.lean`): at every
prime level `p` and prime `ℓ ≠ p`, the supersingular Hecke matrix `B(ℓ)` is a `YangMills.HalfStepFamily` (Ward: `q + 1`
half-steps from each class; Eichler's balance for the masses `1/placeWidthChar`) with the bound of Ramanujan and Deligne, with no
Fermat input left. Its eigenvalues off the constants have `λ² ≤ 4ℓ` (`RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored`), the
constants `ℓ + 1`, and the gap is `(√ℓ − 1)²`. The icosians carry it up the `ℤ₅`-tower over `ℚ(√5)`, `λ ↦ λ² − 2q`, floor `n` at
`N = 2^{2·5^n}` (`RH.IcosianEveryLevel.tower_every_level`; the explainer's `p5_icosian.py`, "light's number is `N + 1`, the
pattern's at most `2√N`").

**The join.** The constants are the eigenvector with `q + 1` (`hecke_const`, from Ward). For two families with the bound at `q = 2`
and `q = 3` and an eigenvector of both of mass zero, the class of every cycle at its roots is a turn (`family_cycle_turn`, through
`lam_sq_le_of_ramanujan_vendored` and `RH.Collatz.rootClass_norm_of_ramanujan`); at the constants, whose roots are `2, 1` and
`3, 1`, it is `2^K/3^m = e^Λ` (`family_cycle_light`). At every prime level `p ≠ 2, 3` the two families are `B(2)` and `B(3)`, with
one mass (`brandt_cycle_class`), and the integrality of the degeneracy maps is the tree's
`modularCurve_heckeAlphaCIntegral_unconditional`, `modularCurve_heckeBetaCIntegral_unconditional`, so the statement has no hypothesis
(`brandt_cycle_class_unconditional`).

**What it gives.** `RH.Collatz.wave_cycle_turn` with Ramanujan proved instead of assumed: on the Brandt graphs of every level the
light sees a cycle as the heat `e^Λ` and every pattern sees it as a turn. The gap of the cycle, light's class against the patterns'
circle, is `e^Λ − 1`.

**What it does not give.** A floor for that gap. At a prime `ℓ` the floor `(√ℓ − 1)²` comes from `ℓ ≥ 2`, an integer; at a cycle
light's ratio is `2^K/3^m`, which comes within `e^{0.0136}` of 1 at the comma `(19, 12)` (`RH.FifthsCircle.comma_log_bounds`). The
floor is the lower bound for `Λ`, still open.

**What it teaches.** The tree's gaps are Ramanujan (the patterns on the circle) plus integrality (light at an integer at least 2).
A Collatz cycle keeps the first at every level and loses the second: its light sits at the ratio `2^K/3^m`.

**Triviality.** `family_cycle_turn` is `lam_sq_le_of_ramanujan_vendored` twice composed with `rootClass_norm_of_ramanujan`;
`family_cycle_light` is Ward and `rootClass_flat`. The content is that the Brandt eigenvectors of every level carry Ramanujan at 2
and 3 at once, with one mass, so the cycle's class is a turn there with nothing assumed.

## 81. The floor of a cycle's gap from integrality, on the icosian tower, 2026-12-27

Tom: "now get the floor for the gap from the icosians". `Vendor/Whole/Dec27/Collatz/CycleFloor.lean`, `RH.Collatz`, 6 theorems with `#print axioms`, standard axioms, built under memguard.

**What was there.** The icosian tower (`Vendor/Whole/Nov21/IcosianTower/IcosianTower.lean`): `towerRung λ n = dk λ 2 (2·5ⁿ)`, the
rung at the inert prime above 2 of floor `n`; `pw_eq_dk` (the rung is the power sum of the roots); `towerRung_sq_le` (Ramanujan on
every floor). The cycle's gap `e^Λ − 1` (§80) and its abc floor (`logForm_abc`, §69).

**The join.** The light at 2, `λ = 3` with roots 2 and 1, is carried to `2^{2·5ⁿ} + 1` (`tower_light`); the patterns stay inside
`2·2^{5ⁿ}`; the tower's gap `(2^{5ⁿ} − 1)² ≥ 1` stands on `2^{5ⁿ}` being an integer at least 2. For a cycle the same integrality:
`2^K ≠ 3^m` (`two_pow_ne_three_pow`), so `|2^K − 3^m| ≥ 1`, the gap is at least `3^{−m}` (`gap_floor`), and
`|K log 2 − m log 3| ≥ 1/max(2^K, 3^m)` (`logForm_floor`). On floor `n` the roots are raised to `d = 2·5ⁿ`, the class is `e^{dΛ}`
(`logForm_mul`), and its gap is at least `3^{−dm}` (`tower_gap_floor`).

**What it gives.** The floor that integrality gives: Liouville's, a loss of `2^{−K}`.

**What it does not give.** A better floor. On every floor of the tower the integer floor is the same 1, so the tower raises the
gap and its floor together and gains nothing. The tree's abc floor `e^{−δK}` (`logForm_abc`) is better than this for every
`δ < log 2`; Baker's loses a power of `K`. Neither comes from integrality in a fixed field.

**What it teaches.** The tree's gaps stand on integers: `(√N − 1)²` with `N ≥ 2`. A cycle's light is the ratio `2^K/3^m`, and its
integer is the numerator `2^K − 3^m`; that integer gives the cycle a floor, Liouville's, and no more.

**Triviality.** `gap_floor` and `logForm_floor` are `|2^K − 3^m| ≥ 1` with `1 + x ≤ e^x`; `tower_light` is `pw_eq_dk` at the roots
2, 1. The floor is the trivial one, said so here.

## 82. Orbits and spins: the lightest closed orbit has four links, and where one orbit at a time stops, 2026-12-27

Tom: "there is no wave down here is all plank orbits spins think about that", "likely.a prime number", "the primes pile up to glueballs.. because the twist, zoom up", "trust me chase this.. I can see it". `Vendor/Whole/Dec27/PrimeOrbits/{LinkCount, SliceOrbits, OrbitMass, FirstOrbit, Kinetic}.lean`, `RH.PrimeOrbits`, 98 theorems with `#print axioms`, standard axioms.

**What was there.** ym_gap's `LinkCount` (2026-11-21): a word on `k` links contracts by the one-link letter to the power `k`, with the Doeblin letter; it names as missing Gauss's law on the count ("a gauge-invariant function of zero mean has every part on at least four links ... needs the girth") and the sharp letter. `PlaquetteLetter.kinetic_plaquette`: the plaquette is an
eigenfunction at `letter⁴`. `LetterFlip.letter_through_potential`: the second eigenvalue of `D K D`, for abstract operators. In the tree: `RH.OneLinkSphere.linkKer_hasRatio_exact`, `act_linkKer_chiC` (one link, exactly), `RH.SpectralWeight.act_of_average` (time links to 1), `RH.CentreFlux` (the flip).

**The state without waves.** A state of a time slice is a set of links that carry spin, `(N − 1)/2` with `N` states. The empty link is `N = 1`; the first above it is `N = 2`, spin ½, at the cost `E₂ = −log(I₂(β)/I₁(β))`. A turn of the gauge at one vertex says a spin line cannot end there (`leaf_zero`). So the lines close, and on a slice of side at least 4 fewer than
four links always leave an end (`exists_leaf`).

**What is proved,** for the part of a time step that turns the links, `SU(2)`, every `β > 0`, every volume `L ≥ 4`:
- **`first_orbit`**: above the empty slice there is nothing below `4 E₂`, and the plaquette is there, exactly.
- **`steps_loop`**: every closed orbit that uses no link twice has exactly the mass `length × E₂`.
- **`first_twist`**: a state that is odd under the centre flip carries spin across every layer, so it costs at least `L · E₂`, and the straight line around the torus costs exactly that.
- **`kinetic_eq`**: this is the kernel of the time plaquettes in the tree's own transfer operator, on gauge invariant functions, up to the factor `Λ = (e^{−β} Z_β)^{3L³}`.

**Where it stops.** The full step is `T = D K D`, `D` the weight of the spatial plaquettes. Every state above the vacuum still has `λ₁ ≤ Λ e^{−4E₂}` (`excited_le`). So (`mass_ge`)
`log(λ₀/λ₁) ≥ 4E₂ − log(Λ/λ₀)`, and `log(Λ/λ₀) ≥ 0` (`vacuum_le`) is what the spatial plaquettes take from the vacuum itself. To first order in `β` it is `3βL³`: one unit for each plaquette of the slice. The orbits are right one at a time; the vacuum is full of them, and its share grows with the volume. (At strong coupling §99 gets past this: the share has to be paid on one box only.)

**The primes.** An orbit that turns straight back cancels, so from each link there are `2·3 − 1 = 5` ways on, a prime. Prime orbits are the primitive closed ones, and their product `∏ (1 − z^ℓ)^{−1}` piles up at `z = 1/5`. Read with `z = u(β)^t` for `t` time steps, against the measured deconfinement couplings of `SU(2)` (literature values):

| `t` | `u(β)^t = 1/5` at `β` | measured |
|---|---|---|
| 1 | 0.822 | 0.873 |
| 2 | 2.088 | 1.880 |
| 3 | 3.159 | 2.177 |
| 4 | 4.150 | 2.299 |
| 8 | 7.93 | 2.51 |

At one step it is within 6 per cent. From two on it fails, and the way it fails is `mass_ge`: the prediction grows in proportion to `t`, the measured coupling like `log t`. At `β = 2.5` the measured scalar glueball is `a·m = 0.707`, against `4E₂ = 2.715`. The tree of reduced paths has the gap `(√5 − 1)² = 6 − 2√5 = 1.528`; the slice itself, where plaquettes close the paths, does not.
The prime of arithmetic does not come out as a mass: `log 3/log 2 = 1.585`, against `2⁺⁺/0⁺⁺` = 1.415 measured for SU(2) and 1.437 for SU(3) (Athenodorou and Teper, Table 34; first written here as 1.45, from memory). (What the primes do count is the number of states `N` on a link, so the spin `(p − 1)/2`: §94.)

**What it teaches.** With no waves the discrete masses are exact: a length times a spin. The gap of the full theory is then one comparison, of the vacuum's own orbits with those of the vacuum with one more in it. Any proof has to divide the second by the first before the volume enters.

**Triviality.** `count_links` is Pythagoras link by link; `steps_loop` is one letter per link; `mass_ge` is the min–max argument with the logarithm taken. The content is `exists_leaf` with `leaf_zero` (four), the layer argument in `twist_floor` (`L`), and the identification with the tree's kernel. The strong-coupling mass `4E₂` is Kogut and Susskind's; what is new here is that at the kinetic level it is a theorem at
every coupling and volume. The mass gap is not proved.

## 83. The `m = 4` canonical form on the blocks: the moment point inside the cyclic polytope, 2026-12-27

Tom: "do the m = 4 canonical form on the blocks too then commit and push". Lean:
`Vendor/Whole/Dec27/SyntheticRR/BlockCanonicalFour.lean`, `RH.SyntheticRR.BlockCanonicalFour`, 13 theorems, 10 with
`#print axioms` (`Axioms/BlockCanonicalFour.lean`), standard.

**The object.** At `k = 1`, `m = 4` the amplituhedron of `n` points is the cyclic polytope `C(n, 4)` in `ℙ⁴`. On a block the points
are `Z_j = (1, t_j, t_j², t_j³, t_j⁴)` at the ordinates of a piece and `Y = Σ_j w_j Z_j` is the window's moment vector. The tree had
no `m = 4` canonical form (`RH.PositiveGeometry` lists it under "Not here"); it is defined here as the BCFW sum
`Σ_{i, j} [0, i, i+1, j, j+1]` of the simplex forms `⟨abcde⟩⁴/(⟨Yabcd⟩⟨Ybcde⟩⟨Ycdea⟩⟨Ydeab⟩⟨Yeabc⟩)` (`canonical4`).

**Brackets.** `⟨Z_a … Z_e⟩` is the Vandermonde `V₅` (`br5_mz4`, Mathlib's `det_vandermonde`); the bracket is linear in its first
row (`br5_sum`, from `det_updateRow_add`, `det_updateRow_smul`), so `⟨Y Z_a Z_b Z_c Z_d⟩ = V₄(t_a, …, t_d) Σ_l w_l ∏_x (t_x − t_l)`
(`br5_moment`, `V5_factor`): a facet bracket is the moment of the quartic vanishing at its four zeros.

**Gale's evenness on a block.** The facets of `C(n, 4)` are `{i, i+1, j, j+1}`, cyclically. For an inner facet the quartic
`(t − t_i)(t − t_{i+1})(t − t_j)(t − t_{j+1})` is `> 0` at every other zero, because no zero lies inside either pair (`facet_pos`); for a
facet through the closing pair `{N, 0}`, in the cyclic order, `V₄ < 0` and the quartic `≤ 0` at the zeros (`wrap_facet_pos`). With five
or more zeros, positive weights (a block weight is OpenAI's multiplicity, `≥ 1`, times `ĝ(γ)²`), every facet bracket is `> 0`: **the
window's moment point lies strictly inside the cyclic polytope of its zeros** (`block_facet_pos`, `block_wrap_facet_pos`), the `m = 4`
form of `BlockCanonical.edge_pos` and `close_pos`.

**Five zeros.** Each facet bracket keeps one weight, `⟨Y (all but x)⟩ = w_x V₅`, so the canonical form is `1/(w₀ w₁ w₂ w₃ w₄ V₅)`
(`canonical4_five`), `> 0` on a block (`block_canonical4_five_pos`).

**What it teaches.** At `m = 4` the facets of the amplituhedron are the quartics vanishing at two pairs of consecutive zeros, and
Gale's evenness condition, which picks them out among all four-sets, is the condition that the quartic does not change sign at the
other zeros. The ordering of the real zeros of `L(ρ_ψ, s)` is what puts the window's spectral measure inside the cyclic polytope.

**Not proved: positivity for six or more zeros.** The BCFW terms take both signs at moment points (computed: 726 of 2459 terms
negative over random pieces of 6 to 9 nodes), so positivity needs a triangulation of the dual polytope, as `fan_eq_dual` was at
`m = 2`. Computed in Sage, not proved: the pulling triangulation of the dual from the facet `{0, 1, 2, 3}` gives the BCFW sum exactly at
`n = 6, 7` with every term positive inside, with `6`, `17`, `34` simplices at `n = 6, 7, 8`. A proof for every `n` needs that
triangulation in closed form, or the projection formula `Ω₄ = Σ_v (⟨Z_v F₀⟩/⟨Y F₀⟩) Ω₃(P/v)` with the vertex figures, which on the
moment curve are rational normal curves of degree `3`.

## 84. The `D₄`-frames of `E8 ⊕ E8` and `D16⁺`: (S) proved, `CountCL` is the Ikeda input alone, 2026-12-27

Tom: "Do the D₄ count", "Count D₄ frames in E8⊕E8 and D16⁺ in Lean; Ikeda stays cited". Lean:
`Vendor/Whole/Dec27/EichlerProof/{D4Count,D4E8E8,D4D16,D4Theta}.lean` (6 + 25 + 42 + 6 theorems; `D4D16` written by an agent
and read here), `RH.EichlerProof`, standard axioms.

**What was there.**
- `RH.WittRoots.AutE8` (`AutE8Coords`, `AutE8Data`, `AutE8Checks`, `AutE8`): `E8 ⊕ E8` as `ℤ⁸ × ℤ⁸` with `bZ = E₈ ⊕ E₈`; the
  240 roots `R240` of each block (`root_split`, `mem_R240`); `emb`, `toR`, `mem_e8e8R`; reflections, the swap, `stabZ`, `Reach`;
  the certified paths `paths8 k` with `ends k`, `chain k`, `reach_path`. Behind `level_zero` and `level_lo 1`: every root is
  reached from the first simple root, and every root adjacent to it from the second, fixing the first.
- `RH.WittRoots.D16Aut` (`AutD16.lean`): the frame `Fm`, `f_{2a} = e_{2a} ± e_{2a+1}`, in which `D16⁺` is the standard model.
- `RH.WittSixteen.roots_480_of_goodLat`; `RH.CodeLadder.d16Gen`; §70's `rFrames`, `cartanD4`, `ThetaFourDiffers`,
  `SchottkyEigen`, `countCL_of_schottky`, `schottkyEigen_iff_rankOne`.

**The joins.**
- *The generic count* (`cnt4_sum`, `comp_eq_sum`, `cnt4_eq`, `comp_equiv`, `adjN_equiv`, `rFrames_eq_cnt4`). The `D₄`-frames
  of a lattice are those of its roots. If bijections of the roots keeping the form carry one adjacent pair to every other,
  they number `|R| · |N(x₀)| · m(x₀, x₁)`, where `m` counts the completions of one pair.
- *`E8 ⊕ E8`* (`exists_aut_pair`, `adj_c0`, `comp_c0c1`, `rFrames_e8e8_D4`). The tree's paths give transitivity on roots and
  on adjacent pairs; each real isometry acts on `ℤ⁸ × ℤ⁸` (`eqvZ`). The kernel counts 56 and 270 at the first two simple
  roots give `480 · 56 · 270 = 7257600`.
- *`D16⁺`* (`roots_d16_std`, `aut_pair_D`, `adj_std`, `comp_std`, `rFrames_d16_D4`). `Fm` maps the 480 vectors `±eᵢ ± eⱼ`
  into the roots of `latA d16Gen`: mod 2, `Fm(±eᵢ ± eⱼ)` is a sum of consecutive rows of `d16Gen`. There are 480 roots, so
  this is onto. Signed permutations give transitivity on adjacent pairs, and `480 · 56 · 78 = 2096640`.
- *(S) and `CountCL`* (`thetaFourDiffers`, `theta_D4_difference`, `countCL_of_ikeda`, `countCL_iff_schottkyEigen`,
  `countCL_iff_rankOne`, `rankOne_three_value`). The difference is `5160960 = 2⁷ · 8! = |W(D₈)|`. So `CountCL` for the
  lattices' own counts is equivalent to `SchottkyEigen`. As a count, it says the rank-one frames of Gram `p²D₄` of
  `E8 ⊕ E8` exceed those of `D16⁺` by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵) · 5160960`. At `p = 3` this excess is
  `61848944640`, a theorem.

**Not here.** `SchottkyEigen` at `p ≥ 5`, the Ikeda lift of `Δ` to degree 4 (Chenevier–Lannes), stays cited. The rank-one
frames of Gram `p²D₄` are not counted directly at any `p ≥ 5`.

**What it teaches.** Both lattices have 480 roots and 56 neighbours per root. They separate at the second step, in how
many ways an adjacent pair of roots completes to a `D₄`: 270 against 78. `270 = 27 · 10` is `E₇`'s 27 and `E₆`'s 10. `78`
is `26 · 3`. Per adjacent pair the gap is `270 − 78 = 192 = |W(D₄)|`. So the `D₄` difference is
`480 · 56 · |W(D₄)| = 5160960`, which is also `|W(D₈)|`.

**Triviality.** The counts are of the actual frames `rFrames`, with Gram matrix `cartanD4`, and both agree with the record's
independent Sage values. The transitivity comes from the tree's certified paths and from explicit signed permutations. The
kernel `decide` runs only at one pair, over the 480 roots.

## 85. Alpöge's `Row0b` restated on his own files, his places are OpenAI's, and his representations are OpenAI's pure realizations, 2026-12-27

Tom: "do you need all of it? shouldnt don't we have this already", "can't you read it on asterism and see the graph on how it
owrks", "Restate Row0b / Port Row0b's statement only; prove its output plus three named inputs gives IsPure".
`Vendor/Whole/Dec27/GLnPolarized/{AlpogeDictionary, AlpogeBridge}.lean` (`RH.GLnPolarized.Dict`, `RH.GLnPolarized.Alpoge`), 18
declarations with `#print axioms` (`Axioms/AlpogeBridge.lean`), standard axioms; Alpöge's cone in `Ports/AlpogeRow0b`
(`intake/raw/plans_2026-12-27/row0b_port/`).

**What was there.** §66 left the realization as a hypothesis and noted that Alpöge's `Row0b` states it over CM fields with "its
tree not on disk". grh-compact's `sphericalCompat_std` (`Ports/GrhCompact`) was in the tree: Galois representations for definite
`U(n)` with `WeilData`, no purity. Alpöge's tree has a public exact copy (tamnd/riemann-lean @54f24d40, our pin). Read through
ASTERISM, `Row0b` is proved by Taylor's method: theta lifts, seeds from Hecke characters (class field theory, `GeoOne`),
congruences (`CongFinOdd`), trace limits (`LimWU4`, `JointApprox`), `CoreAll`, `Row0`. The proof is 66,168 modules; the
statement's cone, with `IsRecT` and `FrobEig`, is 3,437, and all of it builds here unchanged.

**The join.** The two trees read a place of `K` in its algebraic closure differently: Alpöge by a valuation subring over a
height-one prime (`IsPlaceOver`, `Ine`, `IsFrob A (normV w)`), OpenAI by an absolute value over an `FPlace` (`Prolong`,
`Prolong.Inertia`, `Prolong.Arithmetic`). `vsub P := {x | P.abs x ≤ 1}` makes them one: its valuation and `P.abs` are below one at
the same points (`valuation_le_one_iff`, `valuation_lt_one_iff`), it lies over `v` (`isPlaceOver_vsub`), `normV = q`
(`normV_eq_q`), and OpenAI's decomposition, inertia and arithmetic Frobenius are Alpöge's (`mem_dec_of_decomposition`,
`mem_ine_of_inertia`, `isFrob_of_arithmetic`; for the standard frame `standard_isFrob`, `standard_mem_ine`). On that dictionary,
`isPure_of_frobEig`: a continuous `r` whose Frobenius polynomials are `∏ (X − b)` with inertia trivial (his `FrobEig`) at almost
all places, roots pure, integral and with power sums in one number field, traces in a finite extension of `ℚ_ℓ`, has contragredient
`IsPure (standard K)`. `row0b_isPure` applies it to the `r` of `Row0b`; `PropsB` gives the continuity.

**The inputs, corrected from three to five.** Purity (Ramanujan; his literature form `GaloisRepOfPolarizedCuspidal` carries it
as `IsGalRepOf.pure`), integrality and one number field (BLGGT), and two the statement of `Row0b` does not reach: `FrobEig` at the
unramified places (his `UpperTheory.Gal.SV.frob_of_props_alt`, from `PropsB recT`, `Hypotheses'` and the Satake parameters, not
ported) and the trace field (Baire, for OpenAI's `Weak`).

**What it teaches.** Taylor's method builds `r` from congruences and limits of traces, which see the Frobenius polynomials modulo
`l^k` and never the size of a root. So `PropsB` has no purity field, and the construction cannot give one: purity
is Ramanujan, and it is the one input that §66's right half of the strip uses (integral roots of size `q^{w/2}` are what OpenAI's
pole theorem eats). The two trees agree on everything else at a place: inertia and Frobenius are the same inequalities, one in a
valuation, one in an absolute value.

**Not trivial.** `IsPure` is OpenAI's structure on `FPlace K` and `Prolong.canon`; the hypotheses are Alpöge's on height-one
primes and valuation subrings, and the content is the dictionary. The hypotheses are satisfiable (`r = 1`, `B` all ones, `w = 0`).

---

## 86. Which levels of the Grassmannian are curved and which is flat, and a test on the scalar glueballs, 2026-12-27

Tom: "there is also 3 generations of glueballs so likely same fundmental do we know on the amplitude hedron which levels of defects and their flatness".

**The levels, in Lean already.** The cluster lattice of `Gr(3, n)` (`RH.GrassmannCluster.ladder_base`, `ladder_step`, `ladder_det_mod6`): `A₂, D₄, E₆, E₈` at `n = 5, 6, 7, 8`, determinants 3, 4, 3, 1, all positive; at `n = 9` `E₈` with two flat directions, determinant 0; at `n = 10` `E₈ ⊕ U ⊕ U`, two negative directions. Then every six particles add `E₈ ⊕ U ⊕ U`. The first three that are not a `Gr(2, n)`
in disguise are `D₄, E₆, E₈`. On the amplitudes' own `Gr(4, n)`: `E₆` at seven particles (`gr47_typeE6`), flat at eight, `E₇` with two flat directions (`gr48_elliptic_E7`). For the polygons, `Gr(2, n)`, the total defect is `6 − n` (`RH.PositiveGeometry.total_power`, `total_power_eq_excess`): the pentagon has 1, the hexagon is flat. The lens that closes the regular `n`-gon is
`2cos(π/n)` (`regular_bench`), its short diagonal over its side: `φ` at five (`golden_bench`), `√3` at six. This is the lattice of the coordinates. For the boundary strata of the amplituhedron the tree has no curvature.

**The test (numbers, not Lean).** ym_gap's glueball notes (2026-11-23) had SU(2)'s `0⁺⁺*/0⁺⁺ = 1.620(14)` at `φ` and SU(3)'s `1.720(16)` at `√3`, both seen after reading. In the order of the defect that is SU(2) on the pentagon and SU(3) on the flat hexagon, so SU(N) on the `(N + 3)`-gon: `2cos(π/(N + 3))`, no free number. Written down before the other finite groups were read (the large-`N` value, 1.903, had been seen); then
Athenodorou and Teper, arXiv:2106.00364, Tables 34 and 35:

| N | measured | rule | off by |
|---|---|---|---|
| 2 | 1.620(14) | 1.618 | seen before |
| 3 | 1.720(16) | 1.732 | seen before |
| 4 | 1.781(24) | 1.802 | −0.9σ |
| 5 | 1.803(24) | 1.848 | −1.9σ |
| 6 | 1.941(27) | 1.879 | +2.3σ |
| 8 | 1.894(28) | 1.919 | −0.9σ |
| 10 | 1.931(48) | 1.942 | −0.2σ |
| 12 | 1.877(33) | 1.956 | −2.4σ |

`χ²` 16.0 on the six unseen, `p = 0.013`; 16.7 on all eight. With two fitted numbers `a + b/N²` gives 24.5 on 6 degrees and `a + b/N` 14.5. Errors combined as if independent.

**What speaks against it.** A smooth curve does as well. The rule goes to 2 at large `N`; the authors extrapolate to `5.845(50)/3.072(14) = 1.903(18)`. Its expansion has odd powers of `1/N`, and the pure gauge theory has even ones. Nothing derives it. The third state of the channel is no fixed ratio: 1.994, 2.167, 2.293 for `N` = 2, 3, 4, and the authors read it as part of the `4⁺⁺`.

**Three generations.** The tables do not stop at three: SU(4) has a fourth state in the scalar channel at 7.73(8). One fundamental is what §82 proves at the kinetic level, every orbit made of the same spin-½ link: lengths 4, 6, 8, so `1 : 1.5 : 2`, against `1 : 1.620 : 1.994` in SU(2). The middle one is 8.5σ off.

**What it teaches.** If the rule is right, flat is SU(3), and the rung is set by the group and not by the coupling. The next check is one the rule has to state first: the same polygon for a second channel. (Done in §87: it fails for spin 2.)

## 87. The polygon rule fails for spin 2; what the channels share is a step in mass squared, 2026-12-27

Tom: "Same polygon", to scoring spin 2's second state over its first on the `(N + 3)`-gon (the test asked for in §86). Numbers, not Lean; the same tables (Athenodorou and Teper, arXiv:2106.00364, Tables 34, 35, 38). The spin-2 rows had been printed with the scalar ones before the rule was applied to them; the rule was not changed.

| N | `2⁺⁺*/2⁺⁺` | rule | off by |
|---|---|---|---|
| 2 | 1.350(12) | 1.618 | −22σ |
| 3 | 1.387(10) | 1.732 | −34σ |
| 4 | 1.412(10) | 1.802 | −41σ |
| 5 | 1.409(11) | 1.848 | −39σ |
| 6 | 1.398(17) | 1.879 | −28σ |
| 8 | 1.416(20) | 1.919 | −25σ |
| 10 | 1.430(21) | 1.942 | −24σ |
| 12 | 1.444(16) | 1.956 | −32σ |

**So the polygon is not a property of the group.** The scalar match of §86 stands alone, with nothing behind it, and is to be read as a coincidence unless something derives it.

**What the channels share (seen after the tables).** The step in mass squared from the first state to the second, in units of the string tension `σ`:

| channel | SU(2) | SU(3) | large N |
|---|---|---|---|
| `0⁺⁺` | 23.2(5) | 22.7(5) | 24.7(6) |
| `2⁺⁺` | 23.5(9) | 22.1(6) | 22.2(5) |
| `0⁻⁺` | 27.8(2.5) | 25.3(2.0) | 27.5(1.0) |
| `2⁻⁺` | 23.4(1.3) | 27.0(1.7) | 26.6(1.0) |
| `1⁺⁻` | | 24.4(1.1) | 22.7(9) |

A closed string has `8πσ = 25.1`, which is textbook. The step is near one value and not equal: one number for the scalar and the tensor over the eight groups gives `χ²` 56 on 15 degrees. The scalar's step alone predicts the tensor's second state within 3.3 per cent in every group. It also says where the scalar's rise with `N` comes from: the ratio is `√(1 + step/M²)`,
the step hardly moves, and the ground state falls from 3.78 to 3.1.

**What it teaches.** If there is one thing under all the glueballs, it is seen in the difference of squares and not in the ratio: the tension of a closed line. That is the orbit of §82 with a tension in place of a cost for each link.

## 88. A closed line with a tension breathes in steps of `8πσ`: proved, and tested in 2+1 dimensions, 2026-12-27

Tom, to the shared step of §87: "chase it it's likely right". `Vendor/Whole/Dec27/ClosedLine/Breathing.lean`, `RH.ClosedLine`, 20 theorems with `#print axioms`, standard axioms.

**What was there.** `RH.PrimeOrbits.steps_loop` (§82): an orbit weighs its length. `RH.BerryKeating.bk`: the zoom `r f' + f/2`. (First written here: "no oscillator on the half line, no string". Wrong, from a search that was cut off. The oscillator with its ladder, the string tension and the prime's hole were all there: §89.)

**What is proved,** for a circle of radius `r` that weighs `2πσr` and stays a circle:
- **`en_sq`**: `M² = p² + (2πσr)²`, from the Lagrangian of a relativistic line.
- **`action_eq`**, `bohr_step`: one breath has the action `M²/(4σ)`, so whole steps of `2π` are steps of `8πσ` in `M²`.
- **`Eig.up`**: as an operator, `M² = −d²/dr² + g/r² + (2πσ)²r²`; the zoom, corrected by `r²`, carries a state at `M²` to one at `M² + 8πσ` (`up_eq_bk`). The number `g` is the spin and the dimension (`reduce`) and does not enter the step.
- **`tower`**, **`breathing`**: a state at `2πσ(2l + d) + 8πσn` for every spin `l`, dimension `d`, `n = 0, 1, 2, …`; **`on_tower`**: in a class of states closed under the step down, with no `M²` negative, there is nothing else.

**The test.** The step does not depend on the dimension, so it was fixed at `8π = 25.13` (in units of `σ`) for gauge theory in 2+1 dimensions before its table was read (Athenodorou and Teper, arXiv:1609.03873, Tables B3 to B12; a loose memory of older scalar values for SU(2) and large `N` was the only thing known). Steps in `M²/σ` at large `N`:

| channel | first to second | second to third |
|---|---|---|
| `0⁺⁺` | 22.8 | 21.7 |
| `0⁻⁻` | 23.5 | 22.8 |
| `0⁻⁺` | 21.1 | |
| `0⁺⁻` | 26.1 | |
| `2⁺⁺` | 23.1 | 21.0 |
| `2⁻⁺` | 24.0 | 22.7 |
| `2⁻⁻` | 24.4 | 22.8 |
| `2⁺⁻` | 25.1 | 25.4 |

Over spins 0 and 2 and the seven groups SU(2) to SU(16): 52 first steps, mean 23.7, spread 7 per cent (the step in `M` itself spreads 22 per cent); 47 second steps, mean 22.7, spread 15. With `8π` and nothing fitted the second state follows from the first within 3.2 per cent, 1.1 on average. In 3+1 dimensions §87 has 21 to 29.

**What it misses.** The measured step is about 6 per cent short of `8π`, and `8π` exactly is excluded by the quoted errors. The neighbouring groups are nearly one theory, and in 2+1 dimensions `2⁺` and `2⁻` are one state twice, so the 52 are far from independent. **Spin 1 fails as stated:** at large `N` its first two states are nearly together, steps 1.4, 1.6, 6.5, 8.6. Every second state gives 23.6 to 27.6, as if two towers were interleaved; that reading was made after the fact.
The second step in `0⁻⁺` for SU(2) is 9.5. Where each tower starts is not given: a circle in a plane would start at `4πσ`, a mass of 3.54, and in 2+1 dimensions the scalar starts at 4.1 to 4.7.

**What is textbook.** That a closed string steps by `8πσ`, and glueballs as a circle of flux (Isgur and Paton). What is ours is the proof that the breathing alone gives it in every channel and dimension, by the zoom.

**What it teaches.** The shared thing is a tension. The orbits of §82 have one at every coupling, `RH.WilsonLoops.tension 1 (β/2)` (§89). What is open is the tension with the spatial plaquettes in, ym_gap's `VortexDecay.VortexArea`.

## 89. What was there: the orbit's tension, the prime's inner horizon, the oscillator, and the thesis's three glueballs, 2026-12-27

Tom: "you should read more you've compacted andlost what we have here". §82, §86 and §88 were written without opening the files below. `Vendor/Whole/Dec27/ClosedLine/Tension.lean`, `RH.ClosedLine`, 19 theorems with `#print axioms`, standard axioms; it proves the joins by name.

**The tension.** `RH.WilsonLoops.tension`, `wilson_area_law_exp` (Dec 18); `RH.HeckeCoupling.tendsto_tension` (Dec 24). The cost `E₂` of a link in §82 is `σ₁ = tension 1 (β/2)`.
- **`orbit_sweeps`**: `n` links carried through `t` steps are multiplied by `e^{−σ₁ n t}`; `orbit_eq_wilson_loop`: that is the planar Wilson loop through `n t` plaquettes. The sheet an orbit sweeps obeys the area law, exactly, at every coupling, for the part of the step that turns the links.
- **`orbitMass_weak`**: `β · orbitMass β → 6`. §82 gave `6/β` as an approximation.

**The prime's hole.** `RH.PenroseProcess.wilson_factor_eq_spin` (Dec 24), `RH.PictureJoins.inner_omega_eq_wilson` (Dec 25). At the bridge coupling of `q` a link's weight is the spin `2√q/(q + 1)` of the hole of `q`, which is the rate `Ω₋` at which its inner horizon turns, and the cosine of ym_gap's `WickAngle`.
- **`orbit_inner_horizon`**: one step multiplies an orbit of `n` links by `Ω₋ⁿ`. `orbitMass_prime`: the lightest weighs `4 log((q + 1)/(2√q))`.
- **`pile_up_iff`**: the pile-up of §82, five ways on against the cost of a link, happens exactly for `q ≤ 49 + 20√6 = 97.98`: the primes up to 97 (`pile_up_97`, `not_pile_up_101`). It is one step of time and no spatial plaquettes, as there.

**The oscillator.** `RH.GravityLaw.RootIILimit.Heat` (Dec 25): `ground`, `psi_ladder`, `pair_law`. **`up_eq_two_quanta`**: one breath of §88 is that file's raising operator twice: a pair of quanta. `gnd_eq_ground`.

**The physical tension.** ym_gap's `scratch_projection` (2026-11-23) measured how it runs: at `β = 2.5` the full theory has `σa² = 0.035`, where the orbit's own `σ₁` is 0.679. At weak coupling the first falls exponentially in `β`, the second like `3/(2β)`. `VortexArea`, open, is the first. `FoldCycle` has Tom's mechanism for a mass, that the perfect cycle makes none and the defect does, proved on `E₈` and open on the lattice.

**The three glueballs.** Tom's question of §86 was about these, and §86 did not open them: `GlueballSpectrum`, `CrystallographicRestriction3D`, `LeptonGlueballDuality` (thesis Lean, `intake/raw/thesis_lean_framework/Framework/YangMills/`), in the build as `Theorem_YM3`. `m = N Λ`, with `0⁺⁺` at 8 on the 4-fold, `2⁺⁺` at 11 on the 6-fold, `0⁻⁺` at 12 on the 5-fold, which does not tile; beside them electron, muon, tau; and `f₀(1500)` at 7 on the boundary of the 5-fold. In Lean the
integers are assigned (`glueballSource`), not derived. The thesis compared them with masses known to 50 and 120 MeV and all were within `0.5σ`. Against the tables of §86, which are ten times as sharp:

| ratio | rule | SU(2) | SU(3) | large N |
|---|---|---|---|---|
| `2⁺⁺/0⁺⁺` | 11/8 = 1.375 | 1.415(10) | 1.437(11), +5.7σ | 1.497(8) |
| `0⁻⁺/0⁺⁺` | 12/8 = 1.500 | 1.591(19) | 1.549(16), +3.0σ | 1.534(11) |
| `0⁻⁺/2⁺⁺` | 12/11 = 1.091 | 1.125(12) | 1.078(10), −1.2σ | 1.024(6) |

So for SU(3) the order is right and the ratios are right to 5 per cent, and as exact integers 8 : 11 : 12 is excluded (`χ²` 34 on 2 with the scale free). These tables have no quarks, so `f₀(1500)` is not in them.

**What it teaches.** The three pictures of today are one number. The cost of a link is a string tension, it is the turning of a prime's inner horizon, and the breath of the line is the pair of quanta of the tree's own oscillator. None of it needed a new object.

**Triviality.** The joins are substitutions: `orbit_hole` is `steps_loop` with `wilson_factor_eq_spin`. The matched coupling is defined by that number, as `SheetRoot.lean` says. The content is which files are the same file.

## 90. A linear form in two logarithms for 2 and 3, on clock determinants, 2026-12-27

Tom: "build the two-log bound on the clock determinants". `Vendor/Whole/Dec27/TwoLogs/` (`RH.TwoLogs`) and `Vendor/Whole/Dec27/Collatz/CycleTwoLogs.lean`; standard axioms, no `sorry`,
built under memguard. Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md`. `ZeroLemma.lean` and `Interpolation.lean` were written by
two Opus agents from the blueprint; not checked by a second reader.

**What was there.** No zero estimate, interpolation determinant or linear form in logarithms anywhere on disk (§69, §81). Used:
Mathlib's resultant (`Polynomial.resultant`, `exists_mul_add_mul_eq_C_resultant`, `resultant_eq_zero_iff`), Gauss's lemma
(`IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`), the maximum modulus principle, `Matrix.det_apply`, `Matrix.det_mul_column`,
`exists_linearIndependent`.

**The theorem.** For all `b₁, b₂ ≥ 1`:

  `|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`,   `L = max(41, ⌈log max(b₁, b₂)⌉)`   (`twoLog_lower`).

**The proof (Laurent's interpolation determinants).** The clock matrix `(r b₂ + s b₁)^k 2^{lr} 3^{ls}`, rows `k < K = 2000 L`,
`l < L`, columns on a grid of side `R = ⌊√(2KL)⌋ + ⌊√(K + L)⌋ + 2 ≤ 72 L`:
* *Zero lemma* (`zero_lemma`): no nonzero polynomial of bidegree `(< K, < L)` vanishes at `(r b₂ + s b₁, 2^r 3^s)` on the grid
  (coprime `b₁, b₂`, `R ≤ b₁`). Translations `P(X + i b₂ + j b₁, 2^i 3^j Y)` over a box of `R'² ≥ K + L − 1`; no irreducible but
  `Y` is invariant under a translation; a common factor of the box gives `R'²` distinct divisors (too many), none gives at most
  `2(K − 1)(L − 1)` common zeros by the resultant over `ℂ(X)` (too few). So the rows are independent, and a square minor has
  nonzero determinant (`exists_cols_det_ne_zero`).
* *Integer floor and factorisation*: the minor is an integer, so `|det| ≥ 1`; each entry is `b₂^k · w^k e^{l log 2 · w} · e^{−lsΛ/b₂}`,
  `w = r + s b₁/b₂` (`clock_entry_eq`).
* *Interpolation lemma* (`interpolation_det_le`, Laurent 1994): for entire `φᵢ` and points in `|z| ≤ r`,
  `|det φᵢ(ζⱼ)| ≤ (r/ρ)^{N(N−1)/2} N! Π sup_{|z| ≤ ρ} |φᵢ|`, proved by truncation with divided slopes, multilinearity and maximum modulus.
* *Perturbation* (`det_hadamard_sub_le`): the factors `e^{−lsΛ/b₂}` move the determinant by at most `N! Π cᵢ ((1 + δ)^N − 1)`.
* *Numbers* (`clock_core`, `twoLog_lower_of_core`): the analytic term is below `e^{−1}` (`analytic_exponent_le`, with `ρ = e² W`), so
  the perturbation carries half, `δ ≥ 1/(4NQ)`, and `|Λ| ≥ exp(−3·10⁶ L⁴)` (`perturb_exponent_le`).
* *The rest* (`Easy.lean`): `b₁ ≤ b₂` or `b₁ > 2 b₂` give `|Λ| ≥ 1/3`; `b₁ < 72 L` is Liouville's floor; the gcd divides out.

**On a Collatz cycle** (`cycle_least_twoLogs`): `3n₀ + 1 ≤ 2m · exp(3·10⁶ L⁴)`, `L = max(41, ⌈log K⌉)`. The least element of a cycle
is at most `m e^{C (log K)⁴}`, against `m 2^{o(K)}` from abc (§65, §69).

**What it does not give.** Baker's quality, a power of `B` (Baker–Wüstholz; Laurent–Mignotte–Nesterenko have `exp(−C (log B)²)`):
the perturbation here is crude, at the cost of two more powers of `log B`. And no cycle is excluded: the bound limits how high a
cycle sits, and nothing in the tree bounds the least element of a cycle from below.

**What it teaches.** The two clocks `2^{lr}` and `3^{ls}` on one grid: if `K log 2 − m log 3` were very small the integer
determinant would be the value of `N` functions of one variable at clustered points, too small to be a nonzero integer. The
zero lemma is what says it is nonzero, and it holds because no curve but `Y = 0` is fixed by the translations of
`G_a × G_m` the two clocks generate.

**Triviality.** The zero lemma and the interpolation lemma are the content; `Numbers.lean` and `Assemble.lean` are inequalities
with explicit constants. The hypotheses are met: at `L = 41`, `R' = 203`, `R = 2037` (the zero-lemma agent's check).

## 91. The Hodge hypothesis on the CM torus, with a CM element in Frobenius's place, 2026-12-27

Tom: "should this solve the hodge conjecture", "how would we use it torus,", "Write CMTorus HodgeHyp from eisForm_pos, Castelnuovo–Severi, t² ≤ 4N(φ) at ρ and i". `Vendor/Whole/Dec27/CMTorus/CMTorus.lean`, `RH.CMTorus`, 56 theorems with `#print axioms`, standard axioms.

**The first question.** No. The tree's files on "Hodge" (about 7,700) are the Hodge *index*, the sign of a form; the Hodge conjecture is the existence of cycles. The search found the conjecture's own objects in four places: Mathlib's `AlgebraicCycle` (definitions); GRR's rational Chow groups, Chern character and `GRR.grothendieck_riemann_roch` (`intake/raw/grothendieck_riemann_roch`); grh-compact's coherent Hodge cohomology, with cycle classes only for points and the diagonal (`exists_diagonal_class`, `kunneth`, `exists_diagonal_local_terms`); and the Weil intake's Betti cohomology of `Y(ℂ)` (`integralCohomologyFG_of_smooth_of_isProjective`, `artinComparisonAt_of_isProjective`). OpenAI's result 032 proves the rational Hodge conjecture for every CM abelian variety; its Lean (`OAI.AlgebraicGeometry.HodgeConjecture.MainSolution.hodge_conjecture_for_cm_abelian_varieties`, openai/math `0364b3e0`, found through ASTERISM) is not on disk. Missing before the conjecture can be stated on the tree's objects: the Hodge decomposition joining the Betti and the Hodge cohomology, the cycle class map in every codimension, and its surjectivity onto the rational `(p, p)` classes.

**Used by name.** `RH.PlaneJoins.RealPlane.{negR, hs, hodge_hs}`; `RH.WeilCS.{castelnuovo_severi_vendored, weil_bound_vendored}`; `RH.EisensteinTorus.{eisForm_pos, latQ_rho, rho}`; `RH.EisensteinCount.{pt, norm_pt}`; `RH.TorusJoins.{corner_rho, torusVec, constP, constQ}`; `RH.HeckeHoles.{kerrDelta, kerrDelta_hole, hole_no_horizon_iff, hole_extremal_iff, hole_two_horizons_iff}`.

**What was built.** The torus at `ρ` and at `i` is a CM elliptic curve: its periods are closed under multiplication (`period_mul_rho`, `period_mul_i`), and the degree is the norm of `ℤ[ζ₃]` (`deg_eq_norm`). On `E × E` the fibres and the graphs `Γ_α` span `NS ⊗ ℝ = (End E ⊗ ℝ) ⊕ U`, with the tree's `negR` of the degree as the form, and two graphs meet in `deg(α − β)`, the torus metric of `α − β` (`ns_graph_graph`, `graph_graph_eq_latQ`, `torus_metric_rho`). `real_nonneg_of_int_nonneg` turns `eisForm_pos` into the real positivity of the degree, and `hodge_hs` then gives the tree's `HodgeHyp` (`hodgeHyp_rho`, `hodgeHyp_i`) and `castelnuovo_severi_vendored` Castelnuovo–Severi. `weil_bound_vendored` at genus 1, with the graph of the identity as `Δ` and the graph of a CM element as `Γ`, gives `tr(φ)² ≤ 4N(φ)`: `(m + 2n)² ≤ 4(m² + mn + n²)` at `ρ`, `(2n)² ≤ 4(m² + n²)` at `i` (`trace_sq_le_rho`, `trace_sq_le_i`). Multiplication by a period is the tree's Hecke hole (`charpoly_hole_rho`); by the bound it is never sub-extremal (`not_two_horizons_rho`), and it is over-extremal exactly when the period is not real and extremal exactly when it is an integer (`overExtremal_iff_rho`, `extremal_iff_rho`, the same at `i`).

**What it teaches.** The tree uses the Hodge hypothesis one way, positivity to the Weil bound, and for Spec ℤ it is a hypothesis. On the tree's own torus at a CM corner it is a theorem from a lattice positivity the tree already had, and complex multiplication takes the place of Frobenius: the CM element's matrix is a Hecke hole, and the Hodge index says that no such hole is sub-extremal. The test runs the other way (`not_hodgeHyp_indefinite`, `not_weil_indefinite`): an indefinite form, a real quadratic multiplication, breaks the hypothesis and gives a sub-extremal hole. Over ℂ the over-extremal holes of a lattice are its CM elements, and the Hodge index is why.

**Triviality.** As inequalities it is elementary: Castelnuovo–Severi on `End(E) ⊕ U` is `deg ≥ 0`, and `4q − t² = 3m²` at `ρ`, `4m²` at `i`. `real_nonneg_of_int_nonneg` is a limit argument, not a restatement. The content is the model, four classes with the intersection numbers of `E × E` read off the torus metric. That `ns` is the Néron–Severi lattice of the surface is cited (`NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`), as is Lefschetz `(1, 1)`.

**Open joins named.** The Hodge locus of the Gowdy family (Picard number 3 off the CM points, 4 at them); the divisor classes of `Eⁿ` in codimension `≥ 2`; OpenAI's `HodgeConjecture` modules, which need a download.

## 92. The running of the tension is a running of holes; the Ricci flow until surgery, and what the cut keeps, 2026-12-27

Tom: "should be the running of the strong force", "its going to be ricci flow until surgery", and of 23, "they are special like 167". `Vendor/Whole/Dec27/ClosedLine/{Running, Surgery}.lean`, 22 theorems with `#print axioms`, standard axioms.

**What was there.** The running: ym_gap `MixingExponent.running_at_cutoff`, `RicciFlow` (`hatBeta_coarse`: one block step toward the coarser lattice is the Ricci flow of the group's metric, for the leading term; `flow_extinction`), `scratch_projection` (the planar coupling of a 4D loop, measured); in the tree `RH.HeckeCoupling.tendsto_tension`, `RoundThree.lean`, `BlockedLength.lean`. The surgery: thesis chapter 4,
§4.6.6 and §4.6.7 (`intake/raw/thesis_other/04_substrate/chapter_2026-11-18.md`), receipts 121 to 135; `RH.MonsterFlip.golden_flipOdd167`. The thesis's `Λ_QCD = 212.6 MeV` "from the q = 2 to q = 3 running" is quoted in ten files on disk as a number; no derivation of it was found there.

**The running, in Lean** (`Running.lean`). A tension `s` in lattice units is that of exactly one planar theory, at the coupling `eff s` (`exists_eff`, `eff_anti`). `s · eff s → 3/2` (`eff_weak`). **`eff_runs`**: if the tension falls like `K e^{−cβ}`, that coupling grows like `(3/2K) e^{cβ}`. `eff_hole`: at the tension of the hole of `q` it is the bridge coupling of `q`. So a scale is a hole. **`below_two`**: below
`log(3/(2√2)) = 0.0589` the hole is that of no `q ≥ 2`. The fall of the tension is a hypothesis there, not a theorem.

**The same in numbers.** Tensions of SU(2) from Athenodorou and Teper, arXiv:2106.00364, Table 12:

| `β` | `σa²` | the orbit's own | planar coupling | `q` of the hole |
|---|---|---|---|---|
| 2.299 | 0.134 | 0.736 | 11.7 | 2.88 |
| 2.371 | 0.083 | 0.714 | 18.6 | 2.28 |
| 2.427 | 0.056 | 0.699 | 27.1 | 1.97 |
| 2.509 | 0.032 | 0.676 | 47.5 | 1.66 |
| 2.60 | 0.0176 | 0.653 | 85.6 | 1.46 |
| 2.70 | 0.0094 | 0.629 | 160 | 1.32 |
| 2.80 | 0.0052 | 0.607 | 287 | 1.23 |

`q` runs down from near 3 and passes 2 at `β = 2.42`. The coupling grows like `e^{6.0 β}` at the fine end and `e^{6.4 β}` over all; one loop has `6π²/11 = 5.38`, two loops about 5.1. The known slow approach to scaling of this action.

**Two flows, and only one has a surgery.** The group's: `SU(2)` is a round sphere, it shrinks evenly to a point, and there is no neck. The one on the fifteen classes at 167: the normalised Ollivier–Ricci flow, by the thesis's computation, pinches four edges, `0–1`, `2–11`, `9–12` and `7–8`, and leaves twelve classes and three single ones, `15 = 12 + 3`, from every start that was tried; the twelve end at one constant negative curvature, −0.2176.
Nothing in Lean ties the two flows together; ym_gap's `ClassRicciModel` is where that would go, and it is open.

**What the cut keeps, in Lean** (`Surgery.lean`). **`golden_survives`**: the golden pair of 167 is the plane odd under the flip, the flip fixes the three classes that are shed, so the pair passes the cut unchanged. **`golden_is_the_edge`**: take away the fourth edge as well, `7–8`, and on that plane `B² = 1`: the eigenvalues are `1` and `−1` and `φ` is gone. The golden ratio at 167 is one edge, the one that the flow pinches inside the core.

**23 and 167.** The thesis has the list: below 1000 the golden factor divides the characteristic polynomial of `B₂(p)` at `p` = 23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677. The first with a negatively curved end is 107; 23 is before it, 167 after. **`golden_lost_23`**: at 23 there is no flip, the pair is spread over all three classes, and cutting any one of them destroys it. So they share the pair and differ in what the surgery does to it.

**The gap through the surgery,** from receipts 135 and 135b, computed: the distance from the top to the second eigenvalue goes `0.361 → 0.721` at the cut and `0.880` at the end of the flow. The distance to the largest of the others in size goes the other way, `0.361 → 0.103 → 0.059`: the lowest eigenvalue is driven toward `−3`, the mirror of the light.
That a gap survives surgery in general is not proved: the thesis's Lean has it as an axiom of type `True` (`perelman_surgery_monotonicity`, not in the built tree), and the chapter withdraws the chain that was to give it.

**What it teaches.** The strong force's running is one number moving, the `q` of the hole at each scale, and it goes below every prime near `β = 2.4`. From there on the primes of the Hecke side cannot be the step of the lattice one for one, which is ym_gap's `one_lt_heckeSpan` in the measured tension.

**Triviality.** `eff` is an inverse function; `eff_runs` is a quotient of limits. `golden_survives` is that a vector does not see rows where it is zero. `golden_is_the_edge` is two products of a `15 × 15` matrix. The content is which edge it is.

## 93. `FrobEig` from the published local Langlands correspondence: Alpöge's Frobenius step without his 28,000 modules, 2026-12-27

Tom: "yes port frob_of_props_alt", "use the asterid mcp", "what do we have that mirror that here", "is there a cleaner local
landands", "like we have the compact there is a clened up version no?", "do it". `Vendor/Whole/Dec27/GLnPolarized/AlpogeLLC.lean`
(`RH.GLnPolarized.AlpogeLLC`), 13 theorems with `#print axioms`, standard axioms; 213 more of Alpöge's files in
`Ports/AlpogeRow0b` (3,650), unchanged (`intake/raw/plans_2026-12-27/row0b_port/NOTES.md`).

**What was there.** §85 left `FrobEig` (the Frobenius polynomials of Alpöge's `r` at almost every place are the Satake
polynomials) as a hypothesis: his `frob_of_props_alt`, whose import cone is 31,718 modules. Read through ASTERISM, the cone is
not unused imports: the proof runs through his own construction of a local Langlands correspondence (`recTExists`, on his
class field theory `globalArtinReciprocity_holds`, `localArtinExists_holds` and Bernstein–Zelevinsky finiteness) and his
principal-series theory (`unlFull`, `sphUnl`, `plainIff`, `gdOf`). In the tree: grh-compact's places are his word for word
(`Lib/ClassField/Places/GaloisDefs.lean:76–80`), grh-compact has its own class field theory and spherical compatibility
(`sphericalCompat_std`, Hecke polynomial kills Frobenius, no correspondence), and no local Langlands correspondence anywhere.
His port already had the published one: `GlobalTheory.Published.LocalLanglandsGL` (Harris–Taylor, Henniart), with the law
`sat` (Satake parameters `α` go to `⊕ unr(α_i⁻¹)`), and `isRecT_of_isRec` making it his `IsRecT`.

**The join.** (a) `rec_diag`: for an `IsRec` correspondence and `σ` with Satake vector `B`, `rc(algNorm σ)` is diagonal with
entries `α_i⁻¹ q^{(1−n)/2}` (`hasSatake_of`, the law `sat`, `Laws.nu_eq`). (b) `tor_diag`, `mono0_diag`: a diagonal
Weil–Deligne representation has abelian image (every commutator has degree `0`) and no monodromy, which is exactly what
`PropsB.away`'s `AwayB.tor` needs before it identifies `wdOf r` with `rc(algNorm σ)`. (c) `frobEig_of_isRec`: his `frob_of`
word for word from there. (d) `frobEig_of_published`: `PropsB` with `LocalLanglandsGL`, `DepthZeroTypeInertia` and
`AutomorphicFormsFiniteGL` gives `FrobEig ι r w (algSat B)` wherever `π` has Satake parameters `B` at `w ∤ l`, the local
component and its Satake vector from his `locCompC` and `satLoc`, copied. (e) `isPure_of_published`,
`row0b_isPure_published`: §85's bridge with `FrobEig` proved.

**What it teaches.** At an unramified place the whole local Langlands correspondence is used only through one law, `sat`:
Satake parameters to a diagonal Frobenius. His `PropsB` asks the comparison only where the correspondence has abelian image
and no monodromy, and `sat` lands there. So everything his tree spends on constructing a correspondence (class field theory,
Bernstein–Zelevinsky, the junk extension) is spent on the places this join never reaches. The inputs are now three published
statements in his files and the roots: purity (Ramanujan), integrality, one number field. `AutomorphicFormsFiniteGL` is proved
outright in his tree (1,336 more files, not ported); `LocalLanglandsGL` and `DepthZeroTypeInertia` are hypotheses there too.

**Not trivial.** `FrobEig` and `IsPure` are substantive conclusions about `r`; the hypotheses are his formal statements of
published theorems, whose faithfulness is his formalization and is not checked here.

## 94. A closed orbit with all its spins is a gas of primes; the pile-up, and the twist that stops it, 2026-12-27

Tom: "I mean read the lean we have for the math", "what did the primes pileing up in hartnod", "and the twist are something", and before that "the primes pile up to glueballs.. becase the twist,zoom up". `Vendor/Whole/Dec27/ClosedLine/SpinPrimes.lean`, 14 theorems with `#print axioms`, standard axioms.

**What was there.** Almost all of it, in Lean, since the 22nd and the 25th. `RH.YangMillsTheta.mellin_ymTorus` (the Yang–Mills torus over all its areas is `Γ(s) ζ(2s)`); `mellin_ymTorusTwisted` (a unit of flux is the factor `1 − 2^(1−2s)` at the prime 2); `RH.VortexJoins.heat_flux_eq` (the sector with flux is the torus at four times the area); `RH.SU3Torus.mellin_su3TorusTwisted` (for SU(3) the factor is at 3); Migdal's sum `torusZ_div_hasSum`; and on the side of the holes `RH.HolePrimon.gas` and `RH.PrimonAverage`, Hartnoll and Yang's average over the primes.

**What was missing: the orbit.** `letter_spin`: a link may carry any spin `k/2`, `N = k + 1` states, and one step multiplies it by `ĉ_k`. **`orbit_is_torus`**: a closed orbit of `m + 1` links carried through `n + 1` steps, summed over its spins, is the partition function of the torus it sweeps, at every coupling. `orbit_spins_limit`: at weak coupling, `∑ e^{−(N² − 1)t}`. So **`primon`**: over all areas it is `∏_p (1 − p^{−2s})⁻¹`.

**The primes.** A state is a number `N` of spin states. A particle of the gas is a prime `p`, the spin `(p − 1)/2`; the first is `N = 2`, spin `½`, the lightest orbit of §82. **`pile_up`**: at `s = ½` there is a pole, of residue `√π/2`.

**The twist.** `flip_spin`: the centre flip multiplies the line round the torus by `(−1)^(N−1)`. **`twist_stops`**: with that sign the value at `s = ½` is `√π log 2`; there is no pole. And the twist is a zoom, by two in length (`heat_flux_eq`). It is not the twist of Hartnoll's gas, a sign on every prime, `ζ(2s)/ζ(s)`: ours is at one prime, 2, because the centre of SU(2) has two elements. Both take the pole away.

**Correction.** While this was being written the answer given to Tom was that no theorem tied Hartnoll's primes to our side. `mellin_ymTorus` does, and is five days old.

**What it teaches.** The primes are not masses, they are the prime numbers of spin states on a link. A glueball's flux is a pile of them, and what keeps the pile finite is the flip.

**Triviality.** Migdal's sum and Euler's product are known. What is added is that the terms of the sum are the values of one operator on one family of states. **Not here:** four dimensions with the plaquettes of space. An orbit here meets no other, and its sheet is flat.

## 95. A glueball is past extremal, 2026-12-27

Tom: "what if glueballs is overspeeding of the extrmeal". `Vendor/Whole/Dec27/ClosedLine/Overspin.lean`, 16 theorems with `#print axioms`, standard axioms.

**What was there.** The hole of a Hecke eigenvalue, `M = λ/4`, `a = √q/2`, with its three regimes (`RH.HeckeHoles.hole_two_horizons_iff`, `hole_extremal_iff`, `hole_no_horizon_iff`), the photon `λ = q + 1` with two horizons (`photon_hole`), the tempered ones with none (`tempered_overExtremal`, `tempered_horizon`). That one link weighs `ĉ₁ = 2√q/(q + 1)` at the bridge coupling of `q` (`cHat_bridge`). That nothing gauge invariant lies between the vacuum and `ĉ₁⁴`, in any volume (`RH.PrimeOrbits.first_orbit`). A step's value `μ` is a normalised Hecke eigenvalue, `λ = (q + 1) μ`; nobody had put it in.

**The three regimes are the three kinds of state.**

| state | `μ` | `a/M` | horizons |
|---|---|---|---|
| vacuum | 1 | `ĉ₁ < 1` | two, `q/2` and `1/2` |
| one link | `ĉ₁` | 1 | one, extremal |
| closed orbit of `n` links | `ĉ₁ⁿ` | `ĉ₁^{−(n−1)} > 1` | none |

**`glue_overspins`**: at every coupling and in every volume `L ≥ 4` every gauge invariant state above the vacuum is past extremal, by at least `ĉ₁⁻³`; `lightest_overspin`: the plaquette by exactly that. The extremal state itself is the open link, and Gauss's law forbids it. `twist_overspins`: with flux, by at least `ĉ₁^{−(L−1)}`.

**How far past.** **`overspin`**: `a/M = e^{m − σ}`, mass less the tension of one link. **`heavier_iff`**: past extremal is heavier than one link of string. In the continuum the tension drops out and **`mass_is_overspeed`**: `log(a/M)` over the lattice spacing tends to the mass. In lattice units each state then comes back to extremal, and its mass is the rate at which it leaves. In published numbers, SU(2) at `β = 2.5` with the full action, `a·m = 0.707` and `σa² ≈ 0.033`: `a/M ≈ 1.96`.

**Where the horizons go.** The vacuum's are stretched by `√q` from the circle `|r| = a`. An orbit's are turned along it, `√q e^{±iθ}/2` with `cos θ = ĉ₁^(n−1)` (`orbit_horizon`).

**The gap.** **`gap_iff_over`**: a set of step values has a gap exactly when one `q > 1` has them all past extremal. For the whole step in all volumes that is the mass gap in the words of Ramanujan's bound: everything but the light is tempered. It is the same statement, not a proof of it.

**What it does not say.** `a` is the spin of the hole of `q`, the same for every state, not the angular momentum of the glueball; the `0⁺⁺` is as far past as any. Nor is a hole spun up to become one: `extremal_step_nonneg` and `RH.ColeyProblems.no_overspin` say a wave never takes an extremal hole past extremal.

**What it teaches.** The vacuum is the only state with a horizon. The gap between it and the glue is the extremal state, and it is empty because a line of flux cannot end. The tree already had that a hole with a horizon holds no electron (`RH.DiracTwistor.hole_holds_none`).

**Triviality.** That one link is extremal is the definition of the bridge coupling. `over_iff`, `overspin`, `gap_iff_over` change the variable. The content is `glue_overspins`, and that is `first_orbit`. **Not here:** the plaquettes of space; with them, §99.

## 96. A Collatz cycle moves round the Ramanujan circle; its staircase is the walk at imaginary angle, 2026-12-27

Tom: "the staircase i sthe wickrotation", "the frobiues penrose start and end of the universe buddy", "its just moving around the ramajan' circle". `Vendor/Whole/Dec27/Collatz/CycleCircle.lean`, 18 theorems with `#print axioms` (`Axioms/CycleCircle.lean`), standard axioms.

**What was there.** The Wick rotation of a mode, `RH.ModeClock.wick` and `flow_wick` (21 November). The vacuum as a boost, `q + 1 = 2√q cosh(½ log q)` (`RH.BoostRotation.vacuum_eq`), and Ramanujan's bound as an angle, `λ = 2√q cos θ` (`angle_of_ramanujan`; on the sky `RH.PenroseSky.vacuum_sky`, `ramanujan_iff_sky_turns`). Penrose's crossover, Frobenius and the duality as half-turns of the sky (`RH.HalfTurns.crossM`, `frobM`, `frob_is_boosted_dual`, `dual_eq_conj_iff`). The staircase (`RH.PenroseFigures.possible_iff`, `RH.PenroseSky.hole_sky_turn`). From §77–§78: the class `rootClass` of a cycle at a pair of roots, `e^{(2ρ−1)Λ}` at `p^ρ, p^{1−ρ}` (`rootClass_common`), the moduli under Ramanujan (`root_normSq_of_ramanujan`), the `+1`s' class `e^Λ` and the bare steps' `3^m/2^K` (`heatFig_class`, `naiveFig_class`), the composite as a dilation about `n` (`composite_cycle`).

**The circle.** The root at the angle `θ` on the circle of radius `√q` is `√q e^{iθ}`, its partner `√q e^{−iθ}` (`circleRoot`; product `q`, sum `2√q cos θ`). At those roots the class of a cycle of `K` steps, `m` odd, is the walk `e^{2i(Kθ₂ − mθ₃)}` (**`rootClass_circle`**, `circleClass`), of modulus one for real angles (`norm_circleClass`), a turn of the sky (`circleClass_sky`). Under `(Re λ_p)² ≤ 4p` every pair of roots is on the circle (**`roots_on_circle`**), so every odd Hecke wave moves every cycle round it (**`wave_cycle_circle`**; with the tree's hypothesis, `wave_cycle_circle_of_rp`).

**The Wick rotation.** The flat wave's roots `q` and `1` are the circle's roots at the imaginary angle `−(i/2) log q`, the rapidity `½ log q` turned by a quarter (**`circleRoot_flat`**, `flatAngle`), and `2√q cos(−(i/2) log q) = q + 1` (`cos_flatAngle`, **`flat_cos`**, from `vacuum_eq`). At those angles the walk is `e^Λ` (**`circleClass_flat`**), on a cycle the class of the `+1`s, the staircase. With the angles `τ · ½ log q` the walk is `e^{iτΛ}` (`circleClass_time`), the class at the mode `½ + iτ/2` (`circleClass_mode`): a turn by `τΛ` for real `τ`, the staircase at `τ = −i`. In the mode clock the class at `ρ` is `flow ρ (2Λ)` (`rootClass_flow`), and at the Wick-rotated mode it is the class at `ρ` in imaginary time (`rootClass_wick`, by `flow_wick`).

**Start and end.** Frobenius `α ↦ q/α` takes the root at `θ` to the root at `−θ` (`frob_circleRoot`) and reverses the walk (`circleClass_neg`); at the imaginary angle the reversed walk is `3^m/2^K`, the class of the bare steps (**`circleClass_flat_neg`**). On the sky the composite of the steps of a cycle is the boost by `−Λ` about its start `n`, whose fixed points are `n` and `∞` (**`composite_boost`**). Penrose's crossover `w ↦ −1/w`, the end of one aeon glued to the start of the next, and Frobenius `w ↦ q/w` both turn the boost by `Λ` into the boost by `−Λ` (`crossover_reverses`, `frob_reverses`). **`cycle_circle`** collects it for a cycle.

**What it teaches.** A cycle has one number, `Λ = K log 2 − m log 3`, and one motion, the walk round the Ramanujan circle by `2(Kθ₂ − mθ₃)`. For the waves inside the bound the angles are real and the walk turns. The staircase is the same walk with the angles imaginary, and that is where the flat wave sits: `q + 1` is `2√q cos θ` at `θ = −(i/2) log q`. The climb of the `+1`s and the descent of the bare steps are the walk and its Frobenius reverse, at that one angle, and the cycle closes because it is both. The lenses of §74–§80 (the staircase, the boost of the flat wave's Hecke hole, the class `e^{(2ρ−1)Λ}`, the Brandt families' turns at every level) are this walk read at different angles.

**Triviality.** Every statement is an identity of exponentials or of Möbius maps. What is not put in: that the flat wave's `q + 1` is the eigenvalue `2√q cos θ` of a wave on the circle at an imaginary angle, so that a cycle's staircase and a Ramanujan wave's turn are one function of the angle; and that the bare steps are the Frobenius reverse of the `+1`s. **Not here:** a lower bound for `Λ`; the angles of an actual eigenform at 2 and 3; that at real angles the walk comes back to `1` exactly when `Kθ₂ − mθ₃ ∈ πℤ`.

## 97. The Hodge locus of the torus: rank 3, and 4 exactly at the imaginary quadratic shapes, 2026-12-27

Tom: "Prove the Hodge locus", "Rank 3 to 4 jump exactly at imaginary-quadratic z; no codim ≥ 2 work", and, after the first draft, "did you look for z". `Vendor/Whole/Dec27/CMTorus/{HodgeLocus, AlgebraicEnd}.lean`, `RH.CMTorus.HodgeLocus`, 41 theorems with `#print axioms`, standard axioms.

**What was found for `z`.** The first draft was searched by the names of the idea (CM, imaginary quadratic, attractor, endomorphism ring, Picard number), not by `z`. Searched for `z` itself the tree has three bodies on the shape of the torus: its attractors (`RH.FabricEntropy.attractor`, the CM point of each Eichler term of `RH.CMCorners` and of each over-extremal Hecke hole), the Gowdy shape `RH.GravityLaw.Root.gowdyPt` with `latQ`, and the FLT body's complex uniformization: `PeriodPair.ofTau τ` (periods `τ`, `1`), `toPoint` with `isUniformization_toPoint`, and both directions of "an algebraic endomorphism of the Weierstrass curve is multiplication by a number that preserves the lattice" (`exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul`, `exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet`). grh-compact's `CMLattice` is the CM side for `d ≡ 7 (mod 8)` only.

**What was built.** `endSet z` is the set of `α` with `α(ℤz + ℤ) ⊆ ℤz + ℤ` (`mem_endSet_iff`). It holds a number that is not an integer exactly when `z` solves `az² + bz + c = 0` with integers and `a ≠ 0`, and then `az` is one (`exists_nonint_end_iff`); off the real line such a relation has `b² − 4ac = −4a²(Im z)² < 0` (`disc_neg`). The rank of `End`, the dimension of the `ℚ`-span of `endSet`, is 1 off the locus and 2 on it (`endRank_of_not_isCM`, `endRank_of_isCM`), so `NS(E_z × E_z)`, the two fibres and the graphs, has rank 3, and 4 exactly at the imaginary quadratic `z` (`nsRank_eq_four_iff`, `hodge_locus`). The FLT body makes `endSet τ` the endomorphisms of the algebraic curve (`mem_endSet_iff_algebraic`), so the jump is the appearance of an algebraic endomorphism that is not an integer (`nsRank_eq_four_iff_algEnd`). On the Hodge side a real-linear map of `H¹ = ℂ` that respects the complex structure is multiplication by a number (`complexLinear_iff`), and it preserves the periods exactly when the number is in `endSet` (`hodge_class_iff`). On the locus: `ρ`, `i`, where every period is an endomorphism (`endSet_rho`, `endSet_I`), and every integral attractor (`isImagQuad_attractor`); off it, `i·2^{1/4}` (`nsRank_sqrt`). On the Gowdy family the locus is where the torus's shape is imaginary quadratic (`gowdy_hodge_locus`), and the constant vacua at the corners are on it (`corners_on_locus`).

**What it teaches.** A new Hodge class on `E × E` appears exactly when the torus gains a symmetry: the fourth class is the graph of a multiplication, and the multiplication exists exactly when the shape solves an integer quadratic. In the tree's words those shapes contain the attractors of the integral over-extremal holes: the corners, every Eichler term, every hole with integer trace and norm below the edge. Everywhere else on the Gowdy family the torus has only the integer multiplications and `NS` has rank 3.

**Triviality.** `nsRank = 2 + endRank` is the cited divisor count (`NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`). The content is `endRank`, computed from the set of numbers that preserve the lattice and not from the quadratic relation; both sides are inhabited. The statement is classical, `End(ℂ/Λ)` is `ℤ` or an order of an imaginary quadratic field, and the proofs are elementary.

**Not here.** The algebraic cycles of the surface `E × E` (no scheme is built), the identification of rational `(1, 1)` classes in `H¹ ⊗ H¹` with the maps of `hodge_class_iff` (cited), and anything in codimension `≥ 2`.

## 98. The `m = 4` canonical form is positive for every number of zeros: the dual volume in closed form, 2026-12-27

Tom: "Prove it for every n", "Find the dual triangulation in closed form and prove positivity for all n in Lean". `Vendor/Whole/Dec27/SyntheticRR/{StokesFour, BCFWFour, PositiveFour}.lean`, 59 theorems, 36 with `#print axioms`, standard axioms.

**What was found.** §83 left the `m = 4` canonical form (`BlockCanonicalFour.canonical4`, the BCFW sum `Σ [0, i, i+1, j, j+1]`) positive for five zeros only; its terms take both signs at moment points. The tree's `m = 2` proof (`BlockCanonical.fan_eq_dual`) is a fan over the dual polygon; `RH.PositiveGeometry` has `Tri.form`, `form_eq_fan` and nothing at `m = 4`. Gale's evenness on a block was there (`facet_pos`, `wrap_facet_pos`), as was `br5_moment`.

**What was built.** On the moment curve every bracket is a Vandermonde times `M(f) = Σ w_l f(t_l)` of a product of linear factors, so the simplex form is `Ω₄ = V₅/∏_k M(π_{σ∖k})` (`PositiveFour.simplex4_eq_Om4`, with `V₅⁴ = V₅ ∏ V₄`). (i) Interpolating a reference of degree `≤ m` at the nodes of an `m`-simplex, `Ω_m(q) M(q r) = Σ_k (−1)^k r(s_k) Ω_{m−1}(q (x − s_k))` (`StokesFour.level1` … `level4`, a pointwise polynomial identity pushed through `M` by `Mo_comb`). With the references `1`, `x − v`, `(x − v)(x − u)`, `x − c` the levels compose to the Stokes form `Ω₄(σ) = Σ_z (−1)^{pos z} B₄(σ ∖ z)` (`stokes4`). (ii) Passing from `N` to `N + 1` the BCFW sum gains `{0, i, i+1, N, N+1}`; their faces are the new inner facets, the old wrap facets with sign `+`, the new wrap facets with `−`, and two interior families that telescope; so for every `N ≥ 3` the BCFW sum is `Σ_{i+1<j, j+1≤N} B₄(i, i+1, j, j+1) − Σ_{1≤i≤N−2} B₄(0, i, i+1, N)` (`BCFWFour.bcfw_eq`), for any choice of references with nonzero denominators. (iii) The sign is read level by level (`PositiveFour.W1` … `W4`): at the bottom a flag `v ⊂ vu ⊂ vux ⊂ F` contributes `π_{vux c}(t_y)/M(π_{vux c})` times positive factors, and this is `≥ 0` when the quartic through `v u x` and `c` keeps one sign at the nodes; above it the alternating signs of the interpolation and the factors `(t_u − t_v)` of the removed nodes multiply to `V₄(F) > 0` times the sign of `F`'s bracket (`B4_sign`). The reference `cfN` completes each triangle to a facet when one exists, which it does for every triangle of a boundary facet. Every inner facet gives `B₄ ≥ 0`, every facet through `{N, 0}` gives `B₄ ≤ 0` (`inner_B4`, `wrap_B4`); the triangle `0 1 2` lies in `{0, 1, 2, 3}` and `{0, 1, 2, N}`, its reference misses one, and that facet's first flag is strict (`B4_sign_pos`). So the closed form is `> 0` for every `N ≥ 4` (`facetSum_pos`), `canonical4` equals it off the BCFW face brackets (`canonical4_pos`), and on every block of OpenAI's Artin operator the `m = 4` canonical form at a window's moment point is positive for every number of zeros (`block_canonical4_pos`).

**What it teaches.** The positivity of the canonical form is the positivity that put the moment point inside the polytope, read on the triangles of the boundary. The facet quartics keep one sign at the zeros (Gale's evenness); the canonical form is a sum over boundary facets of flag terms, each a facet's orientation times ratios of facet brackets to quartic values at the zeros, with moments of squares in the denominators. On a block those zeros are ordinates of the critical line and the weights a window's transform: a real zero set with positive weights is all the input, the same input as the two positivities of §71.

**Triviality.** `bcfw_eq` is an identity between two different sums (simplices of the BCFW triangulation, facets of the boundary); its hypotheses are nonvanishing of denominators, which `stokesGood_bcfw` derives at positive points from the nonvanishing of the BCFW face brackets. `facetSum_pos` has no hypothesis beyond increasing nodes, positive weights and `N ≥ 4`. The bracket hypothesis of `canonical4_pos` excludes finitely many hyperplanes in the weights (each bracket is a nonzero linear form in them), and is exactly where `canonical4`'s terms are defined. At `N = 4` the BCFW sum is one simplex and `canonical4_five` gives its value.

**Where it wires in** (Tom: "where does it wire it in"; `CanonicalPoint.lean`, 5 theorems). The point of `canonical4_pos` is the `k = 1` row of §71's Hankel point `C · Z` on the degree-4 curve (`momentVec4_eq_hankel`), and that row spans a point of the tree's `RH.PositiveGeometry.amplituhedron 1 4` (`block_mem_amplituhedron`): the theorem is the positivity of the canonical form of `A_{N+1,1,4}` at the point the trace formula places on a block (`block_point_canonical`). Every flag term carries `1/M(1)`, and `M(1)` is the `(0, 0)` moment (`Mo_one_eq_hankel`), at most χ's Weil form on the χ-block of a real primitive `χ` with root number `1` (`chi_Mo_one_le_weilFormL`, from `piece_le_weilFormL`): the canonical form is normalized by a piece of the explicit formula of `L(χ, s)`.

**Where the choice sits.** `cfN` picks, by `Classical.choose`, a facet completion of each triangle: the sign theorem `B4_sign` holds for every reference that is one-sided at the nodes, so the closed form is one formula for each such choice and all of them are positive.

## 99. The spatial plaquettes in: the vacuum's share is paid on one box, and the glueball weighs four links, 2026-12-27

Tom: "now put the spatial plaquettes in and go". `Vendor/Whole/Dec27/ClosedLine/FullStep.lean`, `RH.ClosedLine.FullStep`, 19 theorems with `#print axioms`, standard axioms. `T` is the tree's transfer operator of the 4D Wilson lattice, every plaquette in it.

**What was there.** §82 stopped at `mass_ge`: every state above the vacuum has `λ ≤ Λ ĉ₁⁴` in every volume (`excited_le`), but the vacuum itself is pushed down from `Λ` by an amount that grows with the volume. Three theorems of the tree get past that and had not been put next to it. `RH.OneBox.transfer_hasRatio_of_box` (Dec23, after Seth Schultz's statement): the defect of one box gives the ratio at every larger side, with its rate. `RH.TransferOperator.hasSum_eigenvalues`: the box's partition function is the sum of powers of the eigenvalues. `RH.FixedBox.wilson_ratio_ge` (Dec25): no ratio is below `c⁹⁶ min(cf₀⁴, cf₁⁴)`, at any side.

**The join.** The vacuum's share has to be compared with the orbits on one box only.
- **`boxDefect_le`**, at every coupling: the defect of the box `L₀` is at most `2 (Λ ĉ₁⁴)^(L₀−2) Z(2)/Z(L₀)`, all on the slice of side `2L₀`. One eigenvalue at most is above `Λ ĉ₁⁴` (`eigen_low`); the rest are counted by `Σ λ²`.
- **`ratio_of_one_box`**, `ratio_of_orbits`: if that is small enough on one box, the ratio holds at every side from `2L₀` on.
- **`four_links`**: for every `ε > 0`, at small enough `β`, in every large volume, the mass is at least `(1 − ε)·4E₂`. As `L₀` grows the exponent goes to four links.
- `ratio_floor`: at every coupling and side it is at most `4E₂ + 200β`.
- **`mass_four_links`**: so with every plaquette in, the lightest glueball weighs four links, to leading order at strong coupling, in every large volume at once.

**In holes** (§95). `PastBy q k T`: every state of `T` above its vacuum is past extremal at `q`, `|M| ≤ k a`.
- **`glue_past`**: for `0 < β ≤ 1/2500` and every side `L ≥ 6`, at the coupling's own `q`, with `k = 4/5`.
- **`glue_past_four`** and `past_no_further`: at small `β` it is past by `e^{(3/4) orbitMass}` up to `ε`, what the orbits alone have.
- **`uniformGap_iff_past`**, every SU(N) and `β ≥ 0`: a gap that does not depend on the volume is one `q > 1` at which every large volume is past extremal. `past_two_fifths`: so it is for SU(2) up to `β = 2/5`.

**Where the coupling's own hole stops serving (numbers, not Lean).** Past extremal at the coupling's own `q` is heavier than one link. ym_gap measured the two at `β = 2.5`: the glueball `a·m = 0.707`, one link `0.679`; and at `β = 2.74` the glueball is 1.8 times lighter than the link (`PLAN.md`, 2026-11-23). So the glueball crosses the extremal line of the bare coupling's hole just above `β = 2.5`. From there on the `q` has to run (§92), and `uniformGap_iff_past` with a running `q` is the gap.

**What it teaches.** The spatial plaquettes push down the vacuum and the glueball together. At strong coupling what they leave between the two is small against four links, and this can be read off one box because a box that is nearly in its vacuum stays so when it is doubled.

**Triviality.** `uniformGap_iff_past` is a change of words, `past_two_fifths` the known gap in them, `ratio_floor` the tree's `wilson_ratio_ge` with its constants worked out. What is new is `boxDefect_le` and the rate from it. That the strong-coupling mass is `4 log(1/β)` to leading order is Kogut, Sinclair and Susskind's expansion; the tree had no proof of it uniform in the volume: its unconditional ratios at small `β` were `40(1 − e^{−4β})`, `(2 − 14τ)⁻¹ ≥ 1/2` and `√(576/576.001)`, none below one link.

**Not here.** Weak coupling. There `ĉ₁⁴ → 1` and no box is known on which the orbits pay for the vacuum; a box of fixed side fails (`RH.YmChainJoins.fixed_box_fails`). The rate for SU(N), `N ≥ 3`: `excited_le` is for SU(2) here; done in §102.

## 100. The corners are the Hodge locus: the over-extremal hole, the CM endomorphism and the extra class are one thing, 2026-12-27

Tom: "yeah should write up and wire those connections", after the Hodge locus. `Vendor/Whole/Dec27/CMTorus/CornerJoins.lean`, `RH.CMTorus.HodgeLocus`, 25 theorems with `#print axioms`, standard axioms. Write-up: `docs/notes/06_the_corners.md`.

**Found, by the objects.** The corners `ρ`, `i` in four bodies: `RH.CMCorners` (the elliptic terms of Eichler's sum as attractors, `eichler_term_attractor`, `eichler_one_corners`, Turok's `jTurok`, `turokX`, with `j(i) = 1728`, `j(ρ) = 0` cited because "Mathlib has no `j`-function on `ℍ`"), `RH.HeckeHoles` and `RH.ModularHole` (the hole of a quadratic, the elliptic matrix as an over-extremal hole), `RH.EisensteinTorus` (the SU(3) torus as `E*(ρ, s)`, `hasSum_lattice`) with `RH.EisensteinCount.dedekindZeta_eq_leta0`, and the FLT body's `PeriodPair.jLattice`, the `j` of a lattice, `E₄³/Δ` on `ofTau τ` (`jLattice_ofTau`).

**The hole and the class are one thing.** Every endomorphism of every torus `ℂ/(ℤτ + ℤ)` satisfies `α² − tα + d = 0` with integers, its matrix's characteristic polynomial (`endo_quadratic`); a non-real one has `t = 2 Re α`, `d = |α|²` and `t² < 4d`, so it is the Frobenius root of an integral over-extremal hole (`endo_hole`, `endo_overExtremal`). Conversely the root `τ` of such a hole is an endomorphism of its own torus, `τ(aτ + b) = (ta + b)τ − da`, and the matrix `[[t, 1], [−d, 0]]` of that multiplication has the hole's horizon function as its characteristic polynomial (`attractor_mem_endSet`, `attractor_mul`, `charpoly_holeMat`). With the Hodge locus: for integers `t`, `d ≥ 0` the hole is over-extremal exactly when a root lies in `ℍ`, is an endomorphism of its torus, and `NS` of the torus's square has rank 4 (`overExtremal_iff_hodge_locus`).

**The corners.** Every Eichler term `(s, n)`, `s² < 4n`, is a point of the locus, and at `n = 1` they are `i`, `e^{2πi/3}`, `e^{iπ/3}` (`eichler_terms_on_locus`, `eichler_one_corners_on_locus`). A unit `u` of a lattice with `uⁿ ≠ 1` kills the Eisenstein sum `G_n` (`G_eq_zero_of_unit`, on Mathlib's `PeriodPair.G`), so `i⁶ = −1` kills `g₃` and `j(i) = 1728`, and `ρ⁴ = −ρ` kills `g₂` and `j(ρ) = 0` (`jLattice_I`, `jLattice_rho`): the two values `RH.CMCorners` cited are theorems. Turok's `x = 0` (`m = −1`) and `x = 3` (`m = ρ`) universes have those `j` and both tori are on the locus (`turok_corners`). At `ρ` every period is an endomorphism of degree `m² + mn + n²`, so the SU(3) torus's lattice sum is `Σ_{α ∈ End(E_ρ) ∖ 0} deg(α)^{−s} = 6 ζ_{ℚ(ζ₃)}(s)` and its area transform is that Dedekind zeta less the edge (`su3_end_zeta`, `su3_torus_end_zeta`). At every `τ` the degree form is `|mτ + n|²`, so the tree's `HodgeHyp` holds on `End ⊕ U` and the Weil bound is `(2 Re α)² ≤ 4|α|²` (`hodgeHyp_tau`, `weil_tau`); at the CM `τ` that lattice is all of `NS`.

**What it teaches.** The corners were special in each body for a different reason: an extra automorphism of a Brandt class, a special universe, a torus whose spectrum is a Dedekind zeta, a corner of the billiard. The reason is one: the torus there has a symmetry beyond the integers. That symmetry is the Frobenius root of an over-extremal hole, it is the fourth algebraic class on `E × E`, and its field is the field whose zeta function the SU(3) torus is. The quadratic `X² − λX + q`, the first recurring object of the picture, is at an over-extremal integral point a symmetry of a torus, and the Hodge index is the statement that such a symmetry is never sub-extremal.

**Triviality.** `endo_quadratic` is one identity (the characteristic polynomial); the hole statements are the discriminant; `weil_tau` is `Re² ≤ |·|²` read through the Hodge route. The content is the identification of three objects defined in different files, the two `j` values, and the SU(3) spectrum as the zeta function of an endomorphism ring.

**Not here.** `j` as a complete invariant (`PeriodPair.lattice_eq_of_g2_eq_of_g3_eq` is the converse, not used); the stabilizer orders 4 and 6 of `RH.CMCorners.corner_weights` as the unit groups of `End(E_i)`, `End(E_ρ)`; the Néron–Severi lattice of the algebraic surface (cited); codimension `≥ 2`.

## 101. `AutomorphicFormsFiniteGL` discharged: Alpöge's Harish-Chandra finiteness for `GL_n`, compiled, 2026-12-27

Tom: "Port the 1,336 files", "Download his proof's cone at ＠54f24d40, build it, discharge that input".
`Vendor/Whole/Dec27/GLnPolarized/AlpogeFinite.lean`; 1,336 more of Alpöge's files in `Ports/AlpogeRow0b` (4,986), unchanged.

**What was there.** §93 took three published statements from his files: `LocalLanglandsGL`, `DepthZeroTypeInertia` and
`AutomorphicFormsFiniteGL` (a cuspidal `π` has local components: the forms fixed by an open compact subgroup and of given type
at infinity are finite in number, Harish-Chandra). His tree proves the third outright, `GlobalTheory.automorphicFormsFiniteGL`
(`Proofs/DivisorProofs/AutomorphicFormsFiniteGL.lean`).

**The join.** Its cone compiles on our pin unchanged (12,273 jobs), `#print axioms` standard. So `locCompC_holds`: his
`LocCompC` with no hypothesis; and `frobEig_of_localLanglands`, `isPure_of_localLanglands`, `row0b_isPure_localLanglands`:
§93's theorems on the local Langlands correspondence alone.

**What it teaches.** Of the three inputs, the global one was a theorem of his tree all along; the two left are local and are
the published local Langlands correspondence and its depth-zero types, which no tree here or in ASTERISM's sources proves.
On the Galois side the inputs are now those two, Ramanujan for `π`, integrality and one number field.

## 102. The orbits of SU(3): the glueball weighs four quark links, for every number of colours from three on, 2026-12-27

Tom: "Do SU(3) next. Extend the orbit count and four-link mass to SU(3); weak coupling stays open". `Vendor/Whole/Dec27/ColourOrbits/{QuarkLink, ColourKernel, ColourCut, ColourMass}.lean`, `RH.ColourOrbits`, 131 theorems with `#print axioms`, standard axioms.

**What was there.** The count of `RH.PrimeOrbits` (§82) is for any compact group, given two facts about one link: that a character is multiplied by a number (`Letter`), and that every function of mean zero shrinks by at least that number (`One`). For SU(2) both came from Bessel functions. For SU(N) the tree had Schur's orthogonality of the colour fluxes (`RH.ColourGlue.glue_same`, `glue_apart`, `nality_quark`, Dec23) and `RH.HeckeCoupling.junction` (Dec24), the one-box theorem (`RH.OneBox`), and, for SU(2) only, the bound on the mass from above (`RH.FixedBox.ratio_ge`, Dec25). ym_gap has the plaquette as a letter for SU(N) (`kin_plaquette_su`), without the count and without the plaquettes of space.

**One link.**
- **`letter_quark`**, every coupling, every `N`: a step multiplies `Re tr U` by `quarkLink = ⟨Re tr U/N⟩`.
- **`one_quark`**, `N ≥ 3`, `0 ≤ β ≤ 1/2`: nothing lies between the empty link and the quark. Split a function of mean zero into its quark part and the rest; on the rest the constant and `Re tr` in the weight act as zero, and what is left of the weight is of second order, smaller than the quark's `β/(2N²)`. The split is orthogonal because a quark is not its own antiquark (`quark_glue`), which is where `N ≥ 3` enters.
- `one_floor`, every coupling, every `N`: `1 − e^{−2β}`.

**The orbits.** `first_orbit`: for `0 < β ≤ 1/2` and every volume the lightest closed orbit has four quark links, exactly. `quark_orbit`: a closed orbit weighs its length, at every coupling. **`twist_colour`**, `first_twist`: the centre of SU(3) has three elements, so a twisted state is one whose three turns add to zero (`Twisted`), the two trialities together; it carries a quark link through every layer.

**With every plaquette in.** `excited_le` for every `N`, `boxDefect_le`, `ratio_of_orbits` (from below), `Cut.ratio_ge` and `ratio_floor` (from above). **`mass_four_links`**: for every `ε` there are one `β₀` and one side, the same for every `N ≥ 3`, beyond which the mass is within `ε` of four quark links. **`mass_su3`** is `N = 3`. `glue_past`: past extremal at the `q` of the quark's link, for `0 < β ≤ 1/2500`, `L ≥ 6`.

**What it teaches.** Four is the girth of the lattice and has nothing to do with the group. The group enters through one number, the weight of a quark on a link, near `β/(2N²)`, and through its centre, which decides what a twist is. For SU(2) the quark is its own antiquark and the centre has two elements; that is the whole difference.

**Triviality.** The count, the one-box step and the bound from above follow the SU(2) proofs; `ColourCut.lean` is `RH.FixedBox`'s proof with `N` for 2 and any class function that the weight multiplies by a number for `χ_n`. New are `one_quark` and `twist_colour`, and that no constant depends on `N`. The leading-order mass is known from the strong-coupling expansion; the tree had no proof of it for SU(3).

**Not here.** Weak coupling. The exact count above `β = 1/2` for SU(3), where only `one_floor` holds; for SU(2) it is a theorem at every coupling.

## 103. A Collatz cycle is a divisibility, and the zoom seen through whole gaps; the cycles with one odd run are finitely many, 2026-12-27

Tom: "formalize it in lean and chase.. its the solution", "crycle and tree's we have it litterally it was in our videos", "ricci flow and the lens", "light cone", "its in hte explainer video", "we made a storyboard of videos yesterday". `Vendor/Whole/Dec27/Collatz/CycleDivide.lean` (15), `CycleLens.lean` (11), `CycleCircuit.lean` (12): 38 theorems with `#print axioms`, standard axioms.

**What was there.** In this session's files: `orbit_affine`, `cycle_linear`, `composite_cycle`, `RH.TwoLogs.twoLog_lower`. In the explainer's storyboard (`scripts/explainer/STORYBOARD_3B1B.md`, III.5 "Focus, and repeat"): the lens, `RH.PenroseFocusing.flight` (a gap, `τ ↦ τ + s`), `lens`, and `unit_bench` (one unit gap and one unit lens make `SL(2, ℤ)`); IV.9 "Primes are loops"; the closed walk `Walk.plane` (`SCRIPT_V2.md` §26). Nothing on Collatz elsewhere in the tree (searched by `Collatz`, `Terras`, `parity vector`, `Steiner`, `Sontacchi`, `3 * n + 1`; the `Terras` hits are Audrey Terras's Ihara zeta).

**Every pattern has its loop.** A pattern of odd and even steps acts on `ℚ` by `(3x + 1)/2` and `x/2`; after `k` steps `2^k x_k = 3^{m_k} x + S_k` (`pat_affine`), and `S_K/(2^K − 3^m)` comes back after `K` steps (**`pat_loop`**). The pattern `odd, even, even` has the loop `1/5 → 4/5 → 2/5 → 1/5`, its numerators with the pattern's parities over the odd denominator 5 (`fifth_loop`, `fifth_parities`): `K = 3`, `m = 1`, `e^Λ = 8/3`, and every statement of §74–§96 holds for it as for `1 → 2 → 1`.

**A cycle is a divisibility.** `orbit n K = n ↔ n (2^K − 3^m) = S` (**`cycle_iff`**), that is, `n` is the loop point of its own pattern (`cycle_iff_loop_point`). Conversely a whole loop point is a Collatz cycle with the pattern (**`whole_loop_is_cycle`**, Böhm and Sontacchi 1978): forward `2^i x_i` is whole, backward from `x_K = N` `3^c x_i` is whole, the two powers are coprime (`whole_of_two_three`), and then the pattern's steps are the Collatz steps. So **`pattern_cycle_iff`**: a pattern of `K` steps with `3^m < 2^K` carries a whole-number cycle exactly when `2^K − 3^m` divides `S`. `fifth_no_cycle`: `odd, even, even` carries none, as `5 ∤ 1`. The window: `3^m − 2^m ≤ n (2^K − 3^m) ≤ 2^{K−m}(3^m − 2^m)` (`cycle_window`), so `1 − (2/3)^m ≤ n (e^Λ − 1)` (`cycle_window_exp`), the lower end met by `1 → 2 → 1` and by `1/5`.

**The lens.** `(a S; 0 b)` with `a ≠ b` is conjugate to its zoom `(a 0; 0 b)` by an integral matrix of determinant `±1` exactly when `b − a ∣ S` (`upper_conj_iff`). On a cycle the composite is the zoom carried `n` unit gaps along, `T^n (3^m 0; 0 2^K) T^{−n}` (**`cycle_gaps`**). **`pattern_cycle_iff_lens`**: a pattern carries a whole-number cycle exactly when its composite is conjugate to the zoom in `GL(2, ℤ)`, the group of the gaps and the lens. Over `ℚ` every composite is its zoom, seen through the gap `S/(2^K − 3^m)` (`pattern_conj_rat`): the loops of fractions are the zoom seen through a fractional gap.

**Where it is decided.** `2^K − 3^m` is prime to 2 and to 3 (`gap_not_two`, `gap_not_three`). So every loop point is a 2-adic and a 3-adic integer, and on the trees at 2 and 3, on the circle, on the staircase and in the light cone the loops of fractions are the same as the loops of whole numbers. A cycle is decided at the primes of `2^K − 3^m`.

**The chase: one run of odd steps.** `k` odd steps multiply `x + 1` by `3/2` each: `2^k (x_k + 1) = 3^k (n + 1)` (`odd_run`), so a run of `k` odd steps starts at `n ≡ −1 mod 2^k` (`odd_run_dvd`). On a circuit, `k` odd steps then `l` even ones (`Circuit`), the divisibility is Steiner's equation `2^k (2^l n + 1) = 3^k (n + 1)` (**`circuit_eq`**), and with `n + 1 = 2^k t`, `(2^{k+l} − 3^k) t = 2^l − 1` (**`circuit_steiner`**): the gap divides `2^l − 1`. Then `l ≤ k` (`circuit_even_le`) and `0 < Λ < 1/n ≤ 1/(2^k − 1)` (`circuit_logForm_lt`, `circuit_start_ge`). The clock determinants keep `Λ ≥ exp(−3·10⁶ L⁴)`, so `2^k − 1 < exp(3·10⁶ L⁴)` (`circuit_two_logs`), and **`circuit_run_le`**: `k ≤ 1.7·10¹³`. There are finitely many circuits.

**What it teaches.** Every lens of §74–§96 reads the zoom `(3^m 0; 0 2^K)` and the places `∞`, 2, 3, and at those places every pattern's loop point is integral, so none of them can tell a loop of whole numbers from a loop of fractions. A cycle is the zoom seen through whole gaps; a loop of fractions needs a fractional gap, whose denominator divides `2^K − 3^m`, a number prime to 6. The floor on `Λ` enters only through the window; for one odd run the divisibility forces `Λ` below `2^{−k}`, which the clock determinants forbid for large `k`.

**Triviality.** `cycle_iff` is `orbit_affine` at `x_K = n`, `upper_conj_iff` the eigenvectors of a triangular matrix, `circuit_eq` the two runs composed. The content is `whole_loop_is_cycle` (the converse: the divisibility is the whole question) and `circuit_run_le` (divisibility and the two-log floor together). **Not here:** Steiner's continued-fraction check below `k ≤ 1.7·10¹³`, so it is not claimed that `1 → 2 → 1` is the only circuit; cycles with two or more runs of odd steps; any cycle excluded except by a single pattern's divisibility.

## 104. The stabilizers are the automorphism groups, `j` classifies, the locus is countable and dense, 2026-12-27

Tom: "prove as much as you can", after §100. `Vendor/Whole/Dec27/CMTorus/{Stabilizers, JInvariant, LocusDense}.lean`, `RH.CMTorus.HodgeLocus`, 33 theorems with `#print axioms`, standard axioms. Three of the items §100 left open are closed.

**Found.** Mathlib: `UpperHalfPlane.coe_specialLinearGroup_apply` (the Möbius action), `WeierstrassCurve.exists_variableChange_of_j_eq` (`IsomOfJ.lean`: two elliptic curves over a separably closed field with the same `j` differ by a change of variables), `PeriodPair.G`, `g₂`, `g₃`. The tree: `RH.CMCorners.{mem_stabI, stabI_card, mem_stabρ, stabρ_card, corner_weights, eichler_one_corners, legendreCurve_j, jLegendre_eq_jTurok}`; the FLT body's `PeriodPair.{scale, jLattice_eq_c₄_pow_three_div_Δ, lattice_eq_of_g2_eq_of_g3_eq}`. Not found: how `g₂`, `g₃` scale; written here.

**The stabilizers.** `g ∈ SL₂(ℤ)` fixes `τ` exactly when `(cτ + d)τ = aτ + b`, so `cτ + d` multiplies the periods with matrix `g`, and then `|cτ + d|² = ad − bc = 1` (`smul_eq_self_iff`, `normSq_denom_of_fix`). This is a bijection from the stabilizer of `τ` to `Aut(E_τ)`, the endomorphisms of norm one, at every `τ` (`stabEquivAut`). With Mathlib's stabilizers `|Aut(E_i)| = 4`, `|Aut(E_ρ)| = 6` (`card_aut_I`, `card_aut_ρ`), so the Brandt class weights are `|Aut(E)|/2` and Eichler's elliptic terms at 167 are `H(4) = 2/|Aut(E_i)|`, `H(3) = 2/|Aut(E_ρ)|` (`corner_weights_aut`, `eichler_weights_aut`).

**`j`.** Mathlib's `j` of the curve of a lattice is the lattice `j` (`j_weierstrassCurve`), so an elliptic curve over `ℂ` with the `j` of a lattice is a change of variables of that lattice's curve (`iso_of_j_eq`). Turok's universes: the Legendre curve with `x = 3` is the curve of `ℤρ + ℤ`, with `x = 0` or `x = 9/2` the curve of `ℤi + ℤ` (`turok_three_iso`, `turok_zero_iso`, `turok_nine_halves_iso`). Lattices: `G_n(αL) = α^{−n}G_n(L)` (`G_scale`), so `j(αL) = j(L)` (`jLattice_scale`); conversely equal `j` give `β ≠ 0` with `β⁴g₂' = g₂`, `β⁶g₃' = g₃` in each of the three cases `g₂ = 0`, `g₃ = 0`, neither (`exists_unit_of_j_eq`), and the FLT body's `lattice_eq_of_g2_eq_of_g3_eq` gives the scaling (`jLattice_eq_iff`); `j = 0` and `j = 1728` exactly on the scalings of `ℤρ + ℤ` and `ℤi + ℤ` (`jLattice_eq_zero_iff`, `jLattice_eq_1728_iff`).

**The locus.** Every Gaussian rational `a + it` has complex multiplication (`isCM_gaussian`), so the locus is dense in `ℍ` (`hodge_locus_dense`) and every shape of the Gowdy symmetry torus is a limit of shapes with `NS` of rank 4 (`gowdy_locus_dense`); each point of the locus is a root of one of countably many integer quadratics, so it is countable (`hodge_locus_countable`).

**What it teaches.** What `RH.CMCorners` cited from Deuring and from the theory of `j` is read off the torus: the weight of a Brandt class at a corner counts the symmetries of the corner's curve, and Turok's two universes are the two CM curves, not curves sharing their `j`. And the Hodge locus has the shape the general theory predicts: a countable set of special shapes, dense among all of them.

**Triviality.** `smul_eq_self_iff` is the Möbius formula cleared of its denominator; the scaling laws are a reindexing of the Eisenstein sums; density uses only the Gaussian rationals. The content is the bijection with the stabilizer, the two curve isomorphisms, and the classification of lattices by `j`.

**Not here.** The Néron–Severi lattice of the algebraic surface `E × E` (cited), codimension `≥ 2`.

## 105. The cycles with two runs of odd steps are finitely many, with no certificate, 2026-12-27

Tom: "Two runs", "Extend the run identity to cycles with two odd runs; no numerical certificate". `Vendor/Whole/Dec27/Collatz/CycleTwoRuns.lean`, 12 theorems with `#print axioms`, standard axioms.

**What was there.** §103: the run identity `2^k (x_k + 1) = 3^k (n + 1)` (`odd_run`), the residue `n ≡ −1 mod 2^k` (`odd_run_dvd`), the even run (`even_run`), the one-run bound `circuit_run_le`, and `RH.TwoLogs.twoLog_lower`.

**The run identity twice.** A two-run cycle (`TwoRun n k₁ l₁ k₂ l₂`: from `n`, `k₁ ≥ 1` odd steps, `l₁` even, `k₂ ≥ 1` odd, `l₂` even, back to `n`) has its two starts `n` and `b` tied by `2^{k₁}(2^{l₁} b + 1) = 3^{k₁}(n + 1)` and `2^{k₂}(2^{l₂} n + 1) = 3^{k₂}(b + 1)` (**`tworun_eq₁`**, **`tworun_eq₂`**). The product of the two is the class of the cycle, **`tworun_class`**: `2^K n b = (3^{k₁}(n + 1) − 2^{k₁})(3^{k₂}(b + 1) − 2^{k₂})`. Each factor lies between `3^k` times its start and `3^k` times its start plus one, so `3^m < 2^K` (`tworun_three_lt`), `2^K n b < 3^m (n + 1)(b + 1)` (`tworun_lt`), `K ≤ 2m + 1` (`tworun_K_le`), and **`tworun_logForm_lt`**: `0 < Λ < (n + b + 1)/(n b)`.

**The smaller start.** Let `s` be the smaller of `n`, `b` (**`tworun_small_start`**). Then `Λ < 3/s`. And `2^m ≤ 2(s + 1)³`: the run from `s` has `2^{k} ≤ s + 1` (the residue), carries `s` to the other start by less than `3^k ≤ (s + 1)²`, and the other run has `2^{k'} ≤` that start `+ 1`.

**The floor.** `exp(−3·10⁶ L⁴) ≤ Λ < 3/s` gives `s < 3 exp(3·10⁶ L⁴)`, then `2^K ≤ 2^{2m+1} ≤ 8(s + 1)⁶ < 32768 exp(18·10⁶ L⁴)`, so `K < 3.6·10⁷ L⁴ + 22` (`tworun_K_lt`), `L = max(41, ⌈log K⌉)`. **`tworun_bound`**: every cycle with two runs of odd steps has `K ≤ 1.1·10¹⁴`. Each `K` has finitely many patterns and each pattern at most one cycle (`pattern_cycle_iff`), so there are finitely many. `tworun_one`: `1 → 2 → 1 → 2 → 1` is one, so the bound is not empty.

**What it teaches.** The run identity turns each run into a factor of the class, and one factor is always tight: the smaller start. The divisibility of §103 enters only as the residue `−1 mod 2^k` of a run's start. That is enough with the clock determinants: the heat is below three over the smaller start, the floor bounds that start, and the start bounds every run. The same chain for `r` runs bounds `K` by a constant that grows with `r`, since each run can carry its start up by a power.

**Triviality.** `tworun_eq₁`, `tworun_eq₂` are §103's run identity; `tworun_class` their product. The content is `tworun_bound`, and no number is checked by a computer. **Not here:** that `1 → 2 → 1` is the only two-run cycle (Simons, 2005, by a computation below a bound); three or more runs.

## 106. Tom's surface: the Frobenius graphs of `C × C` are the CM graphs of `E × E`, 2026-12-27

Tom: "we have done this", to §104's "Not here", which said that `ℤ² ⊕ End` as the Néron–Severi lattice of `E × E` needs divisors on a product of curves "which no body in the tree builds". That was written without a search. `Vendor/Whole/Dec27/CMTorus/TomSurface.lean`, `RH.CMTorus.HodgeLocus`, 5 theorems with `#print axioms`, standard axioms.

**Found, by searching for surfaces, divisors, Picard groups, intersections and cycles over the whole disk.** Tom's `C × C` in `Vendor/Whole/Dec20/BsdRank/FrobeniusGraphs.lean` (the graphs `Γ_i` of the powers of Frobenius, their normalized intersections `graphNum`, `graphNum_frobenius`, Weil's positivity `GraphPositive t ↔ t² ≤ 4`, `ramanujan_iff_graphPositive`), credited the same morning in `1c66acb85`; the Hodge index on Pic of a smooth projective complex surface in `Vendor/Nov01/Hodge.lean` §3, from OpenAI's Seshadri pairing as named facts; and in the ported rank proof `OAI.NumberTheory.BSD.RADCOM.EC`, line bundles, `Space.Pic`, Cartier and relative graph divisors (`Ell/Cartier.lean`), the theorem of the square, the four-wall identity on `E³`, Künneth on products and the concentration of line-bundle cohomology on `Eⁿ`. For codimension `≥ 2`: grh-compact's point classes, also on products (`IsPointSum.cup_pointClass`), with Künneth surjectivity on `X × X` in every degree, and the Weil intake's top-degree Poincaré duality with Frobenius.

**The join.** On the primitive classes, orthogonal to both fibres, the intersection form of `NS(E_τ × E_τ)` is minus the trace form, `−2 Re(φψ̄)` (`prim_perp_ample`, `ns_prim_tau`). For an element `α` of norm `q`, the normalized pairing of the graphs of `α^{i+j}` and `αⁱ` is `graphNum (2 Re α/√q) j`: Tom's numbers for the Frobenius roots `α`, `ᾱ` (`graph_powers_numbers`). Tom's positivity then holds for every endomorphism of every torus, from the Weil bound through the tree's Hodge route (`graphPositive_of_end`), and his `ramanujan_iff_graphPositive` turns it into the Ramanujan bound of the CM element's trace (`ramanujan_of_end`).

**What it teaches.** Tom's surface and the CM torus are one lattice. On `C × C` over `𝔽_p` the graphs are those of the powers of Frobenius; on `E × E` over `ℂ` at a corner they are those of the powers of the complex multiplication. The intersection numbers are the same `2, t, t² − 2, …`, and the positivity Weil needs on the first is the Hodge index on the second.

**Triviality.** `graph_powers_numbers` is `αⁱᾱⁱ = qⁱ`, and the positivity is `|Σ cᵢuⁱ|² ≥ 0` for `u` on the unit circle. The content is the identification of the two lattices.

**Not here.** `ℤ² ⊕ End` against the rank proof's `Pic(E × E)` modulo numerical equivalence (its divisors have no intersection pairing in `RADCOM` to compare with, by the search); the Hodge classes on `Eⁿ` in codimension `≥ 2` as products of divisors (classical, not stated in the tree); OpenAI's result 032 (Lean at openai/math `0364b3e0`).

## 107. The twist of SU(3) climbs and grows: a quark link for each plaquette, 2026-12-27

Tom: "it climbs it twists and grows and make the SU3 know and keep going". `Vendor/Whole/Dec27/ColourClimb/{TurnSwap, ChargedSector, ColourClimb, TwistGrows}.lean`, `RH.ColourClimb`, 70 theorems with `#print axioms`, standard axioms.

**What was there.** The climb of the twist (`DefectClimb/CodeWords.lean`, on `RH.ToricCode.FluxBox`, Dec25) is for a central `z` with `z² = 1`. For an odd number of colours there is none (`RH.CentreFlux.fluxZ_odd`), so for SU(3) it said nothing. The states that the full centre leaves alone were there for every SU(N) (`RH.CentreFlux.TwistN`, `neutralZ`, `boxZ_double_le_neutral`, Dec24), and so was the axis exchange for `z² = 1` (`RH.ToricCode.tw_swap`). An area law at strong coupling for every SU(N) was there too, with the constant `1152 (1 − e^{−2β})` (`centre_deficit_area`, `wilson_area_strong_su`).

**It twists: read backwards, a twist is its inverse.** A face with its two directions exchanged has the inverse holonomy, so a factor on it is inverted (`FaceTurn`). **`twZ_swap`**: the trace over `t` steps on `a × b × c` twisted by `z` is the trace over `a` steps on `t × b × c` twisted by `z⁻¹`. For SU(2) the two are one. For SU(3) the two trialities change places, and the sum over the centre stays (`neutralZ_swap`).

**It climbs.** `chargedZ = boxZ − neutralZ`, the weight of the states that the centre turns. **`spectral_charged`**: it is a sum of powers of eigenvalues `≥ 0`. So doubling one side squares its share of the box and doubling both raises it to the fourth power (`charged_double`, `charged_plane`). **`charged_climbs`**: from one box with defect at most `1/16`, at most `(1/15)^{4^k}` after `k` doublings; **`climbs_everywhere`**: for every SU(N), where `SmallBox` holds, and with no hypothesis for `β ≤ 1/14`.

**It grows.** Strong coupling, every plaquette in, `N ≥ 3`, the constants the same for every `N`. `E` is the cost of a quark on one link.
- **`charged_low`**: a charged state of the full step pays a quark link in every layer of the cube (§102's `twist_colour`; the weight of the spatial plaquettes does not see the centre).
- **`twist_area`**: on `T × A × 2L₀ × 2L₀` the charged share is at most `e^{−(1−ε) E T A}`, for every doubling.
- **`twist_grows`**: on the slice `A × 2L₀ × 2L₀` a charged state's mass is at least `(1 − ε) E A`, less `log(16/15)`: one quark link for each unit of length.
- `charged_pos`, `charged_pos_box`: the charged sector is not empty. **`twist_angle`**: as a hole with the horizons `boxZ − chargedZ` and `chargedZ` the twist has an angle of at least `½((1 − ε) E T A − log 2)`.

**What it teaches.** The glueball and the twist are made of the same link. The glueball closes on itself, so it weighs four and stops there. The twist cannot close, so it weighs the side and grows with it. That is the difference between a mass and a string.

**Triviality.** The climb is that a sum of powers is at most squared when the period doubles. The rate comes from the first box, where the vacuum's share is paid once (§99). New are the exchange of sides for a twist of any order, that the charged sector is a sum of powers, and the rate of one quark link; the tree's rate for SU(2) on a slab was `log(15/8)/(2L₀²)`.

**Not here.** A slice whose thickness grows with the rest: `L₀` is fixed with `ε`, and on thicker slices the tree has only the area law with the constant that is not sharp. The bound of the tension from above is §111. Weak coupling.

## 108. The grh-compact route: the Hecke polynomial kills Frobenius, hence OpenAI's purity, with no local Langlands correspondence, 2026-12-27

Tom: "Write grh-compact route". `Vendor/Whole/Dec27/GLnPolarized/CompactRoute.lean` (`RH.GLnPolarized.Compact`), 18 theorems
with `#print axioms`, standard axioms.

**What was there.** grh-compact's `sphericalCompat_std` (`Ports/GrhCompact/Lib/GaloisRep/Main/SphericalAllRanks.lean`), proved:
every eigenform `f` on the definite `U(n)` over a CM field with its Weil data has an attached `ℓ`-adic `r`, and at every place
`w` where `f` is `K_w`-fixed, `r` is good at every place of `Ω` over `w` and the Hecke polynomial `Q_w` kills geometric
Frobenius (`SphericalCompat`). The tree used it for the E8 genus (`Vendor/Dec12/UnitaryTransfer.lean`). Its places are
Alpöge's word for word, on `Ω = AlgebraicClosure ℚ`. §93 reached OpenAI's `IsPure` through the local Langlands
correspondence.

**The join.** (a) `closureEquiv : K̄ ≃ₐ[K] Ω` and conjugation `galEquiv = autCongr`, continuous (`continuous_autCongr`: the Krull
topology is that of evaluation, OpenAI's `gal_continuous_eval`). (b) OpenAI's place `vsub (Prolong.canon v)` (§85's dictionary)
pulled back along it lies over `v`, carries `φ(v.arithFrob)` as a Frobenius and `φ(inertia)` in its inertia, by grh-compact's
`IsFrob.map`, and `ℓ` is a unit there when `v ∤ ℓ`. (c) `isRoot_of_mem_roots`: an eigenvalue of a matrix killed by `Q` is a root
of `Q`. (d) `isPure_of_polyKills`: with (b) and (c), `IsGoodAt` and `PolyKillsAt` at almost every place, roots of `Q_w` pure,
integral and in `E'`, give `IsPure (standard K)`. (e) `isPure_of_unitary`, `exists_isPure_of_unitary`: grh-compact's theorem fed in.

**What it teaches.** OpenAI's purity reads only the set of Frobenius eigenvalues: their sizes, integrality and field. "`Q_w`
kills Frobenius" puts that set inside the roots of `Q_w`; the multiplicities that `FrobEig` adds, and the local Langlands
correspondence that §93 uses to supply them, are never read. So for `π` from definite unitary groups the Galois side of the
`GL_n` Riemann hypothesis needs only Ramanujan for the Hecke eigenvalues, with their algebraicity. The two routes split the
cases: §93 covers every `π` of `Row0b` and uses the published local correspondence; this one covers `π` from definite `U(N)`
and uses none.

**Not trivial.** `IsPure` is a statement about OpenAI's frame on `AlgebraicClosure K`; the hypotheses are grh-compact's, on
`Gal(Ω/K)`; the content is the change of closure and the root containment. The inputs are satisfiable in shape (grh-compact's
classes hold for CM fields containing its roots of unity, eigenforms exist by its theorem); the Hecke-root purity is Ramanujan,
assumed.

## 109. The Riemann hypothesis for the Galois representations of definite unitary eigenforms, 2026-12-27

Tom: "Feed it in". `Vendor/Whole/Dec27/GLnPolarized/CompactZeros.lean`, 4 declarations with `#print axioms`, standard axioms.

**The join.** §108's `isPure_of_unitary` (grh-compact's spherical compatibility gives OpenAI's purity) into §66's theorems on
OpenAI's pole theorem: `zeros_on_line_of_unitary`, `rankinSelberg_zeros_on_line_of_unitary`, `irred_of_unitary`, and
`nontrivial_unitaryRealization` for the rank-`N ≥ 1` space.

**What it says.** For an eigenform `f` on the definite `U(N)` over a CM field (grh-compact's setting), with Hecke roots pure of
weight `w`, integral and in one number field: every zero of the completed `L`-function of its Galois representation, given the
functional equation, lies on `Re s = (w + 1)/2`, and so for the Rankin–Selberg product of two; a simple pole of the completed
self-product makes the representation absolutely irreducible.

**What it teaches.** The `GL_n` Riemann hypothesis of §66 now has a case with every Galois-side input but one discharged in Lean:
the representation exists and is compatible at almost every place (grh-compact, proved), its places and Frobenius are OpenAI's
(the change of closure, proved), and purity follows from the Hecke roots. What remains is analytic and automorphic: Ramanujan for
`f`, and the functional equation of the completed function.

**Not trivial.** The corollaries compose `isPure_of_unitary` with `Join.lean`; the content is that the purity hypothesis of §66 is
now supplied from grh-compact's proved theorem. The conclusion `Re s = (w + 1)/2` is about the given `Lf`, under its stated
Euler product and functional equation.

## 110. Every Collatz cycle is a list of runs, and a cycle with `r` runs has `K < (8·10¹³ · 3^r (r + 1))²` steps, 2026-12-27

Tom: "Build r runs", "Run decomposition for any cycle and a bound on K for each r; no certificate", and on the way "look you're need to use the marchinery in the prof to figure this out". `Vendor/Whole/Dec27/Collatz/CycleRuns.lean`, 16 theorems with `#print axioms`, standard axioms.

**The machinery used.** §103's run identity `odd_run` (`2^k (x_k + 1) = 3^k (x + 1)`), its residue `odd_run_dvd` (a run of `k` odd steps starts at `−1 mod 2^k`), `even_run`, `orbit_add_steps`; §105's product of run factors (`tworun_class`), here for any number of runs; the clock-determinant floor `RH.TwoLogs.twoLog_lower`. The one new piece is cutting a general cycle into runs.

**The decomposition.** `RunsFrom n u R`: from position `u` of the orbit of `n`, the list `R` of pairs `(k, l)` reads the steps as `k ≥ 1` odd then `l ≥ 1` even, run after run. **`runs_exist`**: a stretch of the orbit that begins with an odd step and ends with an even one is such a list (by the first even step, then the first odd step after it, and induction on the rest). **`cycle_decompose`**: on a cycle the least element `n₀` is odd (an even one halves) and the step before it is even (an odd one raises), so the cycle read from `n₀` is a list of runs of total length `K`.

**One run.** `run_step`: from a start `x` to the next start `x'`, `2^k (2^l x' + 1) = 3^k (x + 1)`, so `3^k x < 2^{k+l} x' < 3^k (x + 1)`, `2^k ≤ x + 1`, `x' + 1 ≤ (x + 1)³` (`run_facts`).

**Over the list.** With `P` the product of the starts and `Q` that of the starts plus one: `3^m x ≤ 2^K y` and `2^K y P ≤ 3^m x Q` (`runs_lower`, `runs_upper`), strict for a non-empty list; `Q n₀^r ≤ (n₀ + 1)^r P` when every element is at least `n₀` (`runs_min`); `Q ≤ 2^r P` (`runs_double`); and the chain from the residues, `2^m ≤ (x + 1)^{(3^r − 1)/2}` (`runs_chain`). On the cycle `x = y = n₀`, so **`runs_cycle_heat`**: `3^m < 2^K`, `0 < Λ < r/n₀`, `K < 2m + r`.

**The bound.** `exp(−3·10⁶ L⁴) ≤ Λ < r/n₀` gives `n₀ < r exp(3·10⁶ L⁴)`; the chain gives `2^K ≤ 2^r (n₀ + 1)^{2·3^r}`; so `K < 2r + 4·3^r r + 1.2·10⁷ · 3^r L⁴`, and with `L ≤ 50 K^{1/8}` (`Real.log_le_rpow_div`), **`runs_cycle_bound`**: `K < (8·10¹³ · 3^r (r + 1))²`. **`cycle_runs`**: every Collatz cycle is a list of `r ≥ 1` runs read from its least element, with that bound on `K`. For each `r` there are finitely many cycles with `r` runs.

**What it teaches.** The product of the run factors makes the heat at most the number of runs over the least element, and the residues make each start at most a power of the one before. Both are the run identity. With the clock determinants they bound a cycle by its number of runs. The bound grows like `9^r` because a run can lift the next start to a power of its own, and that growth is the whole remaining question: a bound on `K` that does not grow with `r` would leave finitely many cycles in all.

**Triviality.** The list lemmas are products of `run_step`; `runs_exist` is bookkeeping. The content is `cycle_runs`. **Not here:** a bound independent of `r`; that `1 → 2 → 1` is the only cycle with `r` runs for any `r`.

## 111. The string's tension is one quark link, from both sides, 2026-12-27

Tom: "Bound it from above. Prove the string's tension is at most one quark link; thickness stays fixed". `Vendor/Whole/Dec27/ColourClimb/{WordCut, OrbitAbove, StringAbove}.lean`, `RH.ColourClimb`, 50 new theorems (120 in the folder with `#print axioms`), standard axioms.

**What was there.** From below, §107's `twist_grows`: on the slice `A × 2L₀ × 2L₀` a state that the centre turns weighs at least `(1 − ε) E A`, less `log(16/15)`. From above, the trial state on one plaquette (`RH.FixedBox.act_trial`, Dec25, SU(2); `RH.ColourOrbits.Cut`, §102, every SU(N)), which gave the glueball its four links. For another weight, `k` Hurwitz class steps on every face, the tree has the tension of loops of width one as `k → ∞` (`RH.HurwitzGauge.step_tension`). For the Wilson weight there was no bound of a string from above.

**The cut.** Take away the weight of every plaquette that touches the line (`cutL`). The vacuum `χ` of the lattice cut this way does not depend on the links of the line (`cutL_free`), and the centre leaves it alone. Put a quark round the line and divide by the weights left out: `ψ = ℓ χ / σ`.
- **`glue_word`**: along any closed word that uses no link twice, the weights put the targets in their places, one factor `k` a link. By induction on the word.
- **`act_word`**: the full step takes `ψ` to `k^n λ_c σ ℓ χ`, an equality at every coupling. `χ` and `λ_c` are used and never computed, so the volume does not enter.
- **`orbit_above`**: if the turns of the word by the centre add to zero, there is a charged eigenvector at `k^n e^(−βD)` times the norm of the step or more, `D` a bound of the action that was cut.

**The line.** A straight line of length `a` touches plaquettes of action at most `8a` in its slice (`line_cost`).
- **`string_above`**: `N ≥ 3`, `0 < β ≤ 1/2`, **every** slice `a × b × c`: there is a charged state that weighs at most `(E + 10β) a`, `E = quarkCost N β` the cost of a quark on one link.
- **`string_tension`**, `string_su3`: with `twist_grows`, for every `ε` there are one `β₀` and one `L₀` for all `N ≥ 3` such that on `A × 2L₀ × 2L₀` the lightest charged state weighs between `(1 − ε) E A − log(16/15)` and `(1 + ε) E A`, for every doubling of `A`.
- **`twist_pinned`**: the angle of the twist as a hole lies between `½((1 − ε) E T A − log 2)` and `½((1 + ε) E T A + log(16/15))`.

**What it teaches.** The string is a line of quark links and nothing more: at strong coupling the lattice around it raises its weight by at most `10β` a link. The two halves do not have the same reach. The bound from above holds for every thickness with one constant, because the vacuum around the line drops out exactly. The bound from below reads its rate off one box, so it holds at that box's thickness only.

**Triviality.** `string_above` is a variational bound with one trial state. The content is that the trial state is moved exactly, in every volume, with a vacuum that nobody knows. `string_tension` is `string_above` beside `twist_grows`, once `10β ≤ ε E`.

**Not here.** The bound from below on slices whose thickness grows is §116. Weak coupling: the bound from above is proved up to `β = 1/2`, the one from below up to the `β₀` of `ε`.

## 112. The start ratios multiply to one: every start rides the naive staircase, and the `r` is its height, 2026-12-27

Tom: "Use the product", "Rework the chain so the start ratios multiply to one; aim for an r-free bound". `Vendor/Whole/Dec27/Collatz/CycleProduct.lean`, 10 theorems with `#print axioms`, standard axioms.

**The product.** The run identity `run_step` of §110, multiplied along a list of runs, is `2^K · y · ∏ bⱼ = x · ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})` (**`runs_class`**), the general form of `tworun_class` (§105). On a cycle `y = x`, so the start ratios `bⱼ₊₁/bⱼ` multiply to one: `2^K ∏ bⱼ = ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})` (**`runs_ratios_one`**). This is the identity whose sizes gave `Λ < r/n₀` in `runs_cycle_heat`; the product was already in the chain at the closure.

**The staircase.** Cut the runs after `j` of them (`runsFrom_append`). Then **`runs_staircase`**: `3^{mⱼ} n₀ ≤ 2^{Kⱼ} bⱼ` and `2^{Kⱼ} bⱼ n₀^j ≤ 3^{mⱼ} n₀ (n₀ + 1)^j`, that is `n₀ e^{−Λⱼ} ≤ bⱼ ≤ n₀ (1 + 1/n₀)^j e^{−Λⱼ}` with `Λⱼ = Kⱼ log 2 − mⱼ log 3` the heat of the first `j` runs. Each start is the least element carried up the naive staircase `3^{mⱼ}/2^{Kⱼ}`. **`cycle_staircase`** collects it for every cycle read from its least element.

**Where the `r` is.** The product of the ratios is the last step of the staircase, `Λ_r = Λ`; it says nothing about the steps before. A run of `kⱼ` odd steps needs `2^{kⱼ} ≤ bⱼ + 1`, and `bⱼ` is `n₀ e^{−Λⱼ}`: the odd steps are paid for by the height `−Λⱼ` of the staircase, and the height can grow with every run (a run raises the next start by up to `(3/2)^{kⱼ}`). That height is the `r` of `cycle_runs`. And a bound with no `r` at all is false as stated for every cycle: `1 → 2 → 1` gone round `t` times is a cycle of `2t` steps read as `t` runs (**`trivial_repeat_runs`**). An `r`-free bound can only be for the least period.

**What it teaches.** The product of the start ratios is the class of the cycle, and the class is one number; the staircase between the start and the closure is the rest of the cycle, and none of the class identities see it. To bound the least period without `r` one has to bound the staircase's height, and the sizes do not: the height is held down only by the divisibility of §103, `2^K − 3^m ∣ S`, which is a condition at the primes of `2^K − 3^m`, run by run.

**Triviality.** `runs_class` multiplies `run_step`; `runs_staircase` is `runs_lower`, `runs_upper`, `runs_min` on a prefix; `trivial_repeat_runs` is arithmetic. **Not here:** an `r`-free bound for the least period.

## 113. Every run ends at `−1 mod 3^k`, and so does every loop of fractions: the 3-adic residue caps nothing the 2-adic one did not, 2026-12-27

Tom: "Use the 3-adic residue", "Add end ≡ −1 mod 3^k to the chain and try to cap the staircase height". `Vendor/Whole/Dec27/Collatz/CycleResidue.lean`, 10 theorems with `#print axioms`, standard axioms.

**The residue in the chain.** The run identity `odd_run`, `2^k (y + 1) = 3^k (b + 1)`, with the 2-adic residue `2^k ∣ b + 1` (`odd_run_dvd`), gives one odd part `a` for both ends of the run: `b + 1 = 2^k a`, `y + 1 = 3^k a` (**`odd_run_end`**, `odd_run_end_dvd`). On a run of a list, with `b'` the next start, `b + 1 = 2^k a`, `2^l b' + 1 = 3^k a`, `a` odd (`run_residues`); on every run of a cycle read from its least element (**`cycle_residues`**). With both residues the cycle is the chain of odd parts `3^{kⱼ} aⱼ = 2^{lⱼ}(2^{kⱼ₊₁} aⱼ₊₁ − 1) + 1`.

**What it caps.** As a size, `3^k ≤ y + 1` (`run_end_ge`) is `2^k ≤ b + 1` read at the other end of the run (**`run_end_size_of_start`**): it bounds the run by its start exactly as the 2-adic residue did, and the staircase of §112 climbs as before. As a congruence it is local at 3, and there every loop point is integral: for every pattern, on a run of `k` odd steps of its loop of fractions, `(y + 1) · 2^{i+k}(2^K − 3^m) = 3^k z` with `z` whole (**`pattern_end_residue`**, from `pat_run` and `pat_denominator`), and `2^K − 3^m` is prime to 3 (`gap_not_three`). `1/5 → 4/5` ends at `4/5 + 1 = 9/5 = 3²/5` (`fifth_end_residue`).

**What it teaches.** Both residues, `−1 mod 2^k` at the start of a run and `−1 mod 3^k` at its end, are conditions at the primes 2 and 3, and the loops of fractions satisfy them too, since `2^K − 3^m` is prime to 6 (§103). Their sizes are one size. So adding the 3-adic residue does not cap the staircase: anything proved from the sizes and the residues at 2 and 3 also holds for the loops of fractions. What separates a cycle of whole numbers is integrality at the primes of `2^K − 3^m`, which is `2^K − 3^m ∣ S` (`pattern_cycle_iff`), and the height has to be capped there if at all.

**Triviality.** `odd_run_end` divides `odd_run` by `2^k`; `pattern_end_residue` clears denominators. **Not here:** a cap on the staircase height.

## 114. The Hodge ring of `Eⁿ` at a corner is generated by divisors, and its point class is grh-compact's top wedge, 2026-12-27

Tom: "Prove it on Eⁿ", "Divisor generation of Hodge classes on Eⁿ, joined to grh-compact's point classes". `Vendor/Whole/Dec27/CMTorus/{HodgeRing, HodgeRingGrh}.lean`, `RH.CMTorus.HodgeRing`, 46 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`.

**Found.** §106 listed it under "Not here": classical, not stated in the tree. A search for Hodge rings and classes, `ExteriorAlgebra`, wedges, point classes, `cup_pointClass` and `formBasis` found grh-compact's Hodge cohomology (`Ports/GrhCompact/Lib/Cohomology/Hodge/HodgeSite.lean`: coefficient `exteriorAlg : (A, A^ι) ↦ ⋀_A A^ι`, cup product its multiplication `mulPairing`, the wedge basis `HodgeTest.formBasis`), its symbol class `[dT/T]` with coefficient `volumeForm = dT₁ ∧ ⋯ ∧ dT_d` (`GrothendieckSymbol.lean`), point classes and `IsPointSum.cup_pointClass` (`PointClass.lean`, `PointClassProduct.lean`), and Künneth by `ExteriorAlgebra.basis_mul_of_disjoint` (`Kunneth.lean`). It also found `CMTorus/HodgeLocus` (`IsCM`, the jump 3 → 4 on `E × E`) and OpenAI's result 032, for simple CM abelian varieties, Lean at openai/math `0364b3e0`, not on disk.

**The theorem.** `H^*(Eⁿ_τ, ℂ)` is modelled as `Λ n = ⋀_ℂ ℂ^{2n}` on `dx₁ … dxₙ dy₁ … dyₙ`:
- the rational structure is the ℚ-span of wedges of these (`RatH`);
- `H^{p,q}` is spanned by `dz_I ∧ dz̄_J` with `dzᵢ = τ dxᵢ + dyᵢ` (`Hpq`);
- the Hodge classes are `Hdg^p = RatH(2p) ∩ H^{p,p}`.

At a CM shape every Hodge class of degree `2p` is a ℚ-combination of products of `p` rational `(1,1)` classes (`hodge_classes_generated_by_divisors`). The proof has three steps:
1. `H^{p,p} = (H^{1,1})^p` over ℂ (`Hpq_eq_pow`).
2. At CM τ the rational classes `Dᵢⱼ = dxᵢdyⱼ − dyᵢdxⱼ` and `Sᵢⱼ = 2|τ|² dxᵢdxⱼ + (τ + τ̄)(dxᵢdyⱼ + dyᵢdxⱼ) + 2dyᵢdyⱼ` span `H^{1,1}`, since `dzᵢdz̄ⱼ = ½Sᵢⱼ + ½(τ − τ̄)Dᵢⱼ` (`pair_mem_span_Hdg`).
3. Descent: a rational vector in the ℂ-span of rational vectors is in their ℚ-span (`descent`, by a ℚ-linear `π : ℂ → ℚ` with `π 1 = 1`).

**The point class.** `∏ᵢ dxᵢdyᵢ` has these properties:
- it is a product of `n` divisor classes (`pointClass_eq_prod`);
- it is a Hodge class of degree `2n` at every `τ ∉ ℝ`, CM or not (`pointClass_mem_Hdg`);
- it is not zero (`pointClass_ne_zero`);
- it is ± the top wedge `(bas n).ExteriorAlgebra univ` (`pointClass_eq_sign_top`).

**The join with grh-compact.** Take the test pair `(ℂ, ℂ^{Fin (n+n)})`.
- grh-compact's Hodge coefficient there is `Λ n` (`exteriorAlg_test`, `rfl`).
- Its `formBasis` is the wedge basis of `dx, dy` (`formBasis_test`, `rfl`).
- The point class of `Eⁿ` is ± the top `formBasis` element (`pointClass_eq_formBasis`). That element is the coefficient `volumeForm` gives `[dT/T]` in degree `2n`.
- Two `formBasis` wedges on disjoint index sets multiply to the signed wedge of their union (`formBasis_mul_disjoint`, Mathlib's `basis_mul_of_disjoint`). This is the Künneth step behind `cl(z) × cl(w) = cl(z, w)`.

`∏ᵢ cl(ptᵢ) = ± cl(pt)` in `Λ n` is that product rule applied `n` times, as `cup_pointClass` is in Hodge cohomology.

**What it teaches.** In this proof the CM hypothesis is used once, and it is a fact about τ: its trace and norm are rational. The `Dᵢⱼ` are rational at every shape. The `Sᵢⱼ` are rational exactly when `τ + τ̄` and `ττ̄` are, which is `IsCM`. By anticommutation `Dᵢⱼ = Dⱼᵢ` and `Sᵢⱼ = −Sⱼᵢ` (with `Sᵢᵢ = 0`), so they give `n(n+1)/2 + n(n−1)/2 = n² = dim H^{1,1}` classes. On `E × E`, `D₁₁, D₂₂, D₁₂` are the three classes of every shape and `S₁₂` is the fourth class at the corners. So the jump 3 → 4 of `HodgeLocus` is what closes `H^{1,1}`, and products of `(1,1)` classes then fill every `H^{p,p}`. The point class needs no CM: it is built from the `Dᵢᵢ = 2dxᵢdyᵢ` alone.

**Triviality.**
- `Hdg n τ n` contains the nonzero point class, so the main inclusion is not about an empty set.
- Without CM the route fails at step 2, so the statement is not the same expression on both sides.
- `exteriorAlg_test` and `formBasis_test` are `rfl`. They are identifications: their content is that grh-compact's coefficient is this ring.
- `formBasis_mul_disjoint` is Mathlib's lemma stated at grh-compact's basis.

**Not here.**
- That the rational `(1,1)` classes of the model are divisor classes: Lefschetz `(1,1)`, cited as in `CMTorus` (`NS(E × E) = ℤ² ⊕ End`).
- Non-CM shapes, where the `Dᵢⱼ` alone do not span `H^{1,1}`. The classical proof there is invariant theory of the Mumford–Tate group, not stated in the tree.
- grh-compact's `HodgeH` (Ext over all test pairs) against the de Rham ring of the torus. The two meet at the coefficient algebra, its basis and its product rule, not as cohomologies.
- OpenAI's 032.

## 115. At each prime of the gap the reciprocal heights of the staircase add up to zero; `1 → 2 → 1` is the one cycle whose gap has no primes, 2026-12-27

Tom: "Primes of the gap", "Write S ≡ 0 mod p for each prime p of 2^K − 3^m in Lean, then chase it". `Vendor/Whole/Dec27/Collatz/CycleGapPrimes.lean`, 7 theorems with `#print axioms`, standard axioms.

**`S` as heights.** The sum the `+1`s leave, solved from its recursion in any field where `3 ≠ 0`: `3S = 3^m Σ_{odd j < K} 2^j/3^{c(j)}` (**`patGap_heights`**), `c(j)` the odd steps before step `j`. The term `2^j/3^{c(j)}` is one over the height `3^{c(j)}/2^j` of the naive staircase of §112 at step `j`.

**The condition at the primes.** Over `ℚ`, on a cycle, `3n(2^K/3^m − 1) = Σ_{odd j} 2^j/3^{c(j)}` (**`cycle_heights`**): the reciprocal heights add up to `3n(e^Λ − 1)`. At every prime `p` of the gap: `p ≠ 2, 3`, `2^K ≡ 3^m`, `S ≡ 0`, and `Σ_{odd j} 2^j (3^{c(j)})⁻¹ ≡ 0 mod p` (**`cycle_heights_mod`**). A pattern carries a whole-number cycle exactly when `S ≡ 0` modulo every prime power of the gap (`pattern_cycle_iff_primes`, with `Nat.dvd_iff_prime_pow_dvd_dvd`).

**The chase.** **`gersonides`** (Levi ben Gershon, 1343): `2^K = 3^m + 1` only for `(1, 0)` and `(2, 1)`, since `3^m ≡ 1` or `3 mod 8` and `2^K ≡ 0 mod 8` from `K = 3` on. So a cycle has gap `1` exactly when `K = 2`, `m = 1`, and its window (`cycle_window`) puts its start at `1` or `2`: it is `1 → 2 → 1` (**`cycle_gap_one`**). **`nontrivial_cycle_prime`**: every other cycle has a prime `p ≥ 5` of its gap at which the reciprocal heights add up to zero.

**What it teaches.** One sum, `Σ_{odd j} 2^j/3^{c(j)}`, the reciprocal heights of the staircase, carries the cycle in both places: over `ℚ` it is `3n(e^Λ − 1)`, the heat times the start, and at each prime of the gap it is zero. The trivial cycle is the one whose gap has no primes, so it asks nothing; every other cycle asks the sum to vanish at a prime of `2^K − 3^m` that is at least 5. The heights that the staircase leaves free over `ℚ` (§112) are the same heights that have to cancel modulo the primes of the gap.

**Triviality.** `patGap_heights` solves a recursion, `cycle_heights_mod` reduces `cycle_dvd` mod `p`, `gersonides` is classical. **Not here:** a prime at which the sum cannot vanish, which would exclude a cycle.

## 116. The string's tension on every thickness, 2026-12-27

Tom: "go for it make sure you use what we have", on the bound from below when the thickness grows. `Vendor/Whole/Dec27/ColourClimb/{CentreSheets, StringThick}.lean`, `RH.ColourClimb`, 37 new theorems (157 in the folder with `#print axioms`), standard axioms.

**What was there, and is used by name.** On `(ℤ/L)⁴`, where every side grows, a twist by a centre element of prime order takes at most the share `L² (576 (1 − e^(−2β)))^(L²)` from `Z` (`RH.ToricCode.centre_deficit_area`, Dec25). It goes by deletion (`deletion_deficit_le`) and the count of the odd sheets modulo `q` (`sum_oddSheetsQ_plane_le`, `sq_le_card_of_mem_oddSheetsQ`). The purity of a box at every side from one box (`RH.OneBox.Box.whole`, `between`, `scale`, Dec23). A quark link is at least `β/(8N²)` (`quarkLink_ge`, §102). The charged sector, its doublings, and the bound from above (§107, §111).

**The missing piece.** The charged states of `SU(N)` are those that the whole centre turns, of order `N`, and the sheets were for a prime. The prime was needed at one step only: a linear form that separates a word from the words that link fields make. **`exists_codeword`** does it with a character of `ℤ/N`, for every `N`. (`exists_oddSheetQ_subset` is split at that step, its statement unchanged.) **`charged_sheets`**: for every `N` and `L`, the charged share of the box `L⁴` is at most `L² (576 (1 − e^(−2β)))^(L²)`.

**From the share to the string.** `N ≥ 3`, `0 < β ≤ 1/2500`, every plaquette in, `E = quarkCost N β`.
- `purity_at`, `cube_le_norm`: `Z(L⁴) ≤ (80/79) ‖T‖^L` for every `L ≥ 6`.
- **`string_cube`**: on `L × L × L`, every `L ≥ 6`, a charged state has at most `2 (1152 β)^L` of the vacuum's eigenvalue. `string_cube_cost`: it weighs at least `(E − log(9216 N²)) L − log 2`.
- **`string_thick`**: on `A × B × B` with `B = 6·2^j` and `A = 2^(k+1) B`, at most `(80/79) (1280 β)^A`: any thickness, any longer length.
- **`tension_every_thickness`**, `tension_su3`, **`tension_every_side`**: for every `N ≥ 3` and `ε` there is one `β₀` for all these slices at once, and the lightest charged state weighs `E A` up to `ε`, from both sides, but for a constant.

**What it teaches.** The tension belongs to the string and not to the box. Deletion compares the same box with and without the twist, so whatever the volume adds is in both and drops out, and only the sheets that carry the flux are left. With the vacuum of the cut lattice (§111) the volume drops out from above too. So both bounds now hold however thick the slice is.

**Triviality.** The content from below is deletion and the count, read as a mass. The count is not sharp: `E − log(9216 N²)` against `E`. The two sides meet for small `ε` only because `E` grows like `log(1/β)`. At `β = 1/2500` the bound from below is `log(2500/1152)`, about 0.77 for each unit of length, where for `SU(3)` `E` is about 10.7 to leading order.

**Not here.** One `β₀` for every `N` when the thickness grows: the count does not see the `1/N²` of a quark link, so `β₀` goes down with `N`; at fixed thickness §111 has one for all. Weak coupling. One for every `N` and every slice: §133.

## 117. The prime 5 of the gap: `K ≡ 3m mod 4`, and an alternating sum over the odd steps, 2026-12-27

Tom: "Only p = 5", "Do the prime 5 fully first (K ≡ 3m mod 4); leave the rest". `Vendor/Whole/Dec27/Collatz/CycleFive.lean`, 10 theorems with `#print axioms`, standard axioms.

**When 5 and 25 divide the gap.** Mod 5 the number 2 has order 4 and `3 = 2³`, so `5 ∣ 2^K − 3^m` exactly when `K ≡ 3m mod 4` (**`five_dvd_gap_iff`**). Mod 25, 2 has order 20 and `3 = 2⁷`, so `25 ∣ 2^K − 3^m` exactly when `K ≡ 7m mod 20` (**`twentyfive_dvd_gap_iff`**). The injectivity of `2^a` on exponents below the order is checked over `ℕ`.

**What the cycle condition says at 5.** §115's identity in any ring where 3 has an inverse `u` (`patGap_heights_inv`): `3S = 3^m Σ_{odd j} 2^j u^{c(j)}`. Mod 5, `u = 2` and `2 · 2 = −1`, so with `d(j) = j − c(j)` the halvings before the odd step `j`, **`five_dvd_patGap_iff`**: `5 ∣ S ⟺ Σ_{odd j} (−1)^{c(j)} 2^{d(j)} ≡ 0 mod 5`. The odd steps, taken in order, alternate in sign, and each is weighted by two to the number of halvings before it. Counted: `5 ∣ S ⟺ N₀ + 2N₁ + 4N₂ + 3N₃ ≡ 0 mod 5`, with `N_r` the odd steps `j` with `j + c(j) ≡ r mod 4` (**`five_count`**). Mod 25, `u = 17` and `2 · 17 = 9`: `25 ∣ S ⟺ Σ_{odd j} 9^{c(j)} 2^{d(j)} ≡ 0 mod 25` (**`twentyfive_dvd_patGap_iff`**).

**On a cycle.** If `K ≡ 3m mod 4` the alternating sum vanishes mod 5 (**`cycle_five`**); if `K ≡ 7m mod 20` the 9-sum vanishes mod 25 (**`cycle_twentyfive`**). A pattern with a single odd step never passes at 5, its sum being one power of 2 (`five_one_odd`); `odd, even, even` (`K = 3`, `m = 1`, gap 5, the loop `1/5 → 4/5 → 2/5`) is ruled out there (`fifth_at_five`).

**What it teaches.** At 5 the ratio `2/3` of the staircase is `−1`, so a step up the staircase is a change of sign: the cycle condition at 5 is that the odd steps, signed alternately and weighted by the halvings before them, cancel. A quarter of all `(K, m)` have 5 in the gap, and for those the condition is one linear relation mod 5 among four counts.

**Triviality.** §1 is the discrete logarithm of 3 to base 2 mod 5 and mod 25; §2 reduces `patGap_heights_inv`. **Not here:** `5³` and higher; the other primes, as Tom asked.

## 118. In how many directions a Myers–Perry hole is unstable, by dimension and symmetry, 2026-12-27

Tom asked for the Ricci flow of the Myers–Perry holes by dimension and symmetry, then "Prove the count. All of it in Lean for even D, on horizonFn and kap; the flow link stays cited". `Vendor/Whole/Dec27/HoleDirections/{Area, Second, Planes, Count, TurnedPlanes}.lean`, `RH.HoleDirections`, 77 theorems with `#print axioms`, standard axioms.

**What was there.** The hole stands still under the Ricci flow, in every even dimension, for any spins and at every size (`RH.HoleQuasicrystal.stands_still`, `every_size`). Its horizon function, its rates and its surface gravity come from the metric (`horizonFn`, `mpOm`, `kap`, `temperature_from_metric`), and `κ r + ½ = ∑ r²/(r² + aᵢ²)` (`temperature_is_plaquettes`). A first law for equal spins (`RH.PenroseProcess.mp_first_law`). There was no second derivative, no heat capacity and no count of directions.

**The function.** `D = 2n + 2`, mass parameter `μ`, momenta `Jᵢ = μ aᵢ`. `areaOf` is `μ` times the largest root of `horizonFn`. **`horizon_pos`**: a root with `κ > 0` is the outer one. **`area_smooth`**: there the area is a smooth function of mass and momenta, by the implicit function theorem. **`first_law`**, for any spins: `κ dA = n dμ − ∑ Ωᵢ dJᵢ`, with the tree's `kap` and `mpOm`. So the hole is a stationary point of `M − TS − ∑ ΩᵢJᵢ` at its own temperature and rates (`stationary`), and `unstable` is the number of negative directions of its true second derivative there (Mathlib's `sigNeg`, `unstable_isGreatest`).

**The count.**
- **`size_direction`**, `count_split`: a change of size is one unstable direction, for any spins in any dimension, orthogonal to every change of the spins at fixed mass.
- **`apart_value`**: planes with the same spin `b`, pulled apart at fixed sum, have the value `(r² − b²)/(μ(r² + b²)²) ∑ xᵢ²`, whatever the other planes do. `block_opens`: so `p` equal spins past the radius give at least `p` unstable directions.
- `together_stable`: equal spins changed together at fixed mass are stable up to the full spin.
- **`count`**: for every `n ≥ 1` and every equal spin `b` below the full one, `b² < (2n − 1) r²`, the hole is there, it is stationary, and it has `1` unstable direction for `b² ≤ r²` and `n` for `b² > r²`.
- `one_slow`, `one_fast`: with one spin the second direction opens at `(D − 5) b² = (D − 3) r²`.
- **`countH_fast`**, `finrank_apartH`, `turned_same`: with the planes free to turn, the spins a Hermitian matrix, the number goes from `1` to `n²`. The `n² − 1` that open are the matrices of trace zero, one representation of `U(n)`. **`eight_opens`**: in eight dimensions eight, the `8` of `SU(3)`.

**At the opening.** `kap_open`: `κ r = (n − 1)/2`, `n` the number of planes. `open_is_half`: each plane's plaquette has `(½tr U)² = ½`. `kerr_opens_cold`: with one plane it is the full spin itself.

**What it teaches.** Size and symmetry are two different things that can give way. The size gives way always, and keeps all the symmetry. The symmetry gives way at one spin, `b = r`, the same in every dimension, and all of it at once. In four dimensions that spin is the full spin, so Kerr never gets there. From six dimensions on there is room past it.

**Triviality.** Not by definition: the area is a root of the tree's polynomial and its second derivative is Mathlib's. The value on pulled-apart spins is short once the first law is there. The threshold for one spin is known (Emparan and Myers, cited from memory), and it comes out of the same formula.

**Not here.** That an unstable direction grows under the Ricci flow. That is in the literature (Headrick and Wiseman; Monteiro, Perry and Santos; Dias, Figueras, Monteiro, Reall and Santos), cited from memory. Ripples of the horizon that lead to no other Myers–Perry hole; odd dimensions; that the `8` has to do with gluons beyond the symmetry.

## 119. The tower of 5: 3 as a power of 2 mod every power of 5, and the stall at 125 is a gap, 2026-12-27

Tom: "Pretty sure somthing was not working every power of degress 25", "maybe that is the reset", "put in lean". `Vendor/Whole/Dec27/Collatz/CycleFiveTower.lean`, 12 theorems with `#print axioms`, standard axioms.

**Every power of 5.** Lifting the exponent at 5 (`padicValNat.pow_sub_pow`, `16 − 1 = 15 = 5 · 3`): `5^e ∣ 16^n − 1 ⟺ 5^{e−1} ∣ n` (`five_pow_dvd_sixteen_pow_sub_one`), so **`five_pow_dvd_two_pow_sub_one_iff`**: `5^e ∣ 2^K − 1 ⟺ 4 · 5^{e−1} ∣ K` for every `e ≥ 1`. The order of 2 mod `5^e` is `4 · 5^{e−1} = φ(5^e)`: 2 is a primitive root at every level, the one check being `2⁴ = 16 ≢ 1 mod 25`. Then `5^e ∣ 2^x − 2^y ⟺ 4 · 5^{e−1} ∣ x − y` (`five_pow_dvd_two_pow_sub_two_pow`), and the powers `2^a`, `a < φ(5^e)`, fill the units mod `5^e`, so 3 is one of them (**`three_is_two_pow`**).

**The 5-part of every gap.** If `3 ≡ 2^a mod 5^e`, then `5^e ∣ 2^K − 3^m ⟺ K ≡ am mod 4 · 5^{e−1}` (**`five_pow_dvd_gap_iff`**), and an exponent that works mod `5^{e+1}` is congruent mod `4 · 5^{e−1}` to one that works mod `5^e` (`tower_lift`). `125 ∣ 2^K − 3^m ⟺ K ≡ 7m mod 100`, `625 ∣ 2^K − 3^m ⟺ K ≡ 107m mod 500`.

**The stall.** The exponents are `3, 7, 7, 107, 607` mod `5, 25, 125, 625, 3125` (`tower_levels`), each the one below plus `4 · 5^{e−1}` times a digit: `1, 0, 1, 1`. The `0` is the stall at 125: `2⁷ − 3 = 125 = 5³` exactly, not divisible by 625 (**`tower_stall`**). And `2⁷ − 3¹` is the gap of the cycle equation at `K = 7`, `m = 1` (`stall_is_gap`): the reset is a gap of the Collatz equation that is a pure power of 5.

**The 25 of Henriksson's paper.** Tom's "degree 25" is hexagon:2612.03876v1 (Henriksson, a degree-25 function in the full Selberg class with zeros off the line), in the tree since 19 December as `Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean` (`SelbergZeros.not_selbergGRH`, `SelbergZeros.Paper.degree25_counterexample`) with `Vendor/Whole/Dec24/InversionPath/Degree25.lean`: there 25 is the least odd degree with an integer weight in the window at the short-interval exponent `4/5` (`degree25_least`, `degree25_unique`), and the generic local factor `1 − X²⁵` carries the golden quadratics exactly at degrees divisible by 5 (`golden_divides_iff`). That 25 comes from the exponent `4/5`; the stall comes from `2⁷ − 3 = 5³`. Both are the prime 5; no theorem here joins them.

**Triviality.** Lifting the exponent is classical, the tower is arithmetic. **Not here:** `5^e ∣ S` past 25; a join to the degree-25 paper.

## 120. The divisor classes of `Eⁿ` are grh-compact's Riemann forms: Lefschetz `(1,1)` at a corner in Appell–Humbert form, 2026-12-27

Tom: "why don't you look for where that might be", after §114 listed two pieces as work left without a search for either: non-CM shapes, and grh-compact's Hodge cohomology against the torus's ring. `Vendor/Whole/Dec27/CMTorus/HodgeRingTheta.lean`, `RH.CMTorus.HodgeRing`, 30 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`.

**Searched.** All of disk, for first fundamental theorem, invariant theory, Mumford–Tate, Hodge group, Tate and Weil classes, Lefschetz, hard Lefschetz, sl₂, Howe, de Rham, Betti, comparison theorems, abelian varieties, and Riemann forms.

**Not found, the non-CM piece.**
- No invariant theory of SL₂ is in any Lean on disk. Mathlib's `Algebra/Lie/Sl2.lean` has sl₂-triples and primitive vectors only.
- OpenAI's `Transcendence/MumfordTate` survives in `Ports/OpenaiErh` as four Laurent, Puiseux and jet files of the BSD import cone. `Modularity/Base.lean` cites a `MumfordTate.Companions` that is not on disk.
- OpenAI's 032, and their "Weil classes and Hodge classes on abelian powers", are in the catalogue `intake/raw/openai_bridge/CONTENTS.md` with no Lean on disk. That folder's `lean/` holds their Bridge and Thesis code only.

**Not found, the comparison.** Nothing on disk computes `H^*(Eⁿ)` as a ring in any theory.
- grh-compact's `HodgeH` is Ext over all test pairs, with no computation for abelian varieties.
- The Weil intake (`intake/raw/axiommath_weil/Weil/AlgebraicGeometry/ComplexPoints`) proves Artin's comparison for every projective scheme over ℂ, Betti numbers as integral ranks, and an alternating pairing on `H¹` of a curve. It has no products and no abelian varieties.
- The rank proof's `RADCOM/EC/H` has Čech cohomology of line bundles, Künneth with an acyclic factor, and concentration in degree 1 for negative degree on a curve (`EC/C11`). It has no ring.
- Alpöge's `Ports/AlpogeRow0b/Development/AbelianVarietyTheory` is p-adic Hodge theory of Galois representations.

**Found and wired: grh-compact's complex abelian varieties.** In `Lib/Shimura/Uniformisation`:
- `LatticeForm`, `RealComplexForm.riemannForm` with `E(u, v) = Im(B(u, v) − B(v, u))/2π`, `IsAppellHumbert` (Re B symmetric, a semicharacter `χ`), `IsPosRiemann` and `thetaSpace`, all in `LieExponential.lean`;
- `Uniformisation.appell_humbert`, which reads a projective embedding as such a datum.

That is the line-bundle side of Lefschetz `(1,1)`, which §114 cited.

**The join.** On `Eⁿ_τ = ℂⁿ/(ℤτ + ℤ)ⁿ` with lattice basis `τeᵢ, eᵢ` (`latBasis`), the class of a form is its Riemann form in the coordinates `dx, dy` (`riemannClass`).
1. `Re B` symmetric makes `E` invariant under `i` (`riemannForm_I_smul`). The class is then `Σᵢⱼ ¼E(eᵢ, eⱼ)Sᵢⱼ + ½ Im τ E(ieᵢ, eⱼ)Dᵢⱼ` (`riemannClass_eq`), so it has type `(1,1)` at every shape (`riemannClass_mem_Hpq`).
2. A semicharacter forces `E` to be integral on the lattice: `χ(l + m) = χ(m + l)` gives `exp(2πi E) = 1` (`riemannForm_int_of_isAppellHumbert`). So every Appell–Humbert datum on `Eⁿ_τ` has a Hodge class (`riemannClass_mem_Hdg_of_isAppellHumbert`).
3. Conversely, the Hermitian pair `w ūₖvₗ + w̄ ūₗvₖ` has class `(Im w/2π)Sₖₗ − (Im τ Re w/π)Dₖₗ` (`riemannClass_hermPair`). So `Dₖₗ` (take `w = −π/Im τ`) and `Sₖₗ` (take `w = 2πi`) are classes of forms, and the class map is additive.
4. At a CM shape the Hodge classes of degree 2 are exactly the rational classes of forms with `Re B` symmetric (`Hdg_one_eq_formClasses`).
5. With `hodge_classes_generated_by_divisors`, every Hodge class of `Eⁿ` at a CM shape is a ℚ-combination of products of classes of grh-compact's line bundles (`hodge_classes_generated_by_line_bundles`).

**What it teaches.** The generators of §114 were "rational `(1,1)` classes", and calling them divisors was a citation. They are now Riemann forms in grh-compact's sense, and the two conditions of Appell–Humbert are the two conditions of a Hodge class:
- `Re B` symmetric is type `(1,1)`;
- the semicharacter is rationality, here integrality.

The `Sᵢⱼ` are the imaginary Hermitian pairs, and the `Dᵢⱼ` are the real ones scaled by `Im τ`. That is why only the `Sᵢⱼ` need the CM corner: their lattice values are `|τ|²` and `Re τ` times integers.

**Triviality.**
- `formClasses` is defined by forms. Its equality with `Hdg n τ 1` is the theorem, and it uses CM through descent.
- The forward direction holds at every shape.
- `riemannClass_mem_Hdg_of_isAppellHumbert` holds for every datum, and data exist (`B = 0`, `χ = 1`).

**Not here.**
- **That each form is a line bundle with sections.** This needs a semicharacter for each `B`, and positivity to be a difference of ample classes. grh-compact has `thetaSpace` and `IsPosRiemann`, but χ was not constructed here.
- **Non-CM shapes.** The route: a rational `(p,p)` class at non-CM `τ` is killed by `sl₂(ℚ)`, because the ℚ-Lie algebra of its stabilizer contains `J_τ` over ℝ, and a proper ℚ-subalgebra is a line (forcing CM) or a Borel (no elliptic element). Then the first fundamental theorem for SL₂ on `⋀(ℂ² ⊗ ℂⁿ)` gives the `Dᵢⱼ`. Neither step is on disk.
- **The ring `H^*(Eⁿ)` in Betti or Hodge cohomology.**

## 121. The test at 125: a sum of powers of 2 over the odd steps, 2026-12-27

Tom: "Do 5³ ∣ S", "Alternating-sum test at 125, using 3⁻¹ mod 125; no other primes". `Vendor/Whole/Dec27/Collatz/CycleFiveCube.lean`, 7 theorems with `#print axioms`, standard axioms.

**The test.** Mod 125, `3⁻¹ = 42` and `2 · 42 = 84`; `patGap_heights_inv` with `u = 42` gives **`onetwentyfive_dvd_patGap_iff`**: `125 ∣ S ⟺ Σ_{odd j} 84^{c(j)} 2^{j − c(j)} ≡ 0 mod 125`. The weight is the lower ones lifted: `84 ≡ −1 mod 5` (the alternating signs of §117) and `84 ≡ 9 mod 25` (`eightyfour_lifts`).

**In powers of 2.** From the tower (§119), `3 ≡ 2⁷ mod 125`, so `84 = 2 · 3⁻¹ ≡ 2^{−6} ≡ 2^{94}` (`eightyfour_eq_two_pow`, `2^{100} ≡ 1`), and **`onetwentyfive_dvd_patGap_iff_two_pow`**: `125 ∣ S ⟺ Σ_{odd j} 2^{(j + 93 c(j)) mod 100} ≡ 0 mod 125`. Each odd step contributes one power of 2; its exponent `j + 93 c(j)` advances by 1 at a halving and by 94 at an odd step, read mod 100.

**On a cycle.** If `K ≡ 7m mod 100`, so that 125 divides the gap (`onetwentyfive_dvd_gap_iff`), the sum vanishes mod 125 (**`cycle_onetwentyfive`**). The stall's own pattern, `K = 7`, `m = 1`, gap exactly 125, fails: one odd step leaves `S` a power of 2 (`stall_pattern_fails`).

**What it teaches.** At every power of 5 the test is the same shape: the ratio `2/3` of the staircase is a power of 2, `2^{1 − aₑ}`, so the cycle condition is a sum of powers of 2, one per odd step, with exponent `j − aₑ c(j)`. At 5 that exponent's parity gives the alternating sign; at 125 it is `j + 93 c(j) mod 100`.

**Triviality.** `patGap_heights_inv` reduced mod 125 and the tower's `3 ≡ 2⁷`. **Not here:** `5⁴` and higher; other primes.

## 122. Equal spins hold while the plaquette, gone round twice, has positive trace, 2026-12-27

Tom: "Write the join. One small Lean file: equal spins hold while ½tr(U²) > 0". `Vendor/Whole/Dec27/HoleDirections/Plaquette.lean`, `RH.HoleDirections`, 8 theorems with `#print axioms`, standard axioms. It joins the count of §118 to the plaquettes of `WeakCoupling/GluedHole.lean`: a plane with the spin `b` at the horizon `r` is `U = (r + i b)/√(r² + b²)`.

- **`half_trace_twice`**: `½tr(U²) = (r² − b²)/(r² + b²)`, the sign that decides in §118.
- **`apart_is_plaquette`**: planes with the same `U`, pulled apart at fixed mass and fixed sum, have the value `½tr(U²)/(μ(r² + b²)) ∑ xᵢ²`, whatever the other planes are.
- **`equal_spins_hold`**: for `n ≥ 2` equal spins, every way to pull them apart is stable exactly when `½tr(U²) > 0`. `count_is_plaquette`: the size is the only unstable direction exactly when `½tr(U²) ≥ 0`.
- **`traces_are_heat`**, any spins: `∑ ½tr(Uᵢ²) = 2κr − (n − 1)`. **`hold_while_hot`**: so equal spins hold exactly while `κ r > (n − 1)/2`.

**What it teaches.** The `(n − 1)/2` of §118 is a threshold in heat: above it the planes stay together, below it they come apart. The plaquette shows it only when one goes round it twice. Once round, its trace is still positive there.

**Triviality.** `½tr(U²) = 2(½tr U)² − 1`. The content is `apart_value` and `temperature_is_plaquettes`, read in one variable. **Not here:** that a plaquette of the lattice is such a plane; no dynamics joins the two.

## 123. One root for both targets: every state above the vacuum is past extremal, 2026-12-27

Tom: "what should be the root be for our proof", "Write it". `Vendor/Whole/Dec27/PastExtremal/Root.lean`, `RH.PastExtremal`, 11 theorems with `#print axioms`, standard axioms. It joins the tree's `RH.WaveDoors.Band` (`Dec25/WaveDoors/Band.lean`, `BandWalk.lean`), `RH.ClosedLine.FullStep.PastBy` and `uniformGap_iff_past` (`Dec27/ClosedLine/FullStep.lean`) and `RH.FltInputs.ramanujan_every_level` (`Dec23/FltInputs/EveryLevel.lean`).

- **`Step`**, **`Step.hole`**: a vacuum value and the values above it, read at `q`; a state of value `l` is the hole `(q + 1) l / vac` with spin `√q/2`, so the vacuum is the photon `q + 1`. **`vacuum_two_horizons`**: for `q ≠ 1` the vacuum's hole has two horizons.
- **`Step.Root`**: every state above the vacuum in the band (`root_iff_no_two_horizons`); **`Step.StrictRoot`**: strictly, no horizon (`strictRoot_iff_no_horizon`).
- **Proved, the network**: **`brandt_root`**: a `HalfStepFamily` with `Ramanujan` is a root; its vacuum is the constant, value `q + 1` (`vacuum_eigen`). **`every_level_root`**: the supersingular curves of every prime level `p`, the step at every prime `ℓ ≠ p`, no hypothesis beyond the finiteness of the places (the integrality inputs are `modularCurve_heckeAlphaCIntegral_unconditional` and `…BetaC…`).
- **Open, the waves**: **`rp_iff_root`**: `RamanujanPetersson` is the root on every odd Hecke wave at every prime, vacuum the constant of value `p + 1`.
- **Open, the lattice**: **`pastBy_one_iff`**: `PastBy q 1 T` is a vacuum with every state above it strictly in the band (`StrictRootAt q T`). **`uniformGap_iff_root`**: `UniformGap N β` is one `q > 1` at which every large volume's transfer operator is a strict root; **`root_two_fifths`**, **`root_fourteenth`** where the gap is proved.
- **`root_instances`**: the three at once.

**What it teaches.** The two open targets of the live proof are one property of one object: the hole of each state above a vacuum has no horizons. The arithmetic asks it at every prime, each with its own `q`; the gauge field at one `q` for every volume. The supersingular network has it at every prime level, from the 24 FLT inputs.

**Triviality.** `rp_iff_root` and `uniformGap_iff_root` are restatements of `rp_iff_band` and `uniformGap_iff_past`; they make neither input easier. `brandt_root` has content: a norm bound on the mass-weighted observables of sum zero bounds each eigenvalue there because the masses are positive. `Root` is not vacuous (`vacuum_two_horizons`, `band_example`). **Not here:** `WaveZerosOnLine`, `LimitsAreArea`, `ContinuumCore`, Root II; no theorem carries the network's root to the waves or to the lattice.

## 124. The marker: the mean of `½tr(U²)` over one plaquette changes sign exactly once, 2026-12-27

Tom: "Prove the marker. Prove the average of ½tr(U²) changes sign exactly once in β; doesn't move the gap". `Vendor/Whole/Dec27/HoleDirections/Marker.lean`, `RH.HoleDirections`, 13 theorems with `#print axioms`, standard axioms.

**What was there.** The sign that decides whether equal spins of a hole hold is `½tr(U²)` (§122). For one SU(2) plaquette with the weight `e^(β ½tr U)`: the mean of `½tr U` is `m = I₂(β)/I₁(β)`, its Riccati equation `m' = 1 − m² − 3m/β`, and `m(4 − m²) > β(1 − m²)` (`RH.WilsonBessel.mR`, `hasDerivAt_mR`, `gW_pos`, Dec16, the comparison at spin 1 with the Hecke edge).

- **`meanTwice_eq`**: the mean of `½tr(U²)` is `1 − 6m/β`; `meanTwice_zero`: `−½` at `β = 0`.
- **`meanTwice_strictMonoOn`**: it increases strictly for `β ≥ 0`. The slope is `6(4m − β(1 − m²))/β²`, positive by `gW_pos`.
- **`marker`**, `marker_unique`: one coupling `β₀`, `72/5 < β₀² ≤ 18`, so between `3.79` and `4.25`; negative below, zero there, positive above, and no other zero for `β ≥ 0`. Computed, not proved: `β₀ ≈ 3.906`.
- `mean_at_marker`: there the mean of `½tr U` is `β₀/6`. `meanTwice_neg`: the mean is even in `β`.

**What it teaches.** Strong coupling is the side where the planes of the hole come apart, weak coupling the side where they hold, and for one plaquette there is one coupling between the two. That it is crossed once is the same inequality that keeps the one-link ratio below the Hecke edge at spin 1.

**Triviality.** The formula is a recurrence of Bessel functions. The content is that `m/β` decreases, which is `gW_pos`. **Not here:** the plaquette of the four-dimensional lattice. And no gap: `½tr(U²)` depends on the angle of `U` alone, so U(1) has the same question, and U(1) has no gap at weak coupling.

## 125. The network's root carried over: to the lattice through one box, to the waves through closure, 2026-12-27

Tom: "it should" (carry the network's root over), "if it just the brandt it onny su4", "Write them". `Vendor/Whole/Dec27/PastExtremal/CarryOver.lean`, `RH.PastExtremal`, 12 theorems with `#print axioms`, standard axioms. It joins §123's root to `RH.ClosedLine.Overspin.link_mass`, `RH.ClosedLine.FullStep.{low_le, ratio_of_one_box, ratio_of_orbits, pastBy_of_ratio}`, `RH.ColourOrbits.{quarkLink, one_quark, ratio_of_orbits}` and `RH.FltInputs.ramanujan_every_level`.

- **`link_is_network`**: at the coupling matched to `q` one `SU(2)` link has the network's ratio `netRatio q = 2√q/(q + 1)`. Structural for `SU(2)`: `couplingStar` is built from its one-link class law, and the network is made of quaternions.
- **`excited_at_network`**: every state above the vacuum of the `SU(2)` transfer operator, in every volume, has at most `netRatio q ⁴`.
- **`su2_root_of_box`**: one box of side `L₀` with `160 low^(L₀−2) Z(2) ≤ r^{L₀} Z(L₀)`, `r < netRatio q`, makes every side `L ≥ 2L₀` a strict root at `q`; **`su2_root_of_orbits`**: the same from `160 (netRatio q ⁴)^(L₀−2) e^{96 L₀⁴ β} ≤ r^{L₀}`.
- **`exists_matched`**, **`colour_root_of_orbits`**: `SU(N)`, `N ≥ 3`, with the quark's link as the ratio at a matched `q`. The match is a number only: the network behind it would be the definite `U(N)` over a CM field, whose root is the open `GoodRoots` hypothesis of `RH.GLnPolarized.Compact.zeros_on_line_of_unitary`.
- **`networkVals`**, `networkVals_band`, **`every_level_vals`**: the values of every Ramanujan network of degree `q`, the supersingular ones at every prime level among them. **`band_of_mem_closure`**, **`wave_root_of_network_limit`**, **`rp_of_network_limits`**: a wave whose `λ_p` is a limit of them is a root at `p`; all waves so give `RamanujanPetersson`. **`NetworkDense`**, **`rp_iff_network_limits`**: if the network's values fill the band, that is an equivalence.

**What it teaches.** The network gives the lattice its one-link number exactly, and through the four-link orbit a bound on every excitation in every volume; what the lattice still owes is the vacuum's share on one box, the open link. The network gives the waves nothing pointwise, only its closure: no Jacquet–Langlands map carries a definite quaternion algebra's forms to the level-1 waves, which are principal series at `∞` ([classical]).

**Triviality.** `link_is_network` is `link_mass` divided out; `band_of_mem_closure` is the closedness of the band. The content is the direction: what is proved on the network bounds the lattice's excitations and every limit of network values. **Not here:** the box inequality at weak coupling (the crude form fails there, its factor `e^{96 L₀⁴ β}` grows); `NetworkDense` (Serre 1997; the tree has his law, `RH.HeckeAngleLaw.plancherel`, and cites the theorem; §128 derives it from his moments); the definite `U(N)` network's root.

## 126. Every Hodge class of `Eⁿ` is a product of divisors at every shape: the `sl₂` reduction and the first fundamental theorem for `SL₂`, 2026-12-27

Tom: "Write the non-CM case", "sl₂ reduction, then SL₂ first fundamental theorem on ⋀(ℂ²⊗ℂⁿ)". `Vendor/Whole/Dec27/CMTorus/{HodgeDer, HodgeSl2, HodgeFFT, HodgeStep, HodgeInv, HodgeAllShapes}.lean`, `RH.CMTorus.HodgeRing`, 152 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`.

**Found.** §120's search: no SL₂ invariant theory, no Mumford–Tate group and no derivations on an exterior algebra in any Lean on disk. Used by name:
- from Mathlib: `CliffordAlgebra.contractLeft` and `left_induction`, `Module.Basis.ExteriorAlgebra`, `Module.End.eigenvectors_linearIndependent'`, `GradedRing.proj`;
- from the tree: `HodgeRing` (`Hdg`, `Hpq`, `RatCoord`, `descent`, `Dc`, `Sc`), `HodgeLocus.IsCM`, and §120's `riemannClass_hermPair_D`.

**The `sl₂`** (`HodgeDer.lean`).
- `der A = Σₖ ι(A bₖ)·(bₖ* ⌋ ·)` is the derivation of `⋀` extending an endomorphism `A` (`der_ι_mul`, `der_mul`), and `[der A, der B] = der [A, B]` (`der_comm`).
- With `E: α ↦ β`, `F: β ↦ α`, `H: α ↦ α, β ↦ −β`: `[F, E] = H`, `[H, E] = −2E`, `[H, F] = 2F`.
- `K = Re τ H + E − |τ|² F` is `Im τ` times the complex structure. It sends `dz ↦ i Im τ dz` and `dz̄ ↦ −i Im τ dz̄` (`K_e`, `K_eb`), so it kills `H^{p,p}` (`der_K_Hpq`).
- `E`, `F`, `H` keep rational classes rational (`der_ratH`).

**The reduction** (`HodgeSl2.lean`, `sl2_kills`). Let `x` be a Hodge class. Then `u = Hx`, `v = Ex`, `w = Fx` are rational and `Re τ u + v − |τ|² w = 0`. Off the corners `Re τ` and `|τ|²` are not both rational (`isCM_of_rat`), which leaves three cases:
1. **`Re τ` rational.** Then `w = 0` and `v = −Re τ u` (`prim2`), and `[H, F]`, `[F, E]` give `u = 0`.
2. **`|τ|² = q₀ + q₁ Re τ`.** Then `v = q₀w` and `u = q₁w`, and the three brackets give `(4q₀ + q₁²)w = 0`. The factor is not `0`, because `q₀ + q₁ Re τ − (Re τ)² = (Im τ)² > 0`.
3. **`1, Re τ, |τ|²` independent over ℚ.** Then `u = v = w = 0` (`prim3`).

So off the corners every Hodge class is killed by all of `sl₂`.

**The first fundamental theorem** (`HodgeFFT.lean`, `HodgeStep.lean`, `HodgeInv.lean`, `fft`). Every `sl₂`-invariant of `⋀(ℂ² ⊗ ℂⁿ)` is a polynomial in the `Dᵢⱼ`. The proof goes through the highest-weight vectors: if `Fy = 0` and `Hy = ky`, then `y ∈ span(α_I)·ℂ[D]` with `|I| = k` (`fft_cov`), by induction on `n`.
- Write `y = y₀ + αₙy₁ + βₙy₂ + αₙβₙy₃` with the `yᵢ` in `Λ(n−1)`. This decomposition exists by left induction (`dec_exists`) and is unique, by contracting with `αₙ*` and `βₙ*` (`dec_eq_zero`).
- On this form, `F = (Fy₀, Fy₁ + y₂, Fy₂, Fy₃)` and `H = (Hy₀, Hy₁ + y₁, Hy₂ − y₂, Hy₃)` (`Fo_dec`, `Ho_dec`).
- `y₁ + (k+1)⁻¹Ey₂` is a highest-weight vector of weight `k − 1`.
- The middle term closes by `αₙE(α_J) − |J|βₙα_J = D_{j₀n}α_{J'} − α_{j₀}(αₙE(α_{J'}) − |J'|βₙα_{J'})` (`pol`).
- A highest-weight vector of negative weight is `0` (`neg_weight_zero`): `FEʲ⁺¹y = (j+1)(k−j)Eʲy`, and eigenvectors of distinct eigenvalues are independent in the finite-dimensional `Λ n`.
- The grading puts a degree-`2p` invariant in `(span D)^p` (`Dalg_homog`), and descent makes it rational.

**The result.**
- `hodge_noncm`: off the corners every Hodge class is a ℚ-combination of products of the `Dᵢⱼ`, and `Hdg¹ = span_ℚ(Dᵢⱼ)` (`Hdg_one_noncm`).
- **`hodge_classes_generated_by_divisors_all`**: for every `τ ∉ ℝ`, `Hdg^p ⊆ (span_ℚ Hdg¹)^p`.
- **`hodge_classes_generated_by_line_bundles_all`**: the same with grh-compact's line-bundle classes (§120), since each `Dₖₗ` is the class of a real Hermitian pair at every shape.

**What it teaches.** The Hodge ring of `Eⁿ` is generated in degree 2 at every shape, and the corner and non-corner cases differ in one place. At a corner the Hodge classes are invariants of the complex-structure torus only, and the extra classes `Sᵢⱼ` join the `Dᵢⱼ`. Off the corners rationality forces invariance under the whole `sl₂`, and the `sl₂`-invariants are the `D`-polynomials. Which case holds is decided by the ℚ-linear relations among `1, Re τ, |τ|²`. The one obstruction that appears, `4q₀ + q₁²`, is the discriminant of the quadratic whose positivity at `Re τ` is `(Im τ)² > 0`, the same positivity as the Hodge index. On `E × E`, `Hdg¹` is spanned by `D₁₁, D₂₂, D₁₂` off the corners: rank 3, `HodgeLocus`'s count, now from the other side.

**Triviality.**
- `fft` is not by construction: `Dalg` is a proper subspace, and the proof uses `pol` and the finiteness of `Λ n`.
- `sl2_kills` fails at a corner, as it must: `Sᵢⱼ` is a Hodge class there that `E` does not kill. The proof uses non-CM at every case split.
- The hypotheses are not vacuous: the point class is a Hodge class at every shape.

**Not here.**
- That `Λ` with `Hpq` is the cohomology of the complex manifold `Eⁿ_τ` with its Hodge decomposition. This is cited, as before.
- A semicharacter for each form (§120).
- General abelian varieties. OpenAI's 032 covers the CM ones, with no Lean on disk.

## 127. The test at every power of 5: one power of 2 per odd step, 2026-12-27

Tom: "okay so prove it". `Vendor/Whole/Dec27/Collatz/CycleFiveEvery.lean`, 7 theorems with `#print axioms`, standard axioms.

**The claim of §121, proved for every `e`.** With `φ = 4 · 5^{e−1}`: `2^φ = 1` in `ZMod (5^e)` (`two_pow_phi_zmod`, from §119's `five_pow_dvd_two_pow_sub_one_iff`). If `3 ≡ 2^a mod 5^e` (which some `a` does, `three_is_two_pow`), then `3⁻¹ = 2^{a(φ − 1)}` (`three_mul_inv_zmod`), and `patGap_heights_inv` at that inverse gives **`five_pow_dvd_patGap_iff`**: `5^e ∣ S ⟺ Σ_{odd j} 2^{(j + a(φ − 1) c(j)) mod φ} ≡ 0 mod 5^e`. At `e = 1` (`a = 3`) the exponent is `j + c(j) mod 4`, the classes of `five_count`; at `e = 3` (`a = 7`) it is `j + 93 c(j) mod 100`.

**Every cycle.** **`cycle_every_five_power`**: for every `e ≥ 1` there is an `a` with `3 ≡ 2^a mod 5^e` such that every cycle whose gap `5^e` divides has `K ≡ am mod φ` and the sum of powers of 2 vanishing mod `5^e`.

**What it teaches.** The whole 5-part of the cycle condition is one statement: one power of 2 per odd step, its exponent moved on by 1 at each halving and by `1 + a(φ − 1) ≡ 1 − a` at each odd step, and the powers cancel mod the power of 5 in the gap. That is the staircase ratio `2/3 = 2^{1−a}` at every level of the tower.

**Triviality.** `patGap_heights_inv` at `u = 2^{a(φ−1)}`. **Not here:** the other primes of the gap.

## 128. The one box at the network's ratio, and the network filling the band from Serre's moments, 2026-12-27

Tom: "write it both", "we should have it all please check well". `Vendor/Whole/Dec27/PastExtremal/OneBox.lean` (5 theorems) and `Serre.lean` (6 theorems), `RH.PastExtremal`, standard axioms. The search behind them, over every folder: the tree has Serre's law with its mass and moments (`RH.HeckeAngleLaw`, Dec14) and cites his theorem (there, in `Nov17/…/YangMillsAtLevel167.lean`, `Theorem_YM2.lean` with Murty–Sinha, `Nov01/Doors/Door4.lean`); Eichler's trace formula at 167 (`RH.CMCorners.brandt_traces`, `eichler_one_corners`, by `decide`), at `m = 2, 4` on the certified levels (`Nov20/LevelJoin/HeckeTwoTrace.lean`), Eichler–Selberg for `τ` at six primes (`Dec18/TurokCmHartnollMp/LefschetzTau.lean`); the thesis's `RHClose.BrandtEichlerTrace.EichlerTraceTower` and `BrandtSerreTrace.normalized_trace_sq_tendsto_mass` (Serre's route on trace squares) take the trace formula as a hypothesis whose simplified local factor fails on the supersingular carrier (its own header, 2026-09-25).

- **`root_of_box_defect`**: every `SU(N)`, `β ≥ 0`: one box of side `L₀` with defect `u`, `80u < netRatio(q)^{L₀}`, makes every side `L ≥ 2L₀` a strict root at `q` (`transfer_hasRatio_of_box`, `boxRate_lt`). **`root_of_condensed_box`**, **`uniformGap_of_condensed_at`**: from a condensate of fraction `1 − ε` with `160ε < netRatio(q)^{L₀}` (`defect_le_of_condensed`). **`matched_root_of_condensed_box`**: at the matched coupling of `SU(2)`, with every excitation at most `netRatio(q)⁴`.
- **`dense_of_moments`**: points of `[−1, 1]` whose normalized power sums tend to `∫₀^π P(cos θ) μ_q(θ) dθ` for every polynomial come within any `η` of every point (a Weierstrass polynomial near a tent; `planch_tent_pos`: the law is positive on `(0, π)`).
- **`symStep_isHermitian`**: `√mᵢ countᵢⱼ/√mⱼ` is symmetric by Eichler's balance. **`netEig_mem`**: its eigenvalues other than `q + 1` are network values (`vᵢ/√mᵢ`, of weighted sum zero by orthogonality to the vacuum `√mᵢ`).
- **`SerreMoments`**, **`networkDense_of_serre`**, **`rp_iff_of_serre`**: Serre's moments on the spectra of a sequence of Ramanujan networks of degree `q` give `NetworkDense q`; with them at every prime, `RamanujanPetersson` is the waves being limits of network values.

**What it teaches.** The lattice's open link is one number against another: the box's purity against the network's ratio to the power of its side, which at weak coupling asks only the condensate the tree already names. The waves' open link is one asymptotic on the network alone: the traces of `T_{q^n}` divided by the class number tending to the law's moments, Eichler's trace formula at every level; everything after it is proved.

**Triviality.** `root_of_box_defect` composes `transfer_hasRatio_of_box` with the root; the content is the threshold. `dense_of_moments` uses the moments through one polynomial near a tent; `netEig_mem` is the spectral theorem with the vacuum split off. **Not here:** `SerreMoments`; a box condensed at weak coupling.

## 129. The root's states are elliptic curves: every state above the vacuum is a torus whose Hodge ring is generated by divisors, 2026-12-27

Tom: "how does it write to everything else? we have a lot". `Vendor/Whole/Dec27/CMTorus/HodgeRoot.lean`, `RH.CMTorus.HodgeRing`, 10 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`.

**What was there.**
- `RH.PastExtremal` (§123) reads each state above a vacuum as a hole of value `h = (q+1)l/vac` at `q`, and the root says every such hole is in `RH.WaveDoors.Band h q`, that is `h² ≤ 4q`.
- `RH.HeckeHoles.kerrDelta_hole` says the hole's horizon function is the Hecke quadratic `τ² − hτ + q`.
- `CMTorus.CornerJoins.overExtremal_iff_hodge_locus` joins integer holes to tori in the Hodge locus.
- No file joined the root to the tori, or to the Hodge theorems of §126.

**The join.** The hole's shape is `holeShape q h = (h + i√(4q − h²))/2`.
- A hole is in the band exactly when its shape is a root of its own Hecke quadratic (`band_iff_holeShape_root`, `root_iff_shapes`).
- It is strictly in the band exactly when that root lies in `ℍ` (`holeShape_im_pos`). Then it is an elliptic curve with `|τ|² = q` and `τ + τ̄ = h`.
- The vacuum's shape is real (`vacuum_shape_real`): the vacuum is the one state with no curve.
- Every state of a strict root is a curve whose powers have their Hodge classes generated by divisors (`strictRoot_hodge`, from `hodge_classes_generated_by_divisors_all`).
- At a rational `q` the curve is CM exactly when the state's value is rational (`holeShape_isCM_iff`). Its square then has Néron–Severi rank 4, and otherwise 3 (`holeShape_nsRank`).

**What it teaches.** The root of both open targets is the statement that every state above the vacuum is an elliptic curve.
- For the waves this is `rp_iff_root`: Ramanujan–Petersson. For the gauge field it is `uniformGap_iff_root`, the gap at one `q`.
- The Hodge ring of every power of each such curve is generated by divisors.
- The extra divisor classes `Sᵢⱼ`, the graph classes of Tom's surface (§106), appear exactly at the states of rational value: the arithmetic ones, where the Hecke eigenvalue is rational.
- The edge `h² = 4q` is the extremal hole. There the shape is real, and the curve and its Hodge theory degenerate together.

**Triviality.**
- The equivalences are identities of the quadratic. Their content is that the band, the half-plane and the Hodge theorem are one condition.
- `strictRoot_hodge` has content because §126 does.
- `holeShape_isCM_iff` uses `cm_trace_norm` and `isCM_of_rat`.

**Not here.**
- That the curve of a rational state is the canonical CM lift of the reduction of an elliptic curve over ℚ (Deuring, cited).
- Any arithmetic meaning of the gauge field's curves: there `q` is not arithmetic.

## 130. A Collatz cycle in the icosian tower: the gap is the depth to which Frobenius at 2 and at 3 agree, 2026-12-27

Tom: "we should have this as well with icosians and isoawa cylcotomic functions". `Vendor/Whole/Dec27/Collatz/CycleIcosian.lean`, 10 theorems with `#print axioms`, standard axioms.

**What was there.** `RH.IcosianTower` (21 November): the icosian tower is the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, `layer n` the maximal real subfield of `ℚ(ζ_{5^{n+1}})`; `v5_sixteen` (lifting the exponent), **`two_order`** (2 is a primitive root mod every `5^{n+1}`), `two_inert` (2 inert in every layer), `dk`, `towerRung`, `dk_sq_le`, `IwasawaZero` (open). §119's order theorem `five_pow_dvd_two_pow_sub_one_iff` is `two_order` proved a second time; this file wires the Collatz tower of 5 onto the icosian one.

**The order is the icosian tower's.** `5^{n+1} ∣ 2^K − 1 ⟺ 4 · 5ⁿ ∣ K` from `two_order` (**`tower_order_is_icosian`**), and the two proofs agree (`tower_orders_agree`).

**3 in the tower.** **`three_order`**: 3 is a primitive root mod every `5^{n+1}`. From `3 ≡ 2^a` (`three_is_two_pow`) with `a ≡ 3 mod 4` (§117) and, from `n ≥ 1`, `a ≡ 7 mod 20` (§117's 25), `a` is prime to `4 · 5ⁿ`, and `orderOf (2^a) = orderOf 2`. So 3 is inert in every layer, as 2 is (**`three_inert`**), and the base change to layer `n` of a Hecke eigenvalue at 3, `dk λ 3 (2 · 5ⁿ)`, stays inside Ramanujan's bound (`towerRungThree_sq_le`). Both primes of the Collatz map are inert all the way up the icosian tower.

**The cycle in the Galois tower.** With `σ_p` the automorphism of `ℚ(ζ_{5^{n+1}})` that Mathlib's `autEquivPow` attaches to the unit `p` (`frobAt`, `ζ ↦ ζ^p`, Frobenius at `p`): **`frob_pow_eq_iff`**, `σ₂^K = σ₃^m ⟺ 5^{n+1} ∣ 2^K − 3^m`; `σ₂` has order `4 · 5ⁿ`, the whole group's (`frob_two_order`). **`gap_depth`**: `σ₂^K = σ₃^m` on `ℚ(ζ_{5^{n+1}})` exactly when `n + 1 ≤ v₅(2^K − 3^m)`. At every such layer the test of §127 holds (**`cycle_icosian`**). `1 → 2 → 1` is in no layer, its gap being 1 (`trivial_cycle_off_tower`).

**What it teaches.** The 5-part of a cycle's gap is a statement about the cyclotomic `ℤ₅`-tower: Frobenius at 2 to the `K` and Frobenius at 3 to the `m` agree up to some layer and part there, and that layer is `v₅(2^K − 3^m)`. Both Frobenii generate every layer's Galois group. The stall of §119 (`2⁷ − 3 = 5³`) says the single steps `σ₂⁷` and `σ₃` agree on the first three layers, `ℚ(ζ_5)`, `ℚ(ζ_25)`, `ℚ(ζ_125)`, and part at `ℚ(ζ_625)`.

**Triviality.** `two_order` and `orderOf_dvd_iff_pow_eq_one`; a congruence carried through `autEquivPow`. **Not here:** the icosian classes over a layer and their Hecke operators; `IwasawaZero` (`μ = λ = 0`, open in the tree).

## 131. The Weil conjectures for curves in the LeanEval form, and the Ramanujan theorems that assumed them, with no hypothesis, 2026-12-27

Tom: "did you even try and wire and solve", "okay so can we try". `Vendor/Whole/Dec27/WeilCurves/WeilCurves.lean`, 13
declarations with `#print axioms` (`Axioms/WeilCurves.lean`), standard axioms.

**What was there.** Four verbatim copies of AxiomMath's LeanEval statement `WeilConjecturesStatement` (`Vendor/Whole/Nov07`),
each a hypothesis `hW` of a Ramanujan theorem: `RHIntake.WeilDeligne.test_ramanujan_of_weil`,
`RHIntake.PointCount.test_ramanujan_of_pointCount`, `RHIntake.WeilKummer.test_ramanujan_of_weil_kummer`, and through them the
`WireWeil` doors `eichlerCorrespondence_of_weil_pointCount`, `eichlerCorrespondence_of_tate_lefschetz`. Each proof uses `hW`
once, as `hW F X 1`: dimension one. The tree has the curve case proved, `RH.P2M.WeilConjectures.weil_conjectures_curves`
(Prove2me, vendored at our pin), stated through the zeta function `exp(∑ N_m T^m/m)`, `N_m` the `k`-morphisms
`Spec 𝔽_{q^m} ⟶ X`, and the count `N_m = 1 + q^m − ∑ a^m` from the zeta numerator
(`RHIntake.ZetaCount.count_eq_of_map_zetaOfCounts_mul`, 12 November; used by `WireStacks.pointCount_eq_frobenius`).

**The join.** `natCard_over_eq_pointCount`: the LeanEval count, `Over`-morphisms from `Spec E` for any finite extension `E` of
degree `m`, is the tree's `N_m`: `Over` points are `k`-points (`natCard_over_eq_pointsOver`), and `E` is `k`-isomorphic to
Mathlib's `FiniteField.Extension k p m`, both splitting `X^{q^m} − X` (`algEquivExtension`, `pointsOver_congr`).
`map_ringEquiv_of_prod`, `isIntegral_of_prod`: the reciprocal roots `α₁` of the numerator `P₁ ∈ ℤ[X]` are permuted by every
automorphism of `ℂ` (the roots of `∏ (1 − aT)` are `α₁⁻¹`) and are algebraic integers (roots of `P₁`'s reverse, monic as
`P₁(0) = 1`). **`weilConjectures_curve`**: the body of `WeilConjecturesStatement` at `d = 1` for a smooth projective
geometrically irreducible curve, `A = ({1}, α₁, {q})`: duality, Galois stability, integrality, `‖α‖ = √(q^i)`, and the
count over every extension. On it the five consumers with `hW` gone and `IsProper` replaced by `IsProjectiveOver`:
`ramanujan_of_weil_curve`, `ramanujan_of_pointCount_curve`, `ramanujan_of_weil_kummer_curve`,
`eichlerCorrespondence_of_pointCount_curve`, `eichlerCorrespondence_of_tate_lefschetz_curve` (each proof its original's with
`hW F X 1` replaced).

**What it teaches.** AxiomMath's statement in dimension one is the tree's zeta-function theorem read through point counts over
arbitrary extensions: the zeta function sees only the chosen extension of each degree, and finite fields of one degree are one
field over `k`. Every theorem of the tree that assumed the Weil conjectures assumed them only for curves, and the tree proved
that case in November. AxiomMath's general proof (`Ports/AxiomWeil`, 20,501 files at a newer Mathlib) is needed only for
`d ≥ 2`, which no theorem of the tree uses, and to drop projectivity.

**Not trivial.** The hypotheses are satisfiable (any smooth projective curve, e.g. `ℙ¹`), and the conclusion is the point-count
identity over every finite extension, from the zeta factorization. **Open:** proper ⟹ projective for curves over a field (so
the consumers' original `IsProper`); the input of the doors, Eichler–Shimura's count of `X₀(q)` mod `ℓ` as a scheme.

## 132. The Collatz conjecture is no nontrivial cycle and no divergent orbit, 2026-12-27

Tom: "prove collatz", "yeah do it". `Vendor/Whole/Dec27/Collatz/Conjecture.lean`, 5 theorems with `#print axioms`
(`Axioms/Conjecture.lean`), standard axioms.

**What was there.** Terras's map `T`, `orbit`, `orbit_mod`, `orbit_add_steps` (§§96–130), and on cycles: `pattern_cycle_iff`
(a cycle is a pattern with `2^K − 3^m ∣ S`), `cycle_runs` (`r` runs, `K < (8·10¹³ · 3^r (r + 1))²`), the condition at every
prime of the gap (`cycle_heights_mod`), every power of 5 (`cycle_every_five_power`) and the icosian tower (`cycle_icosian`).
Nothing on divergence: `collatz`, `syracuse`, `terras`, `hailstone`, `stopping time`, `3n+1` over all of disk, Lean and notes,
hit only the Dec27 Collatz folder and unrelated indices.

**The statement.** `CollatzConjecture`: every `n > 0` reaches 1. `NoNontrivialCycle`: every `n > 0` with `orbit n K = n`,
`K > 0`, is 1 or 2. `NoDivergence`: every orbit of `n > 0` is bounded.

**The reduction.** **`collatz_iff`**: `CollatzConjecture ⟺ NoNontrivialCycle ∧ NoDivergence`. Forward: the orbit of 1 is
`1, 2, 1, 2, …` (`orbit_one_mem`), so an orbit that reaches 1 is bounded by its maximum before 1 plus 2, and a cycle through
`n` that reaches 1 at step `k` meets 1 at step `k mod K < K` (`orbit_mod`), so `n = orbit n K` is 1 or 2. Back: an orbit
bounded by `B` takes values in `range (B + 1)` on the `B + 2` steps `range (B + 2)`, so two steps `i < j` agree (Mathlib's
`exists_ne_map_eq_of_card_lt_of_maps_to`), `orbit n i` lies on a cycle of length `j − i`, and by `NoNontrivialCycle` it is 1
or 2, so the orbit reaches 1 at step `i` or `i + 1`. `collatz_of_halves` is the back direction; `cycle_half_known` restates
`cycle_runs` as what is proved on the cycle half.

**What it teaches.** The conjecture splits exactly along the two kinds of failure, a second loop or an orbit that escapes, and
everything the tree has proved about Collatz since §96 is on the first: a second loop is a whole-number point of a loop of
fractions, its gap `2^K − 3^m` must divide `S`, finitely many have `r` runs, and each prime of the gap imposes a vanishing
sum. The second half is a statement about orbits, not about patterns: no theorem of the tree bounds an orbit, and the run
bound does not, since it reads a cycle from its least element.

**Triviality.** `collatz_iff` is pigeonhole plus the orbit of 1; the statements are not vacuous (`NoNontrivialCycle` fails
for any map with a second cycle, `NoDivergence` for `n ↦ n + 1`). **Not here:** `NoNontrivialCycle`, `NoDivergence`,
`CollatzConjecture`; none is proved.

## 133. One `β₀` for every `N` on every slice: the string is one quark link, 2026-12-27

Tom: "Go for one β₀ for all N on every thickness; weak coupling stays open". `Vendor/Whole/Dec27/ColourClimb/{Rooted, LinkChain, FaceGas, GasChain, SeamShare, StringAllN}.lean`, `RH.ColourClimb`, 79 theorems with `#print axioms`, standard axioms.

**The statement.** `T` the full step on the slice `a × b × c`, `E = quarkCost N β`. For `0 < β ≤ 1/250`, every `N ≥ 3` and every `a, b, c ≥ 1` the lightest charged state weighs between `(E − log 120) a` and `(E + 10β) a` (**`string_two_sides`**). So for each `ε` there is one `β₀` for all `N` and all slices at once (**`tension_all_N`**).

**What was there.** From above `E + 10β` on every slice (§111). From below, on every thickness, `1152 β` for each unit of length, from the sheets of the full lattice (§116). A face counted in sup norm weighs `β`, a quark on a link weighs `β/N²`, so the two sides met only for `β₀` going down with `N`. Also there: the letter `u` of one link (`one_quark`), the twisted trace as a seam that may stand anywhere (`twZ_eq_seam`), the charged weight as a sum of powers (`pow_le_charged`).

**How it goes.**
- `gas_expand`: each face is `1 + (w − 1)`. A set of faces splits once into the part `Y` that hangs on the seam and the rest. The rest keeps its full weight, so the volume cancels against the box itself. No logarithm and no cluster of the vacuum.
- `gasT_free`: central factors move the seam inside its plane, so a `Y` that leaves one place of the plane free does not feel it. A `Y` that does has a time face in every layer at every time.
- **`gasT_le`**: at fixed time links `Y` is a closed chain of slices. In `L²` each time face is the step of one link without its constant, and pays `u` (`con_turn`, `con_tens`, `cycle_le`). Signs are kept to the end; this is where `1/N²` comes in.
- `rooted_weight`: the sets on the seam are summed by percolation: the cluster of the seam is some set, with probability one.
- **`seam_share`**, `charged_all`: the thickness is paid once, `(33 e^(2β)/32)^(bc)`, and the area in every step. Many steps wash the thickness out (`string_every_slice`).

**What it teaches.** The string sees the group only through the weight of one quark on one link. The thickness is a cost of the seam's ends and not of its length, so it cannot lower the tension.

**Triviality.** The charged sector is not empty (the first half of `string_two_sides` gives the state). `u` is a hypothesis in `string_every_slice` and proved for `N ≥ 3`; with the sup norm `1 − e^(−2β)` for it the same theorem holds for every `N ≥ 1`, at most `(240 β)^a` (`string_any_N`), so also for SU(2).

**Not here.** `β` is the coefficient of `1 − Re tr/N`, and 't Hooft's coupling is `2N²/β`: `β ≤ 1/250` for all `N` is deep strong coupling at large `N`, and nothing is said at fixed 't Hooft coupling. `120` counts shapes and is not sharp. SU(2) from above in the same form. Weak coupling.

## 134. The trace of the supersingular step is bounded independently of the level, 2026-12-27

Tom: "don't we have this or stuff that can wire into this", "The trace bound". `Vendor/Whole/Dec27/PastExtremal/TraceBound.lean`, `RH.PastExtremal.TraceBound`, 6 theorems with `#print axioms`, standard axioms. Everything it uses is in the FLT body: `ssHeckeMatrixC` (a diagonal entry sums over places `W` of the degeneracy roof `charLDegeneracyRoof k 1 ℓ = k(j(q), j(q^ℓ))` restricting to `(x, x)` along `heckeBetaC`, `heckeAlphaC`), `ModularPolynomialData.eval_jqNModC_mul_eq_zero` (`Φ_ℓ(j(q^d), j(q^{dℓ})) = 0` over any commutative ring), `isUnit_leadingCoeff_diag`, `Place.evalAt_algebraMap_eq_evalAt_restrict`, `place_deg_eq_one_charLDegeneracyRoof`, `card_places_modularFunctionFieldFullC_over_eq_natCard_moduliPoint_j_eq` with the counts `natCard_moduliPoint_j_eq_eq_dedekindPsi_of_ne_zero` and their `nuTwo`, `nuThree` forms, and the private lemmas of `card_eq_ssCountFormula_of_ssPlaces`, copied.

- **`diag_root`**: a place of the roof over the supersingular `x` by both degeneracy maps gives `Φ_ℓ(j(x), j(x)) = 0` in characteristic `p`.
- **`diagPoly_map_ne_zero`**: `Φ_ℓ(X, X)` keeps its degree mod every `p`.
- **`natCard_moduliPoint_one`**, **`ss_evalAt_injOn`**: at level one, `p ≥ 5`, one moduli point over each `j₀`, so a supersingular place is determined by its `j`-value.
- **`trace_le`**: a half-step family with the supersingular Hecke matrix as counts has `Σᵢ countᵢᵢ ≤ (ℓ + 1) · deg Φ_ℓ(X, X)`. **`every_level_trace_le`**: for the family of `ramanujan_every_level`, at every prime level `p ≥ 5` and prime `ℓ ≠ p`, no hypothesis left.

**What it teaches.** The class-number part of Eichler's trace formula at `m = 1`, which the tree had at 167 and on the certified levels, holds at every level as a bound: a supersingular curve with a self-isogeny of degree `ℓ` sits at a root of the modular polynomial's diagonal, and there are at most its degree of them in any characteristic. With about `p/12` classes, the normalized trace tends to 0: the first of Serre's moments (`SerreMoments`, §128).

**Triviality.** The bound is not by construction: it bounds a sum over the classes of the network, whose number grows with `p`, by a number that does not. The content is `diag_root` (the modular polynomial at a place of the roof in characteristic `p`) and the injectivity of `j`. **Not here:** `Tr T_{ℓ^m}` for `m ≥ 2`, which asks the same of cyclic self-isogenies of degree `ℓ^m` (closed non-backtracking walks, `RH.IharaKM.ihara_bass_vendored`) and of `Φ_{ℓ^m}(X, X)` at the square levels.

## 135. All the connections of the Hodge ring of `Eⁿ`: the NS lattice is the ring, and the root's instances are curves, 2026-12-27

Tom: "make all the connections please, prove chase, and then write it up". `Vendor/Whole/Dec27/CMTorus/{HodgeNS, HodgeJoins}.lean`, `RH.CMTorus.HodgeRing`, 60 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`. Write-up: `docs/notes/07_every_state_a_curve.md`, with `docs/notes/check/EveryStateACurve.lean` (37 headline theorems, all standard).

**The NS lattice is the ring** (`HodgeNS.lean`). `CMTorus`'s `NS(E×E) = End ⊕ U` with `ns (|τ|²) (2 Re τ) 1`, the form of `hodgeHyp_tau` and `weil_tau`, maps into `Λ 2` by `Φ τ`. The images are:
- the fibres go to `dx₀dy₀` and `dx₁dy₁`;
- the identity goes to `D₀₁`;
- `τ` goes to `(2 Re τ D₀₁ + S₀₁)/2`.

What is proved about `Φ τ`:
- `Φ X · Φ Y = ns(X, Y)·pt` (`Phi_mul`), so the cup product is the intersection form.
- `Φ X` has type `(1,1)` (`Phi_mem_Hpq`).
- At a corner, `Φ` of a rational point is a divisor class (`Phi_mem_Hdg`), and every divisor class is a ℚ-combination of these (`Hdg_one_eq_Phi`).
- Off the corners, the divisor classes are the part without `τ`, rank 3 (`Hdg_one_noncm_Phi`).
- The Hodge index transports to the ring (`ring_hodge_index`).

**The joins** (`HodgeJoins.lean`).
- **Holes.** A hole's shape is the fabric's attractor point (`holeShape_eq_attractor`, `rfl`). A hole is over-extremal exactly when its shape is in `ℍ` (`overExtremal_iff_shape`). Integer holes are CM corners with the `Sᵢⱼ` divisor classes (`attractor_hodge`).
- **Gowdy.** At every Gowdy point the torus's powers have their Hodge classes generated by divisors, with rank 4 exactly at imaginary quadratic shapes (`gowdy_hodge`).
- **Turok.** The `x = 3, 0, 9/2` universes are the `ρ` and `i` corners (`turok_three_hodge`, `turok_zero_hodge`, `turok_nine_halves_hodge`).
- **SU(3).** The SU(3) torus is the `ρ` corner (`su3_corner_hodge`).
- **The root.** Every state of a root is a curve state (`root_state`, `CurveState`):
  - the supersingular network at every prime level, proved (`network_hodge`);
  - the waves, under Ramanujan–Petersson (`rp_hodge`);
  - the 4D lattice, proved at strong coupling for SU(2) at `β ≤ 2/5` and every SU(N) at `β ≤ 1/14` (`strong_coupling_curves_two`, `strong_coupling_curves`), and under the gap at every `β` (`uniformGap_curves`).

**What it teaches.** The Weil route's `HodgeHyp` on `NS` is the positivity of the cup product on the `(1,1)` classes of `E × E`, and by §126 there are no further cycles on `Eⁿ`. The root of both targets says every state above the vacuum is an elliptic curve. The arithmetic states are the CM ones, where Tom's graph classes are the extra cycles.

**Triviality.**
- `Phi_mul` is a computation in the exterior algebra. Its content is that it reproduces `CMTorus`'s `ns` exactly, coefficient by coefficient.
- The instance theorems compose proved statements. The new statement in each is the reading in curves.

**Not here.**
- The model as the cohomology of the complex manifold (cited).
- Semicharacters for the forms.
- Deuring lifts (cited).
- The open roots themselves.

## 136. The wall twist's drop at the fourth doubling, and the part of it that light has not, 2026-12-27

Tom: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open". `Vendor/Whole/Dec27/WallDrop/{SlipDrop, Plaquette, Corner, WallFlux, OneTwist, Fourth}.lean`, `RH.WallDrop`, 104 theorems with `#print axioms`, standard axioms. Full 4D SU(2) lattice, every plaquette in the weight, every `L`.

**What was there.** The wall's current `β · flux a τ d κ 0` and what it becomes inside a block (`WallTwist`), with no bound on its drops. A drop of `1/73` at every doubling with `256·16ᵏ ≤ β`, each doubling with its own current (`NextSpacing.fixed_drop`): three doublings at `β = 650000`.

**The statements**, `k = 3` being the fourth doubling, from the spacing 8 to 16, `β ≥ 650000`:
- **`wall_fourth`**: the wall twist of Wilson's action loses at least `5` for each block of side 16 of the wall. `wall_drop`: at every doubling `(L/2ᵏ⁺¹)³ M² ≤ 36 (1 − M²) · drop`, `M` the mean of `½tr` over the big plaquette of side `2ᵏ`; one current for all `k`, every `β`.
- **`slip_fourth`**: one twist, `lineSlip`, loses at least `1/5`, and for light it is zero (`light_loses_nothing`, on `slip_commute`). `one_twist`: at every doubling at least `M²/(9/2 + 6/β)`.
- `slip_first_six`, `wall_first_seven`: at least `1/19`, and `1/108` a block, at each of the first six and seven.

**How it goes.**
- `corner_flux`, exact: `β` times the mean of one fine flux at a corner of the wall against the six big plaquettes there is the mean of `½tr` over a big plaquette. Integration by parts at the last fine link, and the lattice's symmetries (axes permuted, one reflected).
- Different corners do not interact, and a corner off the coarse lattice is not seen (`mean_flip`, `cond_flip`: turn the frame at one site by a half turn). So the corners that a doubling loses add.
- `carried_fraction`: the flux of a big plaquette, its colour carried across one averaged link, loses at least the fraction `1/(3β/4 + 1)` of its square; with `loop_sq_ge` the coupling cancels. `cross_zero` puts the slips of all the spacings in one twist.
- **`mean_sharp`**: the mean plaquette is at least `1 − (12 + log β)/β`, from the nearly flat fields of `cube_typical` and Jensen; it was `1 − 8/√β`. So the range goes from `¼ log₂ β` doublings to `½ log₂ (β/log β)`.

**What it teaches.** The wall twist has two losses. The large one is what thin coarse lines miss, and light has it in full. The small one is what turns out of its colour on the way round the block: it does not depend on `β`, and light has none of it. Only the second can be the running.

**Correction.** `fixed_drop` was called the thing that separates SU(2) from U(1). It does not: its current also loses to the thin lines. What separates them is `linkDrop` (one link) against `StarGluingU1`, `RowDoubling` in two dimensions, and now `one_twist`.

**Triviality.** `slip_fourth` uses one link of the middle line, all others held, so it is not sharp. `lineSlip` is a sum of the slips at the distances 2, 4, 8, … along one line of the wall; it is not the derivative of Wilson's action along a uniform turn, which is `wall_drop`'s current.

**Not here.** Weak coupling asks for of the size `β` doublings (`4β` by the Migdal–Kadanoff count, not in Lean) and this reaches the size `log β`. With thin lines it cannot go past about `log₂ β` (expected: a line of length `n` has lost its direction at `n ≈ β`); past that the coarse links must be averages of many lines. That the drops make the box pure. No gap follows.

## 137. Frobenius is a corner: Tate's theorem for the powers of every ordinary elliptic curve over a finite field, the Frey curve and abc, 2026-12-27

Tom: "what else does it unlock", "it arhtium with teh galois, frobiene and all the communicaite addivitiy", "and you got frey", "and abc". `Vendor/Whole/Dec27/CMTorus/{HodgeTate, HodgeTateCurves}.lean`, `RH.CMTorus.HodgeRing`, 44 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`. Written into `docs/notes/07_every_state_a_curve.md` §8; `docs/notes/check/EveryStateACurve.lean` now prints 56 headline theorems, all standard.

**Found and used.**
- `RH.FreyStitch.hasse_bound` and `spin_circle` (§ Frey stitch: P2M's `WeilConjectures.hasse_elliptic_curve` on the FLT tree's `WeierstrassCurve.traceOfFrobenius`).
- `RH.LucasDiophantine.lucasU_mul_sub_of_roots`, `lucasV_eq_of_roots`, `isCoprime_lucasU_Q`.
- `HodgeRoot.band_iff_holeShape_root`, `holeShape_normSq`, and the corner theorem `hodge_classes_generated_by_divisors` (§126).
- The Frey stitch: `RH.FreyStitch.freyAB_Δ`, `freyAB_matter` (`a_p² < 4p` strictly), `freyAB_spin_circle`, `apOfModel_freyAB_dvd_iff` (Deuring's polynomial decides `p ∣ a_p`), `freyDiscSzpiro` (abc, from `RH.AbcRow.conjecture`), `four_ne_zero_zmod`; `RH.FreyCollapse.frey_node_mod_p`, `freyAB_split_units`, `apOfModel_frey_bad` (the node at the primes of `ABC`).
- The ℓ-adic side: `RH.FreyStitch.tateModule`, `frobenius_quadratic_torsion` (the Galois Frobenius on `E[n]` satisfies `π² − tπ + p = 0`), `frobeniusTrace_eq_traceOfFrobenius` (`t = a_p` from one stated input).

Searched, not found: a Tate theorem on cycles or endomorphisms in any Lean on disk (the `tate` doors of `WireWeil` are Tate-module realizations of `Pic⁰`), and Serre's open image theorem.

**Frobenius on the model** (`HodgeTate.lean`).
- `frob`: `αᵢ ↦ βᵢ`, `βᵢ ↦ −q αᵢ + a βᵢ`. `Fr` is its algebra map on `⋀`, so it is multiplicative.
- With `π = holeShape q a`, the Frobenius root and the hole's shape, and `τ = π − a`: `dz`, `dz̄` are eigenvectors with eigenvalues `π`, `π̄` (`frob_e`, `frob_eb`), and `Fr` is `π^p π̄^q` on `H^{p,q}_τ` (`Fr_Hpq`).
- Every class of degree `m` is a sum over the types `(s, m − s)` (`ext_le_PSum`).
- If no power of `π/π̄` is one, a Tate class (rational, `Fr x = q^k x`) has type `(k, k)` (`tate_mem_Hpq`), by `Module.End.eigenspaces_iSupIndep`.
- So the Tate classes are the Hodge classes at `π − a` (`tateCl_eq_Hdg`), and `π − a` is CM (`frob_shape_isCM`).
- **`tate_classes_generated_by_divisors`**: every Tate class of `Eⁿ` is a ℚ-combination of products of Tate classes of degree 2.

**On the tree's curves** (`HodgeTateCurves.lean`).
- **`card_tower_shape`**: `#W(𝔽_{qᵐ}) = qᵐ + 1 − (πᵐ + π̄ᵐ)` for every elliptic curve over a finite field. The count of every layer is the alternating sum of the Frobenius eigenvalues of the model.
- `strict_of_coprime`: a trace prime to `q` is strictly inside the band.
- **`hgen_of_coprime`**: then no power of `π/π̄` is one. `π^d = π̄^d` gives `(π − π̄) U_d(a, q) = 0`, and `U_d` is prime to `q`.
- **`tate_ordinary`**: every ordinary elliptic curve over a finite field (trace prime to the size of the field) satisfies Tate's theorem for every power in the model. `tate_ordinary_eq_Hdg`: its Tate classes are the Hodge classes of a CM torus.
- `hgen_zero_fails`: at `a = 0`, `π² = π̄²`, the supersingular boundary.

**The Frey curve and abc** (`HodgeTateCurves.lean`). `E_{A,B} : y² = x(x − A)(x + B)`, `Δ = 16 (AB(A + B))²`.
- **`frey_isElliptic_iff`**: modulo an odd prime it is elliptic exactly when `p ∤ AB(A + B)`.
- **`frey_corner`**: there its Frobenius is a CM corner of the model, unconditionally, because `freyAB_matter` keeps it strictly inside the band. `frey_card_shape`: the count of every layer of its tower from the model.
- **`frey_tate_deuring`**: at every odd prime off `AB(A + B)` and off `deuring ((p − 1)/2) A B`, Tate's theorem for all powers of `E_{A,B}`. `frey_tate`: the same with `p ∤ a_p`; `frey_tate_of_ne_zero`: at `p ≥ 5`, `a_p ≠ 0` suffices.
- At the primes of `ABC` the curve collapses to the node (`frey_node_mod_p`); split, its smooth points are `𝔽_p^×` (`freyAB_split_units`).
- **`abc_frey_corners`**: for coprime `A + B = C`, `|Δ(E_{A,B})| ≤ K rad(ABC)^{6+ε}` (abc, proved), and at every odd prime the curve is elliptic exactly off `ABC`. So abc bounds the discriminant, the primes off the corners counted with multiplicity, by a power of `rad(ABC)`, the same primes counted once.

**Galois** (`sl2_invariant_rational`). A rational class of degree `2k` killed by `F` and `H` is a ℚ-combination of products of `k` of the `Dᵢⱼ`. For a curve without CM over a number field, Serre's open image theorem (cited) puts `sl₂` inside the Lie algebra of the `ℓ`-adic image, and this is the Tate theorem's shape there.

**What it teaches.** Frobenius is a corner. The Frobenius root of a curve over `𝔽_q` is the hole's shape of §6, and the torus it defines is always CM. Arithmetic Frobenius plays the part of the complex structure, with `π` in place of `i`. Tate's theorem for `Eⁿ` is the corner Hodge theorem at that shape, and Hasse is the band. Two halves do the work: Frobenius is multiplicative on the ring, and the ring is additively the sum of its types. The reading breaks exactly at the supersingular curves, where a power of Frobenius is a scalar. For the Frey curve the corners are the odd primes off `rad(ABC)`, minus the zeros of Deuring's polynomial; abc is a statement about the primes where it leaves the corners.

**Triviality.**
- The hypotheses of `tate_ordinary` are satisfiable. Any trace prime to `q` works, e.g. `a = 1`, `q = 2`, where `hgen_of_coprime` applies.
- The hypotheses are not always true: `hgen_zero_fails` shows the supersingular boundary.
- `abc_frey_corners` composes two statements. Its new content is `frey_isElliptic_iff`, which identifies the corners with the primes off `ABC`. The bound is `freyDiscSzpiro` as it stood.
- The content of `tate_mem_Hpq` is the eigenvalue count `π^s π̄^{2k−s} = q^k ⟺ s = k`. The content of `hgen_of_coprime` is Lucas's `U_d ≡ a^{d−1} mod q`.

**Not here.**
- `Λ n` as `⋀ T_ℓ ⊗ ℂ` with the Galois Frobenius; any join to AxiomMath's étale cohomology.
- Supersingular curves, where `NS(E × E)` has rank 6 > `h^{1,1}`.
- Serre's open image theorem (cited).

## 138. Words are residues: the Gauss map's word machinery on the Collatz map, Frobenius words, the full code, and the Frey curve, 2026-12-27

Tom: "I bet you we have teh solution in the repo", "galois frobius", "the prime orbits and all the rules about commute and
adding", "and we have the codes … for all this which would help.. great you found it words", "frey curve and abc?".
`Vendor/Whole/Dec27/Collatz/Words.lean` (29 theorems), `WordsCode.lean` (7), `WordsFrey.lean` (10), each with `#print
axioms` in `Axioms/`, standard axioms.

**What was there.** By name the tree had nothing on Collatz divergence (§132's search). By its objects: the closed orbits of
the Gauss map read through words (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/`): `wordEquiv` (words of length `n` are the
points of period `n`), `mult_add` (the multiplier is a cocycle), `hasSum_density` (the words carry the invariant density),
`TraceWords`, `OrbitClasses`; today's `RH.PrimeOrbits.steps_loop` (an orbit weighs its length); `frobAt` on the 5-tower
(§130); the weight enumerator `RH.CodeLadder.wEnum`; the Frey modification `RH.AbsoluteShtuka.freyMod` and OpenAI's
effective abc (`RH.AbcEffective.explicit_abc`), already applied to the cycle's triple in `CycleAbc`. Also read and not the
join: `NoEscape` (Soundararajan's escape of mass, not an orbit bound), `DoublingJulia` (bounded orbits of `z² − 2`),
`PenroseFocusing`.

**Words are residues.** The shift rule `orbit (n + 2^k t) k = orbit n k + 3^{m_k} t`, with the first `k` parities kept
(`orbit_shift`), makes the word of length `k` a function of `n mod 2^k`, and two residues with one word have one composite
`x ↦ (3^m x + S)/2^k`, so `2^k ∣ r − r'` (`word_dvd`): **`terras`**, the Collatz map's `wordEquiv`.

**The adding rule.** The multiplier of a word is a product over letters that commute: **`sum_pow_odd`**,
`Σ_{r<2^k} x^{m_k(r)} = (1 + x)^k`. It is the weight enumerator of the full code `F₂^k` (`sum_words_wEnum`, `wEnum_full`),
the residues filling the code (`codeword_bijective`). At `x = 3` the multipliers average to one (`multiplier_mean`,
`multiplier_sum`): `T` keeps the density, as the Gauss map keeps Gauss's. At `x = √3`, Markov: at most `2^k ρ^k` residues
have a word that does not contract, `ρ = (1 + √3)/(2√2) ≈ 0.966` (`card_bad_le`).

**Both halves at one witness.** **`collatz_iff_drops`**: the conjecture is that every `n ≥ 2` drops below itself.
**`least_not_drops`**: an orbit that never reaches 1 has a least value, at least 2, that never drops: the least element of a
second cycle and of an escaping orbit alike. In a contracting class every number past the first `orbit r k + 1` drops within
`k` steps (`drops_of_class`), so `#{n < N : ¬ Drops n} ≤ ρ^k N + C_k` (`card_not_drops_le`) and **`density_not_drops`**:
the numbers that never drop have density zero (Terras 1976, Everett 1977).

**Frobenius words.** For every `N` prime to 6, the word of the steps, odd letter `σ₃σ₂⁻¹`, even letter `σ₂⁻¹`, formed in
`(ℤ/N)ˣ` and carried to `Gal(ℚ(ζ_N)/ℚ)` by `autEquivPow`, is `σ₃^m σ₂^{−k}` whatever the order (`word_prod`,
`frobWord_eq`), trivial exactly when `N ∣ 2^k − 3^m` (**`frobWord_eq_one_iff`**), a function of `n mod 2^k`
(`frobWord_mod`); on a cycle its triviality makes `N ∣ S` (`cycle_frobWord`).

**The Frey curve.** For a contracting word the triple `3^m + (2^k − 3^m) = 2^k` has a Frey modification `freyWord`. The
Frobenius word fixes `ℚ(ζ_N)` exactly when `N²` divides its discriminant `16 (ABC)²` (**`frobWord_eq_one_iff_disc`**); its
legs `p ≥ 5` are the primes where the Frobenius word is trivial (**`mem_legs_iff_frobWord`**); abc gives
`2^k ≤ cutoff δ (∏ legs)^{1+δ}` (**`abc_frey_legs`**); on a cycle, each leg `p ≥ 5` divides `S` (`cycle_frey`).

**What it teaches.** The order of the letters is the whole problem. Everything that sees only the letter counts — the
multiplier, the Frobenius element, the weight, the Frey discriminant — is abelian, factors over the letters, and is
controlled: the multipliers average to one, the typical word contracts like `(√3/2)^k`, so almost every number drops, and
the gap's primes are many by abc. What sees the order is `S`, the sum the `+1`s leave, and every bad orbit sits on it: a
second cycle needs the gap's many primes to divide `S`; an escaping orbit needs its least element in the density-zero set of
numbers whose words never let them drop.

**Triviality.** The shift rule and Terras's bijection are an induction and a divisibility; the adding rule is
`Fintype.prod_sum`; the density theorem is classical, here from the tree's word machinery; `frobWord_eq_one_iff_disc` is
`N ∣ G ⟺ N² ∣ 16 (3^m G 2^k)²` for `N` prime to 6; `abc_frey_legs` is OpenAI's abc, the radical being the product of the
legs by definition. **Not here:** `NoNontrivialCycle`, `NoDivergence`; density zero is not emptiness, and no bound on `S`
contradicts abc's primes.

## 139. Where fine lines end, and what the defect still lacks to make mass, 2026-12-27

Tom: "yeah unless a defect no mass .. launch 2 agents and see .. I don't think it's trivial but you're missing something"; "I mean solve it"; "they should be looking and trying to find". `Vendor/Whole/Dec27/WallDrop/ThinReach.lean`, `RH.WallDrop`, 25 theorems with `#print axioms`, standard axioms. **The gap at weak coupling is not proved.**

**In Lean**, Wilson's SU(2) state on `(ℤ/L)⁴`, every `β > 0`, every `L`:
- `one_link`: the other links held, the mean of a link is a rotation times `m`, `m² ≤ (6β + 1)/(6β + 4)`.
- **`loose_loop`**: a loop through `n` links, no two on one plaquette, has `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`. `straight_loop`: a straight stretch of `n` links is enough. `mixed_loops`: the same for every average of such loops.
- **`bigMean_sq_le`**: the big plaquette of side `n` made of fine lines has `M² ≤ ((6β + 1)/(6β + 4))ⁿ`.
- **`thin_total`**, `thin_floors`: over all the doublings together `∑ M² ≤ K + 1` with `2ᴷ ≥ 2β + 2`, so the floors of `one_twist` add up to at most `(2/9)(K + 1)`. These are the bounds from below; the drops themselves are not bounded from above here.

This replaces the "expected" of §136: thin lines end at the length `β`, and averaging over many fine paths does not help. The tree and ym_gap had no decay of a Wilson loop at every coupling. It is a perimeter bound (Simon and Yaffe's), from above; no area law.

**What was missed** (the two readings of the tree by agents, checked here in the Lean; the arguments below are on paper, not in Lean):
- **A loop that opens is not the defect.** The bound above uses the plaquettes at a link and nothing of the colours, and the same argument would open the loops of light. `TwoDefects` said the opening alone cannot be enough.
- **The averaged blocking is done above `bar`.** OpenAI's step averages many transported lines and makes them rotations again (`YM/RG/Block.lean`, `prediction`), and the fall of the coupling is proved at every level down to `bar > 650000` (`History.Transfer`, `Running`, `reaches`). A drop for averaged links at weak coupling would prove that again. What is open is below `bar`.
- **The slip alone is not enough: the test of matter.** `slip_drop` uses that the colours do not commute and that the force on a link is bounded. Both stay true with many flavours of quarks, where the coupling is expected not to run and there is no mass. To one loop the slip is the 4 of `11/3 = 4 − 1/3`; the screening is what is left out. So "no defect, no mass" holds one way only, and a proof has to compare the slip with the screening.
- **The rotor proof does not go across, for a reason of symmetry.** For the rotors a turn by any angle is a symmetry, so its response can be small. For the links only the half turn `−1` is. A plane of links turned by an angle between costs something for each unit of its area, so the response at the angles between grows like `L²`. The route "small response at every angle, so the flips are not seen" (`ratio_of_curvature` on `SlicePath.turned`) has a hypothesis that fails on large boxes.
- **One more test: two phases.** The SU(2) adjoint action has colours that do not commute and a first order line where two phases stand together and no box is pure (ym_gap `ModelRate.lean`; the line itself is numerics). So the states without flux are not a technicality: they are where such a line would show.

**The open statement for the running, as it stands now.** Take one twist whose variance is at most `C β`, and a chain of blockings by averages. At each scale the slip of the blocked field takes at least a fixed amount from the twist if the twist still has at least a fixed part of the blocked field's own stiffness. With that, `ScaleSplit.scales_le` says that the blocked loop opens after at most `C' β` doublings. That the twist keeps that part while the loop is closed is open; it is false with enough matter, so it must use the pure gauge theory. After it: from the opened loop to a pure box, where the states without flux need their own bound.

**Tests a proof has to pass:** light (U(1)), the running (`blocked_length_unbounded`), matter, two phases.

## 140. The doubling ladder `ℤ² → D₄ → E₈ → BW₁₆ → BW₃₂` is one theorem, 2026-12-27

Tom: "Prove the whole ladder", "One theorem for every step from ℤ² to BW₃₂, wired to the tree's lattices". `Vendor/Whole/Dec27/DoublingLadder/{Step, Shells, Ladder}.lean`, `RH.DoublingLadder`, 87 theorems, standard axioms, no `sorry`, no certificates, built under `scripts/memguard.sh`; `#print axioms` in `Axioms/Ladder.lean`.

**What was there.** Five lattices in five files by five constructions: `lam 1`, `lam 2`, `lam 3` (Construction A), `bw16` (Construction B), `bwD` (Construction D), and their five counts. Plotkin's `(u | u + v)` for the codes at every degree and length (`CodeDescent.plotkin`), the derivative of a word (`BW32Clifford.deriv_mem`), and the flip at 32 (`J_J`, `J_bwD`). No step from one lattice to the next.

**The statement** (`doubling_ladder`). With `dbl k L = {v : lo v ∈ L, hi v ∈ L, lo v − hi v ∈ J_k L}` and `J_k (a, b) = (a + b, a − b)` on the digit `k`:
- `dbl k (lam 1) = lam 2`, `dbl k (lam 2) = lam 3`, `dbl k (lam 3) = bw16`, `dbl k bw16 = bwD`, for every digit `k`, and `J_k` carries `bwD` to `L32rm`;
- `J_k² = 2`, and `J_k` doubles the form;
- the shortest lengths `1, 2, 4, 8, 16` and the counts `4, 24, 240, 4320, 146880`;
- every shortest vector has exactly `2n` partners `w` with `u − w` flipped: `4, 8, 16, 32`.

**How it goes.** One proof for the four steps (`step`, every `m ≤ 4`). Read a vector to two binary digits. The rung `m` is "first digit in `RM(1, m)`, second in `RM(3, m)`"; the flipped rung is "`RM(0, m)`, `RM(2, m)`", because the flip is a derivative with one carry (`flipJ_fwd`, `flipJ_bwd`). Plotkin on both digits gives the rung `m + 1`; the borrow in `lo v − hi v` is a product of two affine words, of degree 2.

**At every length** (`Shells.lean`): doubling doubles the shortest length (`dbl_min`); the shortest vectors of the double are `(Jx, 0)`, `(0, Jx)` and the pairs `(u, w)`, and nothing else (`dbl_shell`); two partners of one `u` are equal, opposite or at right angles, because their difference and their sum are both flipped (`mates_orth`). The full frames then follow from the tree's counts, `(2n + 2)|S|` at each step (`mates_eq`). The tower goes on past 32 with shortest length at least `2^m` in dimension `2^{m+1}` (`tower_min`).

**What it teaches.** `E₈` is not a special construction on this ladder: it is the third time one move is made. The move is a flip whose square is doubling, and what it lowers is the degree of a polynomial on the cube, by one. A lattice remembers two digits up to 32; at 64 a third digit is needed (`step_stops`).

**Triviality.** `dbl` is defined without the codes, and the five lattices were defined before it, so the four equations are not true by construction. `step_stops` shows the hypothesis `m ≤ 4` is used: `4e₀` has both digits zero and is too short for the double of `BW₃₂`.

**Not here.** That the full frames hold past 32 (the counts are used). Any link between `J_k` and the flip of the hole's horizons `r ↦ D/2 − r` (`Doubling.rungRefl_double`): both double, and no theorem joins them. The Leech lattice, which is a step at two and not a doubling.

## 141. Light may be turned by any angle, the gluons of SU(2) only by a half turn, 2026-12-28

Tom: "isn't that the state before to the state after penrose aeon and unvierse, so makes esnes that the gap is kerr being more extremal and defect to driive it.. if energy is light it just zooms so there has to be something symetry of light vs symteyr of gluones"; "Prove the turning. Any angle for U(1), only ±1 for SU(2), in Lean; doesn't give the gap". `Vendor/Whole/Dec28/FreeTurns/{Sheet, LightAndGluons}.lean`, `RH.FreeTurns`, 44 theorems with `#print axioms`, standard axioms.

**What was there.** ym_gap's `CenterSymmetry` (2026-11-15): on OpenAI's public lattice, for any closed gauge group, a sheet of links (direction `a`, starting at `x_a = t₀`) multiplied by an element that commutes with the group leaves the energy as it was. No converse, and U(1) was not named as a group of that lattice.

**The statements**, every size `l`:
- **`free_iff`**, any gauge group: a sheet with a turn `c x` at each link costs nothing on every field exactly when `c` is the same all over the sheet and commutes with the group. `free_const_iff` for one element.
- **`light_free`**: for U(1) every angle is free; `light_sheet_iff`: the same angle all over the sheet. `light_law`: every mean is unchanged, at every coupling. `light_line`: the loop once round the torus gets `e^{iθ}`.
- **`su2_free_iff`**: for SU(2) only `1` and `−1`; `su2_sheet_iff` with a turn of its own at each link; **`su2_angle_iff`**: a turn by `θ` is free exactly when `sin θ = 0`. `suN_free_iff`: for SU(n + 1) the scalars with `ω^{n+1} = 1`.
- **`su2_cost`**, `su2_angle_cost`: for a turn by `θ` there is a field of energy zero on which it costs `2 l³ sin² θ`.

**How it goes.** All links of one direction `V`, the others one: a flat field. If the turn is free there, every turned plaquette is one, so the turns at neighbours agree and commute with every `V`.

**What it teaches.** The difference between light and gluons that Tom asked for, on one lattice: a continuous angle against two values. It is also the reason given in §139 for the rotor proof not going across, now for the energy in Lean: between the two free turns every turn costs an amount for each link of the sheet, on some field.

**The other parts of his sentence, as they stand in the tree.** The aeon: `RH.AeonCurve.dust_iff`, a mass term breaks `a ↦ −1/a`. The hole: exactly extremal is no defect and no gap (`DefectClimb.defect_zero_iff`); the lattice has a gap exactly when every state above the vacuum is past extremal (`uniformGap_iff_past`, a change of words).

**On paper, known, not in Lean.** At weak coupling the photon is the massless wave that goes with light's continuous symmetry; a symmetry with two values asks for none. Both theories start with no length of their own, and the gluons' coupling makes one.

**Triviality.** One half is `wilsonEnergy_centerTwist`, the other a test on flat fields. The cost is for a chosen field, not for the state. **Not here:** the gap. That no symmetry keeps gluons massless does not make them massive; with many quark flavours none is expected.

## 142. The holonomy of a Collatz word: every trace sees the counts, the order is the corner, 2026-12-28

Tom: "okay lets commit, and chase where to wire". `Vendor/Whole/Dec27/Collatz/Holonomy.lean`, 9 theorems with `#print
axioms` (`Axioms/Holonomy.lean`), standard axioms.

**Where the order could wire (searched by object).** The tree's machinery for loops reads them through traces of ordered
products: Mayer's traces over words (`RH.GravityLaw.ClassicalLimit.hasSum_Tr_pow`), Matsuura and Ohta's zeta with matrix weights
on the edges and its Wilson loops (`RH.IharaKM.cycle_expansion`, `loopSum`, `charpolyRev`, 67 files in `Theorems/`), Hecke's
commuting covers (`RH.GravityLaw.HoleLattice.coverAll_comm`, `coverOp_coverAll`; the Collatz composite as one cover,
`RH.Collatz.composite_cover`). Also the subspace theorem on S-unit sums (`RH.AbcSubspace`, a hypothesis) and the cusp terms of the
trace formula (`ClassicalLimit/CuspTerm.lean`). By name there was nothing on Lyndon words or necklaces outside OpenAI's YM and
BSD files.

**The holonomy.** The steps are the Möbius matrices `(3 1; 0 2)` and `(1 0; 0 2)`; their ordered product along a word is the
composite, `(3^m S; 0 2^k)` (**`holo_eq`**). The order of the letters enters only through the corner.

**What every trace sees.** `tr H^j = 3^{mj} + 2^{kj}` (**`trace_holo_pow`**) and `det(1 − X H) = (1 − 3^m X)(1 − 2^k X)`
(**`charpolyRev_holo`**, the one-loop factor of `RH.IharaKM`'s zeta): two words with the same counts have the same traces of
every power and the same factor, however their letters are ordered (**`holo_trace_eq_of_count`**). Over `ℚ` the two are
conjugate (`pattern_conj_rat`). So the Wilson loops, Mayer's traces, the Hecke eigenvalues of the covers, and everything abelian
of `Words`, `WordsCode`, `WordsFrey` are functions of the diagonal.

**What the order decides.** The holonomy is scalar mod `N` exactly when `N` divides the gap and the corner
(**`holo_scalar_mod_iff`**); the Frobenius word is trivial at `N` exactly when the diagonal entries agree mod `N`, a repeated
eigenvalue (`frobWord_eq_one_iff_holo`); a pattern carries a whole-number cycle exactly when its holonomy is scalar mod its gap
(**`cycle_iff_holo_scalar`**), exactly when it is conjugate to its diagonal over `ℤ` (`cycle_iff_holo_lens`). At a prime of the
gap the holonomy has one eigenvalue twice and is a scalar or a Jordan block; that is the cycle test there.

**What it teaches.** The holonomy is an element of the Borel group: two characters on the diagonal and an extension class
between them in the corner, `S mod (2^k − 3^m)`. The tree's traces, zetas, Frobenius elements, weights and discriminants all
factor through the diagonal, which is why they control the counts (almost every number drops, abc's many primes) and say nothing
about a cycle. The corner is seen only by integral conjugacy: by the lattice `ℤ²` the holonomy acts on. The next join is the
lattice modification of `ℤ²` by the holonomy's two eigenlattices, of index `G/gcd(G, S)`, a `LegModification` in the tree's
shtuka language whose legs are the primes of the gap where the cycle test fails; a cycle is the trivial modification.

**The Gram** (Tom: "did you check out the gram as well"; `HolonomyGram.lean`, 4 theorems). The holonomy fixes `∞` and the loop
point `S/G`; the binary form with those roots, `G xy − S y²`, has the Gram `(0 G; G −2S)` (`loopGram`), of determinant `−G²`, the
gap part of the Frey discriminant (`loopGram_det`). The holonomy is a similitude of it with multiplier `3^m 2^k`
(**`holo_similitude`**), and a pattern carries a cycle exactly when a unipotent shift makes the Gram `G` times the hyperbolic
plane (**`cycle_iff_gram`**), the shift being the cycle's own start `S/G`. The Gram's determinant and multiplier are the counts;
the corner `−2S` is the order. The tree's other Grams were read (`RH.GrossLattice.grossGram`, `RH.BrandtTower.gramForm`,
`RH.EichlerHurwitz.gram`, `RH.ConnectWeil.gram`, `Thermo47.redForms_neg3/neg4`): they are definite or of fixed discriminant, and
none is a form of square discriminant `G²`, where the class is this split test.

**Triviality.** `holo_eq` is the composite of Möbius matrices; the trace statements are the diagonal of powers of a triangular
matrix; the cycle statements are `pattern_cycle_iff` and `pattern_cycle_iff_lens` through `holo_eq`. What is new is the
negative half made exact: no trace of the holonomy separates two orders of the same letters.

## 143. The Hecke relation for the modular polynomials, and Serre's law for the supersingular networks down to its diagonal, 2026-12-28

Tom: "okay chase and prove this", "Build them" (the cyclic traces, the Hecke relation, the square levels). `Vendor/Whole/Dec27/PastExtremal/{SerreTrace, CyclicTrace, SquareDiag, HeckeCoset, HeckeRelation, SupersingularSerre}.lean`, `RH.PastExtremal`, 26 theorems with `#print axioms`, standard axioms, each built under memguard.

From the FLT body: `ModularPolynomialData.dvd_resultant_of_mul` (`Φ_{ℓM}` divides `Res_Z(Φ_ℓ(X, Z), Φ_M(Z, Y))`), `ModularCurve.minpoly_jqN_map_eq_prod_slots` (the coset factorization of `Φ_N(j(q), Y)` after `q ↦ q^N` into `K((q))`, `K` holding a primitive `N`-th root `ζ`), with its inputs `finrank_adjoin_jqN_eq_dedekindPsi` and `modularFunctionField_eq_full`; `minpoly_jqN_eq` with `phiIrreducible_all` (`Φ_N(j, Y)` is the minimal polynomial of `j(q^N)`); `dedekindPsi_prime_pow`; the `TS` Laurent-series lemmas of the FLT proof of `isUnit_leadingCoeff_diag_of_not_isSquare` (`TS_injective`, `qTwist_TS`, `qExpand_TS`, `iota_jq`, `cycUnit`); the class count `card_eq_ssCountFormula_of_ssPlaces`; and the tree's `RH.GapSurvival.heckeMat`, `RH.BoostRotation.heckePow`, `RH.HeckeAngleLaw.average_heckePow`, `RH.FltInputs.ramanujan_every_level`, `TraceBound.ss_evalAt_injOn`.

- **`HeckeRelation.resultant_eq`**: for every prime `ℓ` and `m ≥ 1`, `Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y)) = Φ_{ℓ^{m+1}}(X, Y) · Φ_{ℓ^{m−1}}(X, Y)^c` in `ℤ[X][Y]`, `c = ℓ + 1` at `m = 1` and `c = ℓ` for `m ≥ 2`. The steps: `roots_fib` (the coset factorization after any ring map of `K((q))`), `fib_resultant` (the resultant's fibre is the product of the fibres over the roots, by `resultant_eq_prod_eval` and `Polynomial.funext`), `root_class` (at `J = j(q^{ℓ^{m+1}})` every root of the resultant's fibre is a coset of level `ℓ^{m+1}` or of level `ℓ^{m−1}`), `pow_of_dvd` (a monic divisor all of whose roots are roots of one irreducible `P` is a power of `P`), `dvd_of_root`, `psi_rel` (`c ψ(ℓ^{m−1}) + ψ(ℓ^{m+1}) = (ℓ + 1) ψ(ℓ^m)`).
- **`HeckeCoset.compose`** (Mathlib only): a level-`ℓ` coset `(a₁, b₁)` followed by a level-`ℓ^m` coset `(a₂, b₂)` gives the series `j(ζ^{b₁a₁a₂² + ℓb₂a₂} q^{a₁²a₂²})`, which is a level-`ℓ^{m+1}` coset (`a₁ = a₂ = 1`, `b = b₁ + ℓb₂`; or `a₁ = ℓ`, `a = ℓ^{i+1}`, `b = b₂`) or a level-`ℓ^{m−1}` coset at `q ↦ q^{ℓ²}` (`a₁ = 1`, `a₂ = ℓ^i`, `i ≥ 1`; or `a₁ = ℓ`, `a₂ = 1`, `ℓ ∣ b₂`).
- **`SquareDiag.diagPoly_ne_zero`**: `Φ_N(X, X) ≠ 0` in `ℤ[X]` for every `N ≥ 2`, the square levels included: `j(q^N) = j(ζ^{ab} q^{a²})` forces `N = a²`, `ζ^{ab} = 1` (`TS_injective`), so `a ∣ b < a`, `b = 0` and the coset condition gives `a = 1`. **`diagPoly_map_of_lt`**: mod every prime above the leading coefficient's size it stays nonzero of the same degree.
- **`SerreTrace.serreMoments_of_trace`**: `SerreMoments q` for Ramanujan networks of degree `q ≥ 2` whose normalized traces `Tr p_k(count)/h` tend to `[k even]`. `trace_heckeMat_eq_sum` (spectral theorem), `sum_heckePow_netEig` (the symmetrized step is the count matrix conjugated by `√mass`), `hPoly`, `hPoly_degree`, `momentLim_of_hPoly` (the Hecke polynomials span), `vac_small` (eigenvalues at `(q + 1)/2√q > 1` are `o(h)`, from `planch_pow_le`).
- **`CyclicTrace.trace_limit_of_loops`**, **`serreMoments_of_loops`**: `cycMat` (`c₀ = 1`, `c₁ = T`, `c₂ = T² − (q + 1)`, `c_{k+3} = T c_{k+2} − q c_{k+1}`), `heckeMat_add_two` (`p_{k+2} = c_{k+2} + p_k`), `abs_trace_heckeMat_sub_le`, `rowAbs_cycMat_le` (rows at most `(2q + 2)^m`), `abs_trace_le_loops`: if `h → ∞` and the loops of each `c_m` stay bounded in number, `Tr p_k/h → [k even]`.
- **`SupersingularSerre.serreMoments_of_cycDiag`**: for every prime `ℓ`, the Ramanujan networks of `ramanujan_every_level` at the levels `p_j` (the least prime `≥ j + ℓ + 5`, over a valuation ring of `ℚ̄`) satisfy `SerreMoments ℓ` if `CycDiag p ℓ` holds at every large prime `p`. `card_ssPlaces_ge` (`h ≥ (p − 1)/12`, `nuTwo_le_two`, `nuThree_le_two`), `loops_le` (with `CycDiag`, at most `deg Φ_{ℓ^m}(X, X)` loops).

**What it teaches.** The Hecke relation `T_ℓ T_{ℓ^m} = T_{ℓ^{m+1}} + ℓ T_{ℓ^{m−1}}` is a theorem about integer polynomials, with no curves and no places in it: a composite of cyclic cosets is cyclic or backtracks, and irreducibility does the counting. Serre's equidistribution for the supersingular networks is then the statement that cyclic self-isogenies are rare, and their number is bounded by the degree of one integer polynomial at every level.

**Named, not proved.** `CycDiag p ℓ`: a loop of the cyclic matrix `c_m` of the network's step at `ℓ` sits at a class `x` with `Φ_{ℓ^m}(j(x), j(x)) = 0`. It follows from `resultant_eq` once the network entry `(y, x)` is the root multiplicity of `j(y)` in `Φ_ℓ(j(x), Y)` (the FLT body's ord-of-norm formulas, or `HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount` with the factorization over subgroups) and the relation is read mod `p` on the supersingular roots (`mem_ssJSet_of_mem_roots_fibrePoly`).

**Triviality.** `resultant_eq` is an identity of integer polynomials whose two sides are built differently (a resultant against a product of modular polynomials); `diagPoly_ne_zero` is not true by construction (the leading coefficient at square `N` is not a unit). `serreMoments_of_cycDiag` is conditional on `CycDiag`, stated about the FLT body's matrix, not about the eigenvalues.

## 144. One Frobenius: the corner joined to complex multiplication, Néron–Severi, FLT's degree, the Galois Frobenius, the Satake angle and the root, 2026-12-28

Tom: "join it all up". `Vendor/Whole/Dec27/CMTorus/HodgeTateJoins.lean`, `RH.CMTorus.HodgeRing`, 21 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`. Written into note 7 §9; `docs/notes/check/EveryStateACurve.lean` now prints 67 headline theorems, all standard.

**Found and used.**
- `RH.CMTorus.HodgeLocus.endSet` (the endomorphisms of `E_τ`), `HodgeNS.Phi_mul`, `Phi_mem_Hdg`, `Hdg_one_eq_Phi` (§135).
- `WeilPos` (`Nov07/WeilPositivity/HasseElliptic`): `frobeniusPoint`, `frobeniusTrace` (`t = d(1 + π) − 1 − q`), `frobenius_charPoly`, `frobeniusTrace_sq_le` (Hasse for `t` from FLT's positivity), `d_intCast`, `d_frobeniusPoint`, and FLT's degree `DualExist.d`, `d_para`, `q_line`.
- `RH.FreyStitch.LAdicTrace`: `frobenius_quadratic_torsion`, `exists_linearIndependent_pair`, `torsionBasis`, `frobenius_smul_eq`; `TateModule`: `tateModule`, `tate_smul_apply`; `SpinCircle.spin_angle`.
- `RH.LucasDiophantine.lucasU_rotation`, `lucasU_mul_sub_of_roots`, `map_lucasU`; `RH.PastExtremal.every_level_root`.

**The joins.**
- **Complex multiplication** (`root_mem_endSet`). The Frobenius root `π` is an endomorphism of the corner torus `ℂ/(ℤτ + ℤ)`, `τ = π − a`: `π·1 = τ + a`, `π·τ = −q`. This is the Deuring lift, in the model. On periods `π(xτ + y) = yτ + (ay − qx)` (`root_mul_period`). The model's Frobenius is the pullback of this multiplication (`frob_pullback`), and `frob² − a·frob + q = 0` (`frob_quadratic`).
- **Néron–Severi** (`tate_two_eq_NS`). The Tate classes of degree 2 on `E²` are the rational points of `CMTorus`'s `NS = End ⊕ U` under `Φ`, with cup product `ns(q, −a, 1)`. On `End = ℤ + ℤτ` this is the norm `x² − axy + qy²` of `ℤ[π]`: Tate's theorem for `E × E` in its own form, in the model.
- **FLT's degree** (`deg_frob_line`, `deg_eq_normSq`). For an elliptic curve over a finite field, `d(m + nπ) = m² + mnt + n²q = |m + n·holeShape q t|²`.
- **The Galois Frobenius.**
  - `galois_strict`: over `𝔽_p`, `t² < 4p`, from FLT's positivity and `4p` not a square.
  - `galois_corner`: the corner is CM, with `π` as an endomorphism.
  - `galois_companion`: on `E[ℓ]`, where Frobenius is not a scalar, a basis with `Frob b₀ = b₁`, `Frob b₁ = −p b₀ + t b₁`, the model's formulas.
  - `frobenius_quadratic_tate`: `σ² − tσ + p = 0` on the Tate module.
  - `galois_tate`: Tate's theorem in the model for the Galois trace, where `p ∤ t`.
- **The Satake angle.**
  - `hgen_iff_lucasU`: no power of `π/π̄` is one ⟺ no `U_d(a, q)` vanishes.
  - `hgen_iff_angle`: at `a = 2√q cos θ` ⟺ no `sin dθ` vanishes, i.e. `θ/π` is irrational.
  - `ordinary_angle`: the spin-circle angle of every ordinary curve over a finite field is an irrational multiple of `π`.
- **The root.** `state_frobenius`: a state strictly inside the band has its shape as the eigenvalue of the model's Frobenius of trace its value. `network_frobenius`: the same at every state of the supersingular network at every prime level.

**What it teaches.** There is one Frobenius. Its root is the hole's shape, it is complex multiplication on the corner torus, its matrix is the Galois Frobenius on `E[ℓ]`, its degree form is FLT's isogeny degree, its angle is the Satake angle, and its Tate classes on `E × E` are the Néron–Severi lattice. The positivity behind Hasse is one statement read three ways: FLT's degree is positive (Weil), the norm of the corner torus is positive, and the cup product of `E × E` has the Hodge index. `deg_eq_normSq` and `Phi_mul` identify them. Tate's theorem fails exactly when the Satake angle is a rational multiple of `π`.

**Triviality.**
- `state_frobenius`, `network_frobenius`, `galois_tate` and `tate_two_eq_NS` compose proved statements; the new content is the reading.
- `frob_pullback`'s content is `root_mul_period`, that `π` is a root of `X² − aX + q`; the coefficient identity is `ring`.
- `deg_frob_line`, `deg_eq_normSq`, `galois_strict`, `galois_companion`, `frobenius_quadratic_tate` and `hgen_iff_angle` carry content: FLT's parallelogram law, the cyclic vector on `E[ℓ]`, the Galois action on `T_ℓ`, Lucas's rotation formula.

**Not here.**
- `t = a_p`: the degree trace is the point-count trace given `#Fix(π) = d(1 − π)` (`frobeniusTrace_eq_traceOfFrobenius`), not proved.
- A `ℤ_ℓ`-basis of `T_ℓ`: the companion basis is on `E[ℓ]`.
- Eichler–Shimura: that the network's states are Frobenius traces of curves, not only of the model's Frobenius (the `WireWeil` doors' hypothesis).

## 145. The gap of a step is how far the turning cell stands past wide open, and the script brought up to the Lean, 2026-12-28

Tom: "isns't there a bit of error in the video we have like the difference between the magic and wickrotaiton boost dacay opens up the curvature gap"; "why don't we update it based on the lean maybe as well". `Vendor/Whole/Dec28/CellGap/CellGap.lean`, `RH.CellGap`, 13 theorems with `#print axioms`, standard axioms; `scripts/explainer/SCRIPT_V2.md`, chapters 31, 33 and 50.

**What was there.** The gap `(√q − 1)²` between light and the cheapest turning wave of the step `q` (`LadderGap`); the Wick angle, twice the cell's vertex angle less a right angle, with the magic angle at `q = 2` and `arctan φ` at `q = φ²` (`WickAngle`); their difference `φ² − 2 = 1/φ` (`wick_magic_gap`, thesis ch. 4); the jitterbug as one uniform turn, wide open at `45°` (`JitterbugPhase`). The gap was not read on the cell.

**The statements.** With `√q = tan θ` the gap is `(tan θ − 1)²` (`gap_on_cell`), closed exactly at `45°` (`closed_iff`), the stage where the mirror of the prime two stands still (`open_is_fixed`). The step's boost, matched with an angle, is twice the angle past open (`turn_past_open`). The magic angle and the golden one are two stages past open, with the gaps `3 − 2√2` and `1/φ²` (`magic_and_golden`, `golden_less_magic`). The matched angle always falls short of the boost, by more at larger boosts (`turn_lt_boost`, `shortfall_grows`).

**What it teaches.** The difference of the two angles is exact and is no error, and the gap does not open between them: it opens from `45°` and is open at both. **Not here:** the mass gap. It is the gap of a Hecke step. The 3 per cent between the unfolding's count and the running (`blocked_length_unbounded`) is not this difference either: it depends on the block's side (by hand the two agree at a side of about `1.93`), so it belongs to the unfolding rule.

**The script.** Chapter 31 has the free turns, the six doublings, where fine lines end, and the test with quarks; chapter 33 the match of boost and angle; chapter 50 the gap on the cell. The voice has no symbols, the theorems are in the source notes. The pictures are not drawn.

**Triviality.** Trigonometry of `t = √q`. New is the place where the gap closes.

## 146. The Hecke relation mod `p` on the supersingular networks: Serre's law from one entry, 2026-12-28

Tom: "Build them". `Vendor/Whole/Dec27/PastExtremal/HeckeMatrix.lean`, `RH.PastExtremal.HeckeMatrix`, 4 theorems with `#print axioms`, standard axioms. It reads `HeckeRelation.resultant_eq` (§143) at a supersingular `j(x)` in characteristic `p ≥ 5`, `ℓ ≠ p`, with `fib_resultant` over the algebraically closed residue field, the FLT body's `mem_ssJSet_of_mem_roots_fibrePoly` (the roots of `Φ_ℓ(j(x), Y)` are supersingular), `PhiGen.evalAtJ_injective`, and the private lemmas of `card_eq_ssCountFormula_of_ssPlaces` copied as in `TraceBound.lean`.

- **`exists_ssPlace`**: every supersingular `j`-value is the `j` of a level-one supersingular place; with `TraceBound.ss_evalAt_injOn`, exactly one.
- **`fibrePoly_one`**: `Φ_1(X, Y) = Y − X`. **`rootMult_prod`**, **`rootMult_pow`**, **`sum_roots`**: a sum over the roots of `Φ_ℓ(j(x), Y)` is a sum over the places, weighted by multiplicity.
- **`nmat_rel`**: `N_k(y, x) = mult_{j(y)} Φ_k(j(x), Y)` satisfy `Σ_{x'} N_{ℓ^m}(y, x') N_ℓ(x', x) = N_{ℓ^{m+1}}(y, x) + c N_{ℓ^{m−1}}(y, x)`. **`nmat_eq_cycMat`**: `N_{ℓ^m}` is the cyclic Hecke matrix `c_m` of `N_ℓ` (`cycMat_comm`, `cycMat_transpose`, `nmat_one`).
- **`cycDiag_of_entryMult`**: with `EntryMult p ℓ` (the FLT body's `ssHeckeMatrixC (y, x)` equals `mult_{j(y)} Φ_ℓ(j(x), Y)`), `CycDiag p ℓ`. **`serreMoments_of_entryMult`**: with `EntryMult` at every large prime, `SerreMoments ℓ`.

**What it teaches.** On the supersingular networks the cyclic matrices are the root-multiplicity matrices of the higher modular polynomials, with no curves: Eichler's trace formula for `T_{ℓ^m}` at every level reduces to the count of the network's own step.

**Named, not proved.** `EntryMult p ℓ`. The tree has two roads to it: the FLT body's ord-of-norm formulas (`Place.ord_norm_eq_sum_fiberOver_of_isSeparable`, `ord_norm_sub_eq_ord_eval`, with `entry_eq_finsum` and `ramificationIndexAlong_heckeAlphaC_eq_ord` of the dual-pair proof), or `HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount` with the factorization `fibrePoly_j_eq_prod_fullKernelQuotient_j_of_transcendental` (its char-0 input `..._of_charZero` is proved).

**Triviality.** `nmat_rel` is the relation of §143 read through root multiplicities, a different object from the network; `EntryMult` is the one link between them and is stated, not assumed proved.

## 147. A Collatz loop is a modification of `ℤ²`; a cycle is a balanced one, 2026-12-28

Tom: "Build it. Eigenlines of H span index G/gcd(G,S) in ℤ²; legs are the failing gap primes". `Vendor/Whole/Dec27/Collatz/
EigenLattice.lean`, 20 theorems with `#print axioms` (`Axioms/EigenLattice.lean`), standard axioms.

**What was there.** `RH.AbsoluteShtuka.LegModification` (Dec 14): two subgroups `L`, `L'` of a lattice, `down = [L : L ⊓ L']`,
`up = [L' : L ⊓ L']`, legs containing their primes, `degChange = log up − log down` a sum of local terms over the legs
(`degChange_eq_sum`), and the degree condition `Balanced` (`balanced_iff`, `balanced_iff_degChange`). The Frey curve of
`A + B = C` is a modification that is never balanced (`freyMod`, `freyMod_not_balanced`). §142: the holonomy
`H = (3^m S; 0 2^k)`, a cycle exactly when `H` is conjugate to its diagonal over `ℤ` (`cycle_iff_holo_lens`).

**The eigenlattice.** For `(a S; 0 b)`, `a ≠ b`, the eigen-sublattices of `ℤ²` (`eigenSub`, `mem_eigenSub_iff`) are `ℤ × 0` for
`a` and the multiples of `(S, b − a)/gcd(b − a, S)` for `b`; their sum is `{v : d ∣ v₁}`, `d = (b − a)/gcd(b − a, S)`
(**`mem_eigenLattice_iff`**), of index `|d|` in `ℤ²` (**`index_eigenLattice`**, as the kernel of `v ↦ v₁ mod |d|`).

**The modification.** `eigenMod`: `L` the eigenlattice, `L' = ℤ²`, legs the primes of `|d|`; `down = 1`, `up = |d|`.
**`eigenMod_balanced_iff`**: balanced exactly when `b − a ∣ S`. **`mem_legs_iff`**: `p` is a leg exactly when
`p^{v_p(b − a)} ∤ S`.

**The loop.** `loopMod ε K` for the holonomy of a pattern, `a = 3^m`, `b = 2^K`; its lattice is the sums of eigenvectors of the
holonomy (`mem_loopMod_L`). **`cycle_iff_balanced`**, **`cycle_iff_degChange`**: a pattern with `3^m < 2^K` carries a
whole-number cycle exactly when its modification is balanced, its change of degree `log(G/gcd(G, S))` zero.
**`mem_loop_legs_iff`**: the legs are the primes of the gap at which the cycle test fails, `p^{v_p(G)} ∤ S`
(`loop_legs_subset`: primes of the gap).

**What it teaches.** The tree's two modifications of the same triple `3^m + G = 2^K` sit side by side. The Frey modification of
the triple, rank one, index `16 (3^m G 2^K)²`, is never balanced: its degree is controlled by abc from above. The loop's
modification, rank two, index `G/gcd(G, S)`, is balanced exactly on cycles; its legs are where the order of the steps fails the
cycle test, and its change of degree is a sum of local terms over them. A second cycle would be a balanced loop modification at a
gap whose primes abc makes many. Checked at stdout over 20000 random patterns: the legs are the failing primes in every case,
and the balanced contracting patterns are exactly the loops at 0, 1 and 2.

**Triviality.** Eigenvectors of a triangular `2 × 2` matrix and an index as a kernel; balanced is `G ∣ S`, which is
`pattern_cycle_iff`. What is new is the object: the cycle condition as the degree condition of a lattice modification of the
tree's kind, with the failing primes as its legs. **Not here:** a bound forcing the change of degree to be nonzero.

## 148. The curvature takes a fixed bite out of the coupling at every unfolding, and light has none, 2026-12-28

Tom: "how many inflation unfolds its done"; "opens up the curvature gap"; "prove the mass gap". `Vendor/Whole/Dec28/CurvatureBite/{Arc, Sideways, Spread, Bite, Flat}.lean`, `RH.CurvatureBite`, 43 theorems with `#print axioms`, standard axioms. **The mass gap at weak coupling is not proved.**

**What was there.** The Migdal–Kadanoff step on SU(2) plaquette weights and that it reaches the region of the gap from every coupling (`BlockFlow`, `BlockGap`), with a count exponential in `β` (`blockSteps_le_exp`): the gain of a gluing was `e^{−2π²K}`. The laboratory's count `4β − 1`. ym_gap's `HeatDescent`: a count of about `4.5β` for the flow projected to heat kernels, from a gain that is a hypothesis there. The drop `C(1 − b⁻²)/24` by hand (`BlockedLength`), named as curvature, "not proved in Lean".

**The statements**, for the flow with no projection and no hypothesis. `Peak K ω`: `log ω` curves down at most like `−K θ²`.
- **`four_point`**: the two diagonals of a parallelogram on the three-sphere, `ρ₊² + ρ₋² ≤ 2ρ² + 2s² − (2/3)|v × v'|²`; `arc_convex`: `arccos² x − x²/3` is convex.
- **`sideways`**: a weight with `Peak K` pays `(K/3)|v_g × v_h|²` less for a move that does not commute with where it is. `cross_commute`: nothing less if it commutes.
- **`spread`**: the link shared by two glued plaquettes is off every axis by at least the size `1/K` on the average.
- **`peak_bite`**: so a gluing sends `K` to at most `K/2 − min K 1/240`, and **`peak_step`** a full step sends `K` to at most `K − min K 1/160`.
- **`steps_linear`**: from Wilson's weight at `β` at most `⌈160β⌉ + 800` steps reach the region; `gap_after`: there the unfolded theory has a gap, the same for every volume.
- **`light_stays`**: on the line, light's angle not wound up, the same step gives back the coupling exactly. `bite_or_not`: the two side by side.

**What it teaches.** The size of a sideways fluctuation is `1/K` and what it saves is `K` times that, so the coupling cancels and the bite is a number. That is the running in the unfolded theory, proved at every scale from any coupling down, and it is curvature: with commuting turns it is zero. It passes the test of light, and it is no longer a count that grows like an exponential.

**What is still open.** The step is exact in two dimensions and an approximation on `ℤ⁴`. On the true lattice the same argument (shift the fine links with the coarse one, Cauchy–Schwarz) gives the bite and also a cost: carried round a plaquette the turn does not close, by an amount of the size of the field, and at each step that costs a number too. The two numbers are the defect and the screening. That the bite is the larger one at every scale is not proved; it is `OneStepAbove` in another form, with states without flux still to be bounded. The bite here is `1/160` where the true one is about `1/4`, which is too small to win that comparison as it stands.

**Triviality.** `peak_glue` is the tree's `peak_conv` with another lower bound for the gain. New are the bound (`sideways`, `spread`), that it does not depend on the coupling, and light's case.

## 149. Kneser steps are balanced at index `p`; a loop's modification is balanced only when it is trivial, 2026-12-28

Tom: "strong force and weak force", then "don't. ilink the forces to primes", then "Put it in Lean. Kneser steps balanced at
index p, loop modification balanced only when trivial". `Vendor/Whole/Dec27/Collatz/KneserLoop.lean`, 9 theorems with `#print
axioms` (`Axioms/KneserLoop.lean`), standard axioms.

**The reading that led here.** On their own objects: the strong force in the tree is lattice Yang–Mills, read through Wilson
loops, traces of holonomies (`RH.PrimeOrbits.steps_loop`, `RH.ClosedLine.Tension`, `ColourClimb/StringAllN`); the trace of a
Collatz holonomy sees only the counts (`holo_trace_eq_of_count`, §142). The exchange coupling the record compares with the weak
mixing angle (`RH.ExchangeCoupling`) runs on Kneser steps between the classes of the rank-16 genus, and Kneser steps are lattice
modifications (`RH.AbsoluteShtuka.KneserData.kneser_shtuka`), the kind the loop's eigenlattice modification is (§147). No force
is paired with a prime.

**The theorem.** `ModTrivial E`: `L = L'`. A trivial modification is balanced (`balanced_of_trivial`). **`kneser_balanced_nontrivial`**:
Kneser's step at `p` has `down = up = p`, is balanced, and is not trivial (from `kneser_shtuka`, with `p ≠ 1`); the tree has such
steps for `D₄` at every odd prime (`RH.HurwitzShtuka.d4Kneser`) and on the rungs `8(k + 1)` (`RH.GlobalShtuka.rungStep`).
**`loopMod_balanced_iff_trivial`**: a loop's modification is balanced exactly when it is trivial, its eigenlattice all of `ℤ²`;
its step down is always 1 (`loopMod_down`), so it never has a Kneser step's indices (`loopMod_down_ne_kneser`).
**`cycle_iff_trivial`**: a pattern with `3^m < 2^K` carries a whole-number cycle exactly when its modification is trivial.
**`kneser_vs_loop`**: both, side by side.

**What it teaches.** Both are modifications, and both can meet the degree condition, in opposite ways. A Kneser step balances by
going down by `p` and up by `p`: it changes the lattice and keeps the degree. A loop's modification cannot go down, its eigenlattice
being inside `ℤ²`, so it can balance only by not going up: by changing nothing. A cycle is a loop whose modification is the identity;
every other loop changes the lattice at its failing primes and pays `log(G/gcd(G, S))` in degree.

**Triviality.** The Kneser half is `kneser_shtuka` by name plus `p ≠ 1`; the loop half is `index = 1 ↔ subgroup = ⊤` on
`index_eigenLattice`. What is new is the comparison as one theorem. **Not here:** a loop modification as a composite of Kneser
steps, or a bound on its change of degree.

## 150. The bite is a quarter: the unfolding's count is `4β`, 2026-12-28

Tom: "prove the mass gap"; "opens up the curvature gap". `Vendor/Whole/Dec28/CurvatureBite/{SharpSpread, SharpStep}.lean`, `RH.CurvatureBite`, 41 theorems with `#print axioms`, standard axioms; 84 in the folder. **The mass gap at weak coupling is not proved.**

**What was there.** §148: a Migdal–Kadanoff step sends `K` to at most `K − min K 1/160`, and `160β + 801` steps reach the region of the gap. The laboratory's count is `4β − 1`. ym_gap's `HeatDescent` has the same quarter as an input (its `κ = 1/8` in `c = 2/β`), read off in the laboratory, for the flow projected on heat kernels.

**The statements**, no projection, no hypothesis, every weight with `Peak K`:
- **`least_spread`**: `∫ glued ≤ (K + 4) ∫ aside · glued`. With `z = c₀ + ic₁`, `w = c₂ + ic₃` a small turn changes `w z̄` by the real number `1 − 2 aside` whatever the turn is (`lean2_turn`, `lean3_turn`), and what moves cannot have a small spread (`trade`, `sq_le_of_trade`). This is the bound of Cramér and Rao on the three-sphere; it was not in the tree.
- **`least_cross`**: the same against any fixed turn. `other_side`: both glued plaquettes see the shared link alike, so both save.
- **`peak_of_small`**: a bound on the curving of `log ω` for small turns holds for all turns.
- **`peak_glue_sharp`**: a gluing sends `K` to `K/2 − K/(6(K + 4))`. **`peak_step_sharp`**: a step sends `K` to `K − K/(4(K + 2))`.
- **`fall_drop`**: `4K + 8 log K` falls by at least `1` at every step. **`steps_sharp`**: from Wilson's weight at `β ≥ 1` at most `4β + 8 log β + 36` steps reach the region; `gap_after_sharp`.

By hand, not in Lean: the heat kernel on the three-sphere has the bite `1/6` at a gluing and `1/4` at a step at weak coupling, so the leading constants cannot be improved.

**What it teaches.** The least a link can wander is fixed by how sharply its weight is peaked, and by nothing else. So the running of the unfolded theory follows from an upper bound on the coupling alone; no control of the fluctuations from above is used. That is why it holds at every coupling and not only at weak coupling.

**What is still open.** On the true lattice the cost beside the bite, the screening, is the opposite kind of statement: it asks for the fluctuations to be bounded from above. By one loop, on paper, the true lattice loses `0.2575` a doubling, `0.2809` from the defect and `0.0234 = 1/43` given back by the screening. The bite of §148 was smaller than the screening; this one is ten times larger. No theorem here bounds the screening on the true lattice, and the states without flux are still to be bounded.

**Triviality.** `peak_step_sharp` at `K = 0` says nothing. The count is an upper bound; that the flow needs as many steps is not proved.

## 151. The staircase of 2 and 3 goes on forever; at 5 it is periodic level by level, 2026-12-28

Tom: "so the 2 and 3 can go on forever the 5 makes it qausicrystal perodic", then "Put it in Lean. 5-levels as nested ℤ² lattices
of index 4·5^(e−1), slope line meets ℤ² only at 0". `Vendor/Whole/Dec27/Collatz/FiveLevels.lean`, 12 theorems with `#print axioms`
(`Axioms/FiveLevels.lean`), standard axioms.

**What was there.** `RH.IcosianTower.two_order` (2 has order `4·5ⁿ` mod `5^{n+1}`), `three_is_two_pow`, `five_pow_dvd_gap_iff`,
`tower_levels` (`a_e = 3, 7, 7, 107, 607`), `RH.TwoLogs.two_pow_ne_three_pow'`, `logForm` (`CycleLog`); the explainer's
quasicrystal recipe (§48, "Folding it into gold", on `E8Fold`): a line of irrational slope across a grid, the grid points near it.

**The levels.** `lev N` (`N` prime to 6) is the subgroup of `ℤ²` of the `(K, m)` with `2^K = 3^m` among the units mod `N`, negative
exponents allowed; for `K, m ≥ 0` it is `N ∣ 2^K − 3^m` (`mem_lev_nat_iff`). `M ∣ N` gives `lev N ≤ lev M` (**`lev_mono`**, by
reduction mod `M`). The 5-levels `fiveLevel e` are nested (**`fiveLevel_succ_le`**), the level `n + 1` is the kernel of
`(K, m) ↦ K − a m mod 4·5ⁿ` and has index `4·5ⁿ` (**`index_fiveLevel`**), and they meet only at `0` (**`fiveLevels_inter`**: a
point on every level has `2^{K⁺} 3^{m⁻} ≡ 2^{K⁻} 3^{m⁺}` mod every power of 5, hence equal, hence `K = m = 0` by
`two_three_inj`).

**The slope line.** **`slope_line`**: `K log 2 = m log 3` on `ℤ²` only at `0`; `logForm_eq_zero_iff`: the heat of the staircase
vanishes only at the origin.

**What it teaches.** The real place and the place 5 read the same grid of patterns `(K, m)` in opposite ways. At the real place
the staircase is the grid points near a line through the origin that meets the grid nowhere else: it never closes and never
repeats (the near-cycles are the convergents of `[1; 1, 1, 2, 2, 3, 1, 5, 2, 23, …]`: `(8, 5)`, `(19, 12)`, `(65, 41)`, `(84, 53)`,
`(485, 306)`, `(1054, 665)`). At 5 the grid is a nested stack of lattices of index `4, 20, 100, 500, …`, each periodic, shrinking to
the origin: periodic at every level and at no limit. The two are independent: none of those near-cycles has 5 in its gap. The
slope is `log 3/log 2`, not golden; the 5 enters as the first prime a gap can have, through the tower the tree's icosian tower is.
Checked at stdout: the share of a period block on the level is `1/4`, `1/20`, `1/100` at `e = 1, 2, 3`.

**Triviality.** `lev` is a kernel; nesting is reduction; the index is a kernel of a map onto `ℤ/4·5ⁿ` through `two_order`; the
intersection and the slope line are unique factorisation of `2^a 3^b`. **Not here:** how the near-line points distribute over the
levels, or the other primes of the gap.

## 152. The trace of Frobenius is the point count, and Banach's fixed points at both kinds of prime, 2026-12-28

Tom: "Prove #Fix(π) = d(1 − π) so t = a_p holds with no hypothesis", "fixed point you should use the banach", "what about he filblriation and hodge those are related no?". `Vendor/Whole/Dec28/FrobeniusCount/{FixedPoints, Joins, UnitRoot}.lean`, `RH.FrobeniusCount`, 25 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`. Note 7 §9; `docs/notes/check/EveryStateACurve.lean` prints 76 headline theorems, all standard.

**Found and used.**
- P2M's `card_ker_eq_max_natDegree` (FLT fetch, vendored): an endomorphism with `x`-coordinate `g/h`, `g'h − gh' ≠ 0`, has `#ker = max(deg g, deg h)`. Its separability is used only to make the roots of `g − a h` distinct; the counting half is reused for an upper bound.
- FLT's `DualExist.XRep` (coprime `u, v`, `deg v < deg u`, `x(φP) v(x) = u(x)` off finitely many `x`), `deg_eq`, `exists_xRep`, `d_para`.
- `WeilPos.frobenius_charPoly`, `frobeniusTrace_sq_le`; `RH.FreyStitch.natCard_fixed_frobeniusPoint`, `spin_circle` (P2M's Hasse, at `m = 2`), `hasse_bound`, `frobeniusTrace_eq_traceOfFrobenius`, `freyAB_galoisTrace_eq_apOfModel`.
- FLT's `TateCurve.exists_tateParameter_of_isElliptic`: the Tate parameter as the Banach fixed point of `jInversionStep`.

Searched: Banach in the tree (`ContractingWith` in FLT's Tate parameter and grh-compact), the Hodge filtration (AxiomMath's `DeRham/HodgeFiltration`, grh-compact's `PadicHodge/WachKisin/HodgeFrame`, AlpogeRow0b's crystalline periods), and Newton and Hodge polygons (none formalized).

**`t = a_p`** (`FixedPoints.lean`). The proof never shows that `1 − π` is separable.
- `card_ker_le_of_xRep`: an `XRep` endomorphism has a finite kernel with at most `deg u = d` points.
- `card_ker_mul_le`: `#ker(f g) ≤ #ker f · #ker g`.
- `natCard_fixed_frobeniusPoint_sq`: `#Fix(π²) = #W(𝔽_{p²})`. A field of `p²` elements embeds in `k`, and its image is the set of roots of `X^{p²} − X`.
- Then `p + 1 − a = #ker(1 − π) ≤ d(1 − π) = p + 1 − t` and `(p + 1)² − a² = #ker(1 − π²) ≤ #ker(1 + π) #ker(1 − π) ≤ (p + 1 + t)(p + 1 − a)`, so **`frobeniusTrace_eq_traceOfFrobenius`**: `t = a`. **`card_fixed_eq_deg`**: `#Fix(π) = d(1 − π)`, the input of `LAdicTrace`, proved.
- Consequences: `galoisTrace_eq_traceOfFrobenius` (the Galois trace on `E[n]` is `a_p`), `freyAB_galoisTrace_eq_apOfModel'` (for the Frey curve, no input), `hasse_fixed`; `frobenius_charPoly_ap` (`π² − a_p π + p = 0` on `W(k)`), `frobenius_quadratic_tate_ap` (the same on `T_ℓ`), `galois_companion_ap` (the companion basis on `E[ℓ]` with `a_p`).

**Banach** (`UnitRoot.lean`).
- **`unit_root`**: for `p ∤ a`, `x ↦ a − p/x` contracts the unit sphere of `ℚ_p` by `1/p`. Its fixed point is the unique root of `X² − aX + p` of norm `1`, and the other root has norm `1/p`.
- **`ordinary_iff_unit_root`**: a unit root exists exactly when `p ∤ a`. `supersingular_slope`: at `a = 0` both roots have `‖x‖² = 1/p`.
- `curve_unit_root`, `galois_unit_root`: for an ordinary curve over `𝔽_p`, with `a_p` and with the Galois trace.
- `frey_norm_j`: at an odd prime of `ABC` (coprime `A, B`), `|j(E_{A,B})|_p > 1`, since `c₄ = 16(A² + AB + B²)` is a unit and `p ∣ Δ`. **`frey_tateParameter`**: so the Frey curve has a Tate parameter, the Banach fixed point of FLT's `jInversionStep`.

**What it teaches.**
- The two traces of Frobenius are one number. The degree trace is the trace of the Galois Frobenius on every `E[n]`, the point-count trace is Hasse's `a_p`. The count needs no separability. An upper bound on kernels at `1 − π` and at `1 + π`, together with the counts over `𝔽_p` and `𝔽_{p²}`, squeezes `t` to `a`.
- The Hodge filtration enters through the slopes. Frobenius's Newton slopes are `0, 1`, the Hodge numbers of `H¹`, exactly at the ordinary curves, and the slope-`0` root is a Banach fixed point.
- The Frey curve carries a Banach fixed point at both kinds of prime: the unit root at the ordinary corners, the Tate parameter at the primes of `rad(ABC)`.

**Triviality.**
- `frobeniusTrace_eq_traceOfFrobenius` equates two independently defined integers: FLT's `x`-degree of `1 + π`, and the point count of `W(𝔽_p)`.
- `unit_root` and `frey_tateParameter` have satisfiable hypotheses: `a = 1`; `A = 1, B = 2, p = 3`.
- `hasse_fixed` is not independent of P2M: the proof of `t = a` uses P2M's count over `𝔽_{p²}`.

**Not here.**
- A Newton polygon, crystalline cohomology or Mazur's theorem in Lean. The identification of slopes with Hodge numbers is the reading.
- AxiomMath's de Rham Hodge filtration (`Ports/AxiomWeil`) joined to the model's `Hpq`.
- Which complex root `π` the unit root corresponds to: that needs an embedding of `ℚ(π)` in `ℚ̄_p`.

## 153. The gluons' defect on the cell of `Gr(2, 4)`, glued, and the box's defect: copies that do not agree, 2026-12-28

Tom: "I don't think you're going to figure this our until you start mapping defects in the amplitudhedron grassmanian"; "strong coupling should happened when two maases are close to tetoher and are exncahnge colour charge"; "you can glue it in 4d and also defects as well maybe you are lost here buddy". `Vendor/Whole/Dec28/CellDefect/{Cell, Running, Glue, Shared}.lean`, `RH.CellDefect`, 68 theorems with `#print axioms`, standard axioms. **The mass gap at weak coupling is not proved.**

**What was there.** The Plücker relation for maximal minors (`plucker_three_term`) and the positive part (`PositiveGeometry.TNN`); OpenAI's running with the slope `11C/(24π²)`; the gap from one box with `boxDefect < 1/80`; ym_gap's `OneLoopShells`, which names the `4 − 1/3` of `11/3` as physics and does not compute it. No file joined them.

**The statements.** Two charges and the pair they exchange are the four columns of a point of `Gr(2, 4)`.
- **`all_eq`**, `place_mem`, `place_onto`: `Δ₀₂Δ₁₃ = Δ₀₁Δ₂₃ + Δ₀₃Δ₁₂`, so on the positive part `x = Δ₀₁Δ₂₃/Δ₀₂Δ₁₃` runs over all of `(0, 1)`.
- `content_full`: with four fermions and six scalars beside the two gluons the sum over the states going round is `(x + (1 − x))⁴ = 1`, the fourth power of that relation. This is the amplituhedron's theory.
- **`defect_on_cell`**, **`defect_pos`**, **`defect_zero_iff`**: the gluons alone fall short by a polynomial in the minors that is positive on the positive part and zero exactly on its boundary.
- **`density_glue`**, **`defect_wins`**: against `dx/(x(1 − x))` it is `4 − 2x(1 − x)`. The `4` is the defect, `2x(1 − x)` the screening; at every point the first is at least eight times the second.
- **`cell_running`**: the integral is `11/3 − 2f/3 − s/6` for `f` fermions and `s` scalars in the adjoint. `glue_parts`: `4` and `1/3`.
- **`flat_iff`**: zero at every point only for four and six. `balanced_not_flat`: five and two have the integral zero and not the density. **`susy_flat`**: with 1, 2, 4 supersymmetries it is `3`, `2`, `0`, constant.
- `spin_rule`: spin `(N − 1)/2` gives `±((N − 1)² − 1/3)`.
- **`slope_from_cell`**: `11C/(24π²) = (C/8π²)` times the integral. **`bite_between`**: the unfolding's bite `1/4` lies below one doubling of SU(2)'s running and above ten times the screening's part.

**Glued.** `a i` is the weight of a way of exchanging, on one cell or on any number of them.
- **`four_words`**: `(∑ a)⁴ − ∑ a⁴` is the sum over the words of four letters that are not one letter four times. The amplituhedron's theory is four independent copies, the gluons are the copies that agree, and the defect is the rest. `fourteen`: eight fermions and six scalars on one cell. `disagree_pos`: positive as soon as two ways are open, for any gluing.
- **`agree_glue`**, **`cells_agree`**, **`cells_lose`**: cells whose ways are free of each other multiply, `∏ (x⁴ + (1 − x)⁴) ≤ exp(−(7/2) ∑ x(1 − x))`. `in_four_dims`: on the `6L⁴` faces of the lattice in four dimensions, `exp(−21 m(1 − m) L⁴)`.
- **`code_lose`**, **`shared_in_four_dims`**: cells that share what they exchange. On the faces of the 4D lattice it has to close up at every link, which is the tree's code `faceCode`. Four copies still agree with a chance of at most `exp(−(7/4)(m(1 − m))⁶ L⁴)`: one defect for each cube that can be turned over by itself, and `L⁴/2` of them have no face in common (`even_apart`, `card_even`).
- **`box_copies`**: `boxDefect`, the number the tree's gap criterion is about, is the chance that two copies of the box do not agree, and `boxFour` that four do not. **`box_two_four`**: `d(2 − d) ≤ boxFour ≤ 2d − d²/2`. **`uniformGap_of_four`**: `boxFour < 159/6400` at one box gives the gap.

**What it teaches.** The gluons' defect on the amplituhedron's cell and the defect of the box in the gap criterion are one function of the weights, the chance that copies do not agree. The amplituhedron is the theory where the copies are independent, so nothing is lost. On the cell the gluons' copies disagree at every place, at least eight to one over the screening, and gluing adds the defects up. The gap is the other end: a box so large that the copies agree. Positivity of the Grassmannian is what gives the defect one sign.

**Physics, not Lean.** That the sum over the states going round a cut is `(∑ a)⁴` for the amplituhedron's theory and `∑ a⁴` for gluons (Bern, Carrasco, Ita, Johansson, Roiban, 2009, from memory, not reread), and that the integral over the cell is the coefficient of the running.

**What is still open.** The weights of the cell and of the box are not derived from each other: that is the way from one end to the other, `SmallBox` at weak coupling. The weights on the faces are free numbers here, one for each face, and the signs are `±1`; SU(2)'s are not of that form.

**Triviality.** The identities are the binomial theorem. `screening_share` is a change of variable. `slope_from_cell` is an equality of numbers: the slope in OpenAI's files is a definition, and its derivation there does not go through this cell. `box_two_four` is the tree's `hasSum_sq_le` and `hasSum_four_le` read for the ratio.

## 154. The supersingular network's entry is a root multiplicity, and Serre's law for the networks, 2026-12-28

Tom: "Prove EntryMult". `Vendor/Whole/Dec27/PastExtremal/EntryMult.lean`, `RH.PastExtremal.EntryMult`, 3 theorems with `#print axioms`, standard axioms. From the FLT body: `Place.ord_norm_eq_sum_fiberOver_of_isSeparable`, `Place.ord_norm_sub_eq_ord_eval`, `finiteAlong_heckeAlphaC`, `separableAlong_heckeAlphaC_heckeBetaC`, `inertiaDegAlong_heckeAlphaC_eq_one`, `finrankAlong_heckeAlphaC_residueField_eq_add_one`, `Place.ord_restrictAlong`, `eq_charLGeomPlaceOfPoint_of_ord_pos` with `placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth` (the dual-pair proof's dictionary, copied), `StandardAnnulus.ord_placeOfPoint_X_sub_C`, `ord_placeOfPoint_C`, `Place.ord_congrRingEquiv`, `swapBivar_eq_of_evalSymm` with `evalSymm_of_prime`, `eval_jqNModC_mul_eq_zero`.

- **`entry_eq_rootMult`**: at a prime level `p` over a valuation ring of `ℚ̄` and a prime `ℓ ≠ p`, `ssHeckeMatrixC (y, x)` is the multiplicity of `j(y)` as a root of `Φ_ℓ(j(x), Y)`. Along `α : κ(j) ⊂ κ(j, j_ℓ)`: `ord_W(j_ℓ − j(x)) = e_β(W)` if `W` lies over `x` by `β` and `0` otherwise (`jl_mem`: `j_ℓ` is integral over `j`; `eq_iff_of_ord_pos`); the norm formula sums the fibre over `y` to `ord_y N(j_ℓ − j(x))`; the roof is generated by `j_ℓ` (`top_le_adjoin`) and of degree `ℓ + 1`, so the minimal polynomial is `Φ_ℓ(j, T)` (`phi_roof`) and `ord_y N(j_ℓ − j(x)) = ord_y Φ_ℓ(j, j(x))`; by symmetry (`phi_symm`) and `ord_aeval` (`ord` of a polynomial in `j` at a supersingular place is its root multiplicity, through `ord_point_poly` on the line) that is `mult_{j(y)} Φ_ℓ(j(x), Y)`.
- **`cycDiag_at`**: the Hecke relation's diagonal at the residue fields, from `entry_eq_rootMult` and `HeckeMatrix.nmat_eq_cycMat`.
- **`serreMoments_supersingular`**: for every prime `ℓ`, `SerreMoments ℓ` for the Ramanujan networks of `ramanujan_every_level` at the levels `p_j`. No hypothesis.

**What it teaches.** Serre's equidistribution theorem for the supersingular networks is now a theorem of the tree, from the FLT body, the Hecke relation over `ℤ` (§143) and its reading mod `p` (§146). The network's entry and the modular polynomial's root multiplicity are one number, the order at `y` of one norm.

**What it gives with §128.** `NetworkDense ℓ` (`networkDense_of_serre`), so `rp_iff_of_serre` holds with no hypothesis; as §128 says, that equivalence restates `RamanujanPetersson` (with dense network values the closure is the band). The content is `serreMoments_supersingular` itself.

**Triviality.** `entry_eq_rootMult` equates two numbers defined differently (a sum over places of the roof weighted by ramification, and a root multiplicity of an integer polynomial in characteristic `p`). `serreMoments_supersingular` is about the spectra of the actual networks, normalized by their size.

## 155. An orbit drops exactly when a prefix contracts and the start lies above its loop point, 2026-12-28

Tom: "Put it in Lean. Prove orbit drops iff the prefix contracts and n exceeds its loop point". `Vendor/Whole/Dec27/Collatz/
LoopPoint.lean`, 9 theorems with `#print axioms` (`Axioms/LoopPoint.lean`), standard axioms.

**What was there.** `orbit_affine` (`2^k T^k(n) = 3^m n + S`), the loops of fractions of the patterns (`pat_loop`), `Drops`,
`collatz_iff_drops`, `least_not_drops`, `density_not_drops` (§138), `two_pow_ne_three_pow'`.

**The loop point.** `loopPt n k = S/(2^k − 3^m)`, the loop of fractions of the word of the first `k` steps of `n`.
**`loop_identity`**: `S − (2^k − 3^m) n = 2^k (T^k(n) − n)`. At the real place (**`orbit_sub_loopPt`**):
`T^k(n) − x = (3^m/2^k)(n − x)`, the `k` steps contract towards `x` when the prefix contracts and push away when it expands. At 2
(`two_pow_dvd_loop`): `2^k ∣ S − (2^k − 3^m) n`, so `x ≡ n` mod `2^k` in `ℤ_(2)`, the 2-adic reading of the same identity.

**The criterion.** **`drops_iff_loop`**: `T^k(n) < n` exactly when `3^m < 2^k` and `x < n`. **`cycle_iff_loopPt`**: for `k ≥ 1`,
`T^k(n) = n` exactly when `x = n`. **`collatz_iff_loop`**: the conjecture is that every `n ≥ 2` lies above the loop point of some
contracting prefix of its own orbit. **`not_drops_iff`**, **`least_below_loops`**: the least element of an orbit that never reaches
1, a second cycle's or an escaping orbit's, is at most the loop point of every contracting prefix of its orbit.

**What it teaches.** Both halves of the conjecture are one inequality between a number and the loop point of its own word. Whether
a prefix contracts is the counts (`3^m < 2^k`, the abelian part, where the density result lives); where its loop point sits is the
order (`S`, the corner of the holonomy, where the cycle test lives). A cycle is a number on its loop point; every other failure is a
number that stays at or below the loop point of each contracting prefix of its orbit. Checked at stdout on 20000 random `(n, k)`
with `n ≤ 10⁶`, `k ≤ 40`: the criterion and the orbit agree in every case.

**Triviality.** `loop_identity` is `orbit_affine` rearranged; the criterion is the sign of `2^k (T^k(n) − n)` and division by
`2^k − 3^m`. What is new is the reduction stated on the loop point. **Not here:** a bound placing every `n ≥ 2` above some loop point.

## 156. Frobenius is divisible by `p` on `F¹`: the Hodge filtration joined to the slopes, 2026-12-28

Tom: "Join F¹ to the slopes", "Prove Frobenius is divisible by p on F¹ = span(dz) via the slope-1 embedding". `Vendor/Whole/Dec28/FrobeniusCount/HodgeSlope.lean`, `RH.FrobeniusCount`, 28 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`. Note 7 §9; `docs/notes/check/EveryStateACurve.lean` prints 83 headline theorems, all standard.

**Found and used.** Mathlib's `QuadraticAlgebra.lift` and `algHom_ext`; `RH.LucasDiophantine.omega_root`; `HodgeRing.frob`, `e`, `eb`, `Fr_Hpq`; `HodgeRoot.band_iff_holeShape_root`, `holeShape_add_conj`, `holeShape_mul_conj`; the Banach unit root `unit_root` (§152).

**The universal `F¹`.** The companion Frobenius works over any ring (`frobR`, equal to the model's `frob` over `ℂ`, `frob_eq_frobR`), and `(λ − a)α + β` is an eigenvector with eigenvalue `λ` for every root `λ` (`frobR_eR`). Over `ℤ[ω] = QuadraticAlgebra ℤ (−p) a` this gives the `ω`-eigenline and the `ω̄`-eigenline (`universal_F1`, `universal_gr0`). Base change carries them along any ring map (`map_eR`).

**The two embeddings.**
- `ψC : ω ↦ π`, the only embedding with `Im ψ ω > 0` (`hodge_unique`). It sends the `ω`-line to `dz` and the `ω̄`-line to `dz̄`: `F¹ = H^{1,0}` (`complex_F1`).
- `ψp : ω ↦ w = p/u`, the only embedding into `ℚ_p` with `‖ψ ω‖ < 1` (`slope_one_unique`).

**The theorems.**
- **`frobenius_F1_divisible`**: `ψp` sends `F¹` to the `w`-eigenline, and there Frobenius is `p · u⁻¹` with `‖u⁻¹‖ = 1`.
- `frobenius_gr0_unit`: on the conjugate line it is the unit `u`.
- **`frobenius_Hpq_slope`**: on `H^{s,t}` of the corner Frobenius acts by `ψC(ω^s ω̄^t)`, and `‖ψp(ω^s ω̄^t)‖ = p^{−s}`. So on `F^i` it is divisible by `p^i`.

**What it teaches.** One ring element `ω` carries both structures. Read in `ℂ` through `Im > 0`, its eigenline is the Hodge `(1,0)` line. Read in `ℚ_p` through `‖·‖ < 1`, it is the line where Frobenius is `p` times a unit. At an ordinary prime the Hodge filtration is the slope filtration: Mazur's theorem in the model, with the Newton polygon equal to the Hodge polygon.

**Triviality.** Given the two embeddings, the eigenline statements are short. The content is that both embeddings exist and are unique: the complex one by the band, the slope-1 one by Banach's fixed point. Then each eigenvalue has its exact `p`-adic size: `p · unit` on `F¹`, a unit on `F⁰/F¹`, and `p^s` on `H^{s,t}`.

**Not here.** That `ψC` and `ψp` correspond under an isomorphism `ℂ ≅ ℚ̄_p` for the canonical lift, so that the geometric `H^{1,0}` is the slope-1 line. This is Mazur's comparison, proved through crystalline cohomology, which is not in the tree. In the model the pairing is the statement that both embeddings act on the same universal line.

## 157. Serre's law for the supersingular networks, wired: traces, closed walks, the Ihara zeta, the band, the thesis's continuum limit, 2026-12-28

Tom: "okay that should be big and iwre and discharge a bunch fo stuff", "ihara zeta give walk no". `Vendor/Whole/Dec28/SerreLaw/Joins.lean`, `RH.SerreLaw`, 12 theorems with `#print axioms`, standard axioms. It uses `EntryMult.serreMoments_supersingular` and its pieces (§154), `CyclicTrace.trace_limit_of_loops`, `SerreTrace.sum_heckePow_netEig`, `RH.BrandtLoops.ihPow`, `ihPow_eq_hecke` (Dec18), `RH.GapSurvival.heckeMat`, `CarryOver.networkVals`, `band_of_mem_closure`, `Serre.networkDense_of_serre`, `rp_iff_of_serre`, and the thesis's `YMClosure.YangMillsAtLevel167.RamanujanBand`, `yangMillsIsogenyDegree` and `Theorem_YM2.tree_walks_q2_len6`, `len8`.

- **`traceLimit_supersingular`**: `Tr p_k(T_ℓ)/h → 1` for even `k`, `0` for odd `k`, on the networks of `ramanujan_every_level`: Eichler's trace limit at every prime `ℓ`. The thesis's `EichlerTraceTower` asked a simplified form of this that its own receipt shows false (`BrandtEichlerTrace.lean`, `p = 5`, `N = 19`).
- **`walks_two`**, **`walks_four`**: the closed walks of length 2 and 4 on the network, divided by the class count, tend to `ℓ + 1` and `(ℓ + 1)(2ℓ + 1)`, the counts on the `(ℓ + 1)`-regular tree. **`walks_six_two`**, **`walks_eight_two`**: at `ℓ = 2`, `87` and `543`, the thesis's `tree_walks_q2_len6`, `len8`, which it had from receipt 067's measurements.
- **`iharaCycles_small`**, **`iharaCycles_one`**: the closed cycles of the network's Ihara zeta, `N_m = Σᵢ (αᵢ^m + βᵢ^m) + [m even](q − 1)h` (Ihara–Bass; `ihPow`, the power sums of the roots of `x² − λx + q`), satisfy `N_m/h → 0` for every `m ≥ 1`. The networks' normalized Ihara zeta tends to the tree's, which has no cycles.
- **`networkDense_supersingular`**, **`closure_networkVals`**: at every prime the network values are dense in the band, and their closure is the band. **`rp_iff_supersingular`**: `rp_iff_network_limits` with no hypothesis, a restatement of Ramanujan–Petersson, as §128 says.
- **`band_eq_ramanujanBand`**, **`continuumLimit_genuine`**, **`continuumLimit_three`**: the thesis (ch. 15) states Serre 1997 as `ContinuumLimitExists q := ∃ S, S = RamanujanBand q`, true by `rfl`, and `YM_2_1_spectral_convergence` as `√q > 0`. The genuine statement is a theorem: at every prime `q`, `SerreMoments q`, and the closure of the network values is `RamanujanBand q`; at the thesis's `q = 3`.

**What it teaches.** The walk counts, the Ihara zeta and the trace formula are one statement about the supersingular networks: they look locally like the tree. Short cycles are rare, of number bounded by the degree of `Φ_{ℓ^m}(X, X)`, and every normalized count tends to the tree's.

**Not here.** The thesis's two-prime input `ss_fixedPair_limit` (`Tr T_{q^a} T_{r^b}`, `q ≠ r`) needs the Hecke relation at coprime levels, `Res(Φ_q, Φ_{r^b}) = Φ_{q r^b}` (no backtracking); `HeckeCoset.compose` and `resultant_eq` are its pattern. The thesis's RHClose project is not built in this tree, so its statements are compared here, not wired.

## 158. The loop point's denominator is the eigenlattice index; its primes are the legs, 2026-12-28

Tom: "pretty cool huh", "how to prove?". `Vendor/Whole/Dec27/Collatz/LoopDen.lean`, 7 theorems with `#print axioms`
(`Axioms/LoopDen.lean`), standard axioms.

**What was there.** The loop point and the drop criterion (§155); the eigenlattice index `|G|/gcd(G, S)`, the loop's modification
and its legs (§147, §149); Mathlib's `Rat.den_divInt`, `Rat.divInt_eq_div`.

**The proof.** With `g = gcd(G, S)`, `S = g s`, `G = g d`, `s` and `d` coprime (`eigenD_mul`, `eigenD_coprime`), so `S/G = s/d` in
lowest terms, denominator `|d| = |G|/g` (`den_div_int`, `eigenIndex_eq`). **`patLoopPt_den`**: the loop point's denominator is the
step up of the loop's modification, the eigenlattice index. **`loop_legs_eq_den`**: the legs, the primes of the gap where the cycle
test fails, are the primes of the loop point's denominator. **`cycle_iff_den_one`**: a pattern with `3^m < 2^K` carries a
whole-number cycle exactly when its loop point is a whole number. `loopPt_den`: the same for the word of a natural `n`.

**What it teaches.** The loop point is one rational number read at every place. At the real place its position against `n` decides
whether `n` drops (`drops_iff_loop`); at 2 it is congruent to `n` mod `2^k` (`two_pow_dvd_loop`); at the primes of the gap its
denominator is the lattice modification of the holonomy, and the primes where it is not integral are the legs. A cycle is a loop
point that is a whole number and equals its start.

**Triviality.** `den_divInt` and a gcd match; `cycle_iff_den_one` is `pattern_cycle_iff` through it. What is new is the
identification of the modification's index with the loop point's denominator. **Not here:** any bound on the denominator.

## 159. The Weil conjectures give Alpöge's three root conditions; purity is the Weil conjectures plus one occurrence, 2026-12-28

Tom: "Write the join", "Derive RootsPure, RootsIntegral and RootsIn from WeilConjecturesStatement's A_i; port keeps building";
before it, "do you een rememeber why we are doing this", "don't we have this hlbert polya". `Vendor/Whole/Dec28/WeilRoots/WeilRoots.lean`,
9 theorems with `#print axioms` (`Axioms/WeilRoots.lean`), standard axioms.

**What was there.** The GL_n Riemann hypothesis from purity (§66, `Join.lean`); `isPure_of_frobEig` and the three root
conditions `RootsPure`, `RootsIntegral`, `RootsIn` (§85, `AlpogeBridge.lean`); every GL_n route (§85, §93, §101, §108, §109)
ending on "the Hecke roots pure". The tree's `WeilConjecturesStatement` (four copies, `Vendor/Whole/Nov07`). OpenAI's
`aut_on_algebraic` (a ring endomorphism of `ℂ` agrees on algebraic numbers with an automorphism) and `moments_iff` (power sums
in `E` iff stable under the automorphisms fixing `E`), `BSDSpec/Trace/MixedAt.lean`. Searched first, all of disk, for a
Hilbert–Pólya result giving purity: `SyntheticRR/HilbertPolya`, `GenericHP`, `ArtinHP`, `Dec25/ZetaDirac` build the self-adjoint
operator of the zeros of `ζ` and of Artin `L`-functions from the zeros themselves (self-adjoint for any set of zeros; the line is
the separate step, through OpenAI's `zeros_spec`, which takes RH for Artin `L` as input); none touches Satake parameters.

**The proof.** For `x` in a multiset `Λ` stable under every automorphism of `ℂ`, of algebraic integers of size `√(q^w)`, and
`τ : ℂ →+* ℂ`: `x` is algebraic, so `τ x = σ x` for an automorphism `σ`, and `σ x ∈ Λ.map σ = Λ` has size `√(q^w) = q^{w/2}`
(**`rootsPure_of_stable`**, for every sub-multiset). Integrality is read off (`rootsIntegral_of_le`); stability under every
automorphism is `moments_iff` with `E = ⊥`, rational power sums (`rootsIn_bot_of_stable`). **`weil_roots`**: every `A i` of every
smooth proper geometrically irreducible `X` meets all three. `InCohomology q w B`: `B` sits in the weight-`w` multiset of such a
variety over a field with `q` elements, for every `A` the statement admits; `EqCohomology`: equals it.
**`isPure_of_inCohomology`**: the Weil conjectures, Frobenius roots `InCohomology` at almost every place with power sums in one
number field, `r` continuous with traces in a finite extension of `ℚ_ℓ`, give OpenAI's `IsPure`, so (§66) the Riemann
hypothesis for the completed functions. `isPure_of_eqCohomology`: with the roots the whole of `A w`, `E' = ℚ`.

**What it teaches.** The three root conditions are one property of the Weil conjectures' multisets: Galois-stable sets of
algebraic integers on one circle. Ramanujan for `π` is then a statement of where `π` lives, not of a bound: its Frobenius roots
occur in the cohomology of a variety. For `GL_n` that is `π` in the cohomology of a unitary Shimura variety (Harris–Taylor, Shin,
Caraiani), which is how the literature proves it. The port of AxiomMath/Weil (`Ports/AxiomWeil`, compiling) removes the Weil
hypothesis in every dimension (`RH.WeilDischarge.weilConjectures`, written); the occurrence is the input left.

**Triviality.** `InCohomology` is not free: `B` is fixed by `FrobEig` (the roots of `r`'s Frobenius polynomial), and with the Weil
conjectures some `A` exists, so the clause `∀ A, WeilBody → B ≤ A w` is not vacuous. `RootsIn` for a proper sub-multiset is not
derived: a part of a Galois-stable set need not be stable, so `π`'s coefficient field stays a hypothesis there. **Not here:** the
occurrence; that the Weil multisets are unique (they are, the sizes separating the weights, but it is not needed).


## 160. The Hecke relation at coprime levels, and Serre's law for two primes at once, 2026-12-28

Tom: "Prove it" (the Hecke relation at coprime levels, for the thesis's `T_{q^a} T_{r^b}`). `Vendor/Whole/Dec28/SerreLaw/Coprime.lean`,
`RH.SerreLaw`, 6 theorems with `#print axioms` and 6 lemmas, standard axioms, built under memguard.

**What was there.** `HeckeRelation.resultant_eq`, `fib_resultant`, `roots_fib` (§154 and before); the FLT body's
`ModularPolynomialData.dvd_resultant_of_mul`, `dedekindPsi_mul_of_coprime`, `evalAtJGen_injective`, and
`mem_ssJSet_of_mem_roots_fibrePoly` (prime level only); `HeckeMatrix.nmat_rel`, `sum_roots`, `nmat_eq_cycMat`, `exists_ssPlace`;
`EntryMult.entry_eq_rootMult`; `SquareDiag.diagPoly_map_of_lt`; `TraceBound.ss_evalAt_injOn`; `SupersingularSerre.card_ssPlaces_ge`,
`level`, `vert`. The thesis's `ss_fixedPair_limit` (`RHClose/SupersingularTowerInput.lean`, `sorry`, "EXTERNAL INPUT") and
`BrandtVEdgeTrace.vHeckeMatrix` (`V_q = T_q`, `V_{q^a} = T_{q^a} − T_{q^{a−2}}`).

**The proof.**
- **`resultant_coprime`**: at `X = j(q)`, sent to `K((q))` by `q ↦ q^M`, `Φ_M(j, Z)` splits over its cosets and the resultant's fibre
  is `∏_z Φ_N(z, Y)`, monic of degree `ψ(M)ψ(N)`. `Φ_{MN}` divides it (the FLT body) and has degree `ψ(MN) = ψ(M)ψ(N)`, so the
  quotient is `1`.
- **`ss_roots_pow`**: by induction on `a` through `resultant_eq`, a root of `Φ_{q^{m+2}}(j, Y)` is a root of `Φ_{q^{m+1}}(z, Y)` for a
  root `z` of `Φ_q(j, Z)`, which is supersingular by the FLT body's prime case.
- **`nmat_mul`**: `resultant_coprime` read at `j(x)` and counted by root multiplicity at `j(y)`. The middle sum, over the roots of
  `Φ_M(j(x), Z)`, is a sum over the classes (`sum_roots_of`, from `ss_roots_pow`).
- **`trace_nmat_le`**: a diagonal entry `N_n(x, x)` is at most `ψ(n)`, and it is nonzero only where `j(x)` is a root of `Φ_n(X, X)`,
  which is nonzero mod `p` and keeps its degree.
- **`cycMat_mul_eq`**: the network's step is `N_ℓᵀ` (`entry_eq_rootMult`) and `c_a(N_qᵀ) = N_{q^a}ᵀ` (`nmat_eq_cycMat`), so
  `N_{q^a}ᵀ N_{r^b}ᵀ = (N_{r^b} N_{q^a})ᵀ = N_{q^a r^b}ᵀ`.
- **`pairTrace`**: on the networks at the levels for `qr` (the least prime `≥ j + qr + 5`), the trace is `Tr N_{q^a r^b}`. It is
  bounded independently of the level when `(a, b) ≠ (0, 0)`, while `h → ∞`.

**What it teaches.** Two primes do not interact on the supersingular networks: `c_a(T_q) c_b(T_r)` is one more cyclic operator,
`N_{q^a r^b}`, whose loops are the roots of one fixed polynomial. A walk alternating non-backtracking steps at `q` and at `r` closes
up as rarely as on the product of the two trees, where it closes only when both lengths are `0`. Since `c_a` integrates to
`[a = 0]` against Plancherel, the joint moments tend to those of `μ_q ⊗ μ_r`. The reading, not stated in Lean: the eigenvalues at
`q` and at `r` become independent, each with its own Plancherel law.

**Triviality.** `a = b = 0` is the identity, and `b = 0` is the one-prime cyclic trace. New for `a, b ≥ 1`: the coprime relation
over `ℤ`, the supersingular roots at prime powers, and the product of the two networks' matrices.

**Not here.** The thesis's `vClassError` lives on its `InvolutedHeckeTower` (not built), normalized by `12/(p − 1)` for our `1/h`:
compared, not wired. The same prime twice is Serre's law at one prime. The joint spectral measure, as a measure, is not stated
here; it is proved the same day (§161).

## 161. The joint law at two primes on the supersingular networks, 2026-12-28

Tom: "Prove the joint law". `Vendor/Whole/Dec28/SerreLaw/JointLaw.lean`, `RH.SerreLaw`, 32 theorems and 5 definitions, 6 with
`#print axioms`, standard axioms, built under memguard.

**What was there.** `Coprime.pairTrace`, `cycMat_mul_eq` (§160); `Serre.symStep`, `symStep_isHermitian`, `netEig_mem`, `planch`,
`plancherel_continuous`, `plancherel_nonneg`; `SerreTrace.hPoly`, `hPoly_degree`, `symStep_eq_conj`, and `momentLim_of_hPoly` (the
pattern of `poly_span`); `HeckeAngleLaw.average_heckePow`, `plancherel_mass`; `CarryOver.networkVals_band`;
`RH.FltInputs.ramanujan_every_level`, whose masses `1/w(x)` do not depend on the prime. Mathlib:
`LinearMap.IsSymmetric.directSum_isInternal_of_commute`, `DirectSum.IsInternal.subordinateOrthonormalBasis`,
`iSupIndep.fintypeNeBotOfFiniteDimensional`, `LinearMap.trace_eq_sum_inner`,
`ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints`,
`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`.

**The proof.**
- One diagonal `√(1/w)` symmetrizes both steps, and the steps commute: `cycMat_mul_eq` at `a = b = 1` gives
  `T_q T_r = N_{qr}ᵀ = T_r T_q`.
- **`exists_joint_basis`**: two commuting symmetric matrices have an orthonormal basis of joint eigenvectors (Mathlib's
  decomposition into joint eigenspaces, restricted to the finitely many that are nonzero).
- **`trace_eq_sum_of_eigen`**, **`cycMat_mulVec`**, **`cycMat_conj`**: on that basis `Tr c_a(T_q) c_b(T_r) = Σᵢ c_a(λᵢ) c_b(μᵢ)`,
  so `pairTrace` is the joint moment of `c_a ⊗ c_b`.
- **`planch_cPoly`**: `∫ c_a(2√q t) dμ_q = [a = 0]` (`c_{a+2} = p_{a+2} − p_a` and `average_heckePow`), so the limit `[a = b = 0]`
  is `∫ c_a dμ_q · ∫ c_b dμ_r`. The `c_a` span (`poly_span`), so every pair of polynomials has the product moment (`JointLim`).
- **`abs_eig_le`**: every eigenvalue of a Ramanujan network is at most `q + 1` in size (the vacuum, or in the band), so the
  points lie in a fixed box.
- **`exists_ev_near`**, **`tendsto_of_jointLim`**: Stone–Weierstrass on the box (the polynomials in two variables separate points)
  and the product law's mass `1` (`abs_jointPlanch_le`) carry the moments to every continuous `f`.
- **`jointLaw`**: on the networks at the levels for `qr`, `(1/h) Σᵢ f(λᵢ/2√q, μᵢ/2√r) → ∫∫ f(cos θ, cos φ) μ_q(θ) μ_r(φ)`.

**What it teaches.** Seen from two primes at once, the supersingular classes at level `p` look like the product of the two trees:
the Hecke eigenvalues at `q` and at `r` are asymptotically independent, each with its own Plancherel law. This is Serre's 1997
joint equidistribution (several primes, level growing) for the supersingular networks, from the FLT body's Hecke matrices and the
coprime Hecke relation over `ℤ`.

**Triviality.** The pairs are fixed by the eigen equations on an orthonormal basis, so their multiset is the joint spectrum. The
limit is for every continuous `f`; with `f = 1` it forces the networks to be nonempty. The analytic half (`tendsto_of_jointLim`)
is general. The arithmetic input is `pairTrace`.

**Not here.** More than two primes: the same argument with `directSum_isInternal_of_pairwise_commute`. The same prime twice is
Serre's law at one prime.

## 162. Phases are pure: weight-0 purity from roots of unity for Hecke characters and Artin representations, and the CM case, 2026-12-28

Tom: "I think you're being a little dismissive of the pi stuff", "Write the phase join", "Weight-0 purity from roots of unity for
Artin reps and Hecke characters; CM case after". `Vendor/Whole/Dec28/PhaseJoin/PhaseJoin.lean`, 14 theorems with `#print axioms`
(`Axioms/PhaseJoin.lean`), standard axioms.

**What was there.** The tree's phases: `RH.GeneralSeat.hecke_unit` (a finite-order Hecke character has norm one at every idèle),
`hecke_factor` (its Euler factor is `1 − e^{iθ_v} N(v)^{−s}`), `hecke_place_phase`, `RH.Glue.satake`, `glued_phase`,
`BerryPhase.satake_is_berry`; RH for every Artin and finite-order Hecke `L`-function with no hypothesis (`RH.GeneralSeat.artin`,
`hecke`, through OpenAI's ERH and grh-compact). OpenAI's `Rho.Artin.isPure_adjoin` (weight-0 purity of an Artin representation,
`TracePlusMixed.lean`), used nowhere in the tree. The pole theorem's consequences (§66, `Join.lean`); Alpöge's root conditions
(§85); `WeilRoots` (§159). Mathlib's `NumberField.IsCMField` and `complexEmbedding_complexConj`.

**The proofs.** An `n`-th root of unity `x`: `(σ x)^n = σ(x^n) = 1` for every ring endomorphism `σ` of `ℂ`, so `‖σ x‖ = 1`; `x`
is a root of the monic `X^n − 1`; its powers lie in `ℚ(ζ_n)` (**`pureAt_of_pow_eq_one`**). For a Hecke character of order `n` the
Euler root `χ(ϖ_v)` is such an `x` (**`hecke_factor_pure`**). An Artin representation is pure of weight 0 (OpenAI); with
`IsPure.tprod_sup` an Artin twist `V ⊗ V'` of a pure realization of weight `w'` is pure of weight `w'` (`artin_tprod_isPure`), so
`zeros_on_line_of_pure` puts its zeros on `Re s = (w' + 1)/2` (**`artin_twist_zeros_on_line`**), and `irred_of_order` at weight 0
makes an Artin `V` with a simple pole of `V^∨ ⊗ V` irreducible (`artin_irred_of_order`). *CM:* if `x x̄ = q^w` and `τ` commutes with
conjugation at `x`, `τ x · conj(τ x) = τ(x x̄) = q^w` (**`norm_of_conj_comm`**); in a CM field every embedding `ψ = τ ∘ φ` satisfies
`ψ(ȳ) = conj(ψ y)`, so `y ȳ = q^w` gives `‖τ(φ y)‖ = q^{w/2}` for every `τ` (**`norm_cm`**), and a multiset of such integral `y` is
`PureAt` of weight `w` over `φ(K)` (`pureAt_cm`). For `ℚ(i)` directly: `τ(i) = ±i` (`map_I_eq`), so for `a² + b² = p` both
`(a ± bi)^j` have every conjugate of size `p^{j/2}` (**`gaussian_pureAt`**).

**What it teaches.** Purity is automatic where the Frobenius roots are phases, or phases times one real size that every
embedding sees: roots of unity (Artin representations, finite-order Hecke characters, weight 0), and CM numbers, where one
absolute value is every absolute value because complex conjugation commutes with every embedding of a CM field. The harmonic
`(a + bi)^j` of the theta series of `a² + b²` is the CM form's Frobenius root at `p`, and its size is read off the phase. For a
non-CM form (`Δ`, the Hurwitz forms of §10, generic `GL_n`) the roots are not phases a priori: there the harmonic sums
(`LisiTriality.harm_shell`, `EichlerHurwitz.eichler_link`) need square-root cancellation, which is the Weil conjectures (§159).

**Triviality.** `pureAt_of_pow_eq_one` is three lines of field theory and is what OpenAI's `Rho.pureAt` does for finite-order
matrices; the new content is its use on the tree's Hecke characters and the twist and irreducibility joins, and the CM step,
which fails without the CM hypothesis (the unit `2 + √3` of `ℚ(√3)` has norm 1 and conjugates of sizes `2 ± √3`).
**Not here:** algebraic Hecke characters of type A0 as Galois characters (the passage from the idèles to `Gal(K̄/K)` is class
field theory, not in Mathlib); RH for Artin `L` alone, which the tree already has.


## 163. The loop's bench on the proof path, and the same-count cycle test, 2026-12-28

Tom: "okay see if it wires elsewhere in the proof", then "Both in Lean. Lean the loop's bench boost and the same-count cycle test,
build, push". `Vendor/Whole/Dec27/Collatz/LoopBench.lean`, 16 theorems with `#print axioms` (`Axioms/LoopBench.lean`), standard
axioms.

**Where the loop work meets `LIVE_PROOF.md`, read whole.** Not Root I's open inputs (`RamanujanPetersson`, `WaveZerosOnLine`,
`LimitsAreArea`, `ContinuumCore`, `RootII`: the Hecke waves of the modular table); not lattice modifications (the page never uses
them; the loop's modification stays beside `freyMod` and the Kneser steps, §147, §149). It meets two things. In §3, Root II's
lattice modes as Penrose's benches, `bench_chain` (`HeatBench.lean`): flips between the boost of the trace and the vacuum's boost,
`boost l q = l²/(4q) − 1` (`TouchHeat.lean`). In §2, the tests an attack on the Yang–Mills gap has to pass: `U(1)`, "any proof must
be nonabelian", and the glued hole that "keeps the traces only" (`hole_is_blind`).

**The bench.** `holo_trace`, `holo_det`: `tr H = 3^m + 2^K`, `det H = 3^m 2^K`. **`loop_boost`**: `boost (tr H) (det H) =
sinh²(Λ/2)`. **`loop_boost_vacuum`**: it is `boost (e^Λ + 1) e^Λ`, the vacuum's boost, the upper end of `bench_chain` at the time
`Λ` (`H/3^m` has the eigenvalues `1` and `e^Λ`). **`loop_outside_band`**: for `K ≥ 1`, `(tr H)² > 4 det H`, boost positive.
**`loop_trace_heckePair`**, `loop_boost_rho`: the trace is the real Hecke pair `q^ρ + q^{1−ρ}` at `q = 2^K 3^m`,
`ρ = K log 2/log q`, with boost `sinh²((ρ − ½) log q)` as in `boost_heckePair_real`; **`loop_rho_ne_half`**: `ρ ≠ ½` (`slope_line`).
Checked at stdout: `boost = sinh²(Λ/2)` at `(2, 1)`, `(5, 3)`, `(8, 5)`, `(19, 12)`.

**The test.** `pat1010` (odd, even, odd, even) and `pat0110` (even, odd, odd, even): `m = 2`, `K = 4`, `S = 7` and `10`, `G = 7`.
**`same_count_test`**: same counts, the same trace of every power of the holonomy, the same `det(1 − XH)`; `pat1010` carries a
whole-number cycle (`1 → 2 → 1` twice), `pat0110` does not. **`no_count_criterion`**: no predicate of `(K, m)` decides which
contracting patterns carry cycles. **`no_trace_criterion`**: no function of the traces of the powers and the one-loop factor does.

**What it teaches.** On the proof path's terms a loop is a bench at the time `Λ` with the vacuum's boost there, the hyperbolic end
of `bench_chain`, outside the band at every length, its Hecke parameter off the critical line by `Λ/(2 log q)`. And the record's
test for the gap has its Collatz form as a theorem: whatever decides a cycle has to see the order of the steps, as whatever gives
the gap has to see what does not commute.

**Triviality.** `loop_boost` is `(a + d)²/(4ad) − 1 = (d − a)²/(4ad)`; `loop_outside_band` is `2^K ≠ 3^m`; the test is two
four-step computations through `pattern_cycle_iff`. **Not here:** an invariant that sees the corner.

## 164. Hurwitz: Deligne's bound for the level-2 forms and Sato–Tate for the quaternion angles from the Weil conjectures, 2026-12-28

Tom: "and with huritwtiz", after the phase join (§162). `Vendor/Whole/Dec28/HurwitzWeil/HurwitzWeil.lean`, 3 theorems with
`#print axioms` (`Axioms/HurwitzWeil.lean`), standard axioms.

**What was there** (read before writing; `dag/STATE.md`'s SpinCharacters row). `RH.SpinCharacters` (Dec 25): `htr_sq_le` (every
Hurwitz quaternion of norm `m` has `(tr x)² ≤ 4m`, a pure phase), `hurwitzAngle` (`θ_x ∈ [0, π]`), `heckeTr_eq_angles`
(`heckeTr n m = √mⁿ Σ_{N x = m} χ_n(θ_x)`), `double_character` (`= 24 Σ_i a_{g_i}(m)` through Eichler's link, §10), the moments of
the `24(p + 1)` angles bounded by `n + 1` unconditionally, and `hurwitz_satoTate_of_forms` (Sato–Tate for the angles) under
`FormsRamanujan`, Deligne's bound for the level-2 eigenforms, named and not proved for weight `≥ 3`. `RH.RankinPower`
(Dec 18): pointwise purity `abs_symTrace_le`, the Rankin square, the tensor-power trick `ramanujan_iff_uniformError`.
`RH.GLnPolarized.WeilRoots` (§159): `InCohomology`, `roots_of_inCohomology`.

**The join.** `FormsInCohomology`: the Satake roots of every normalized eigenform of weight `n + 2` on `Γ₀(2)` at every odd
prime occur in the weight-`n + 1` cohomology of a smooth proper variety over `𝔽_p`. With the Weil conjectures each root has
size `p^{(n+1)/2}` (`roots_of_inCohomology` at `τ = id`), so `|a(p)| ≤ 2 p^{(n+1)/2}` (**`formsRamanujan_of_weil`**), the
Hurwitz traces have square-root cancellation (`hurwitzRamanujan_of_weil`), and the quaternion angles tend to the Sato–Tate law
(**`hurwitz_satoTate_of_weil`**).

**What it teaches.** On the Hurwitz side each of the `24(p + 1)` quaternions is a pure phase of size `√p`, and the spin-`n/2`
harmonic of its angle is bounded by `n + 1`: that is the trivial window, half a power of `p` above Ramanujan. Ramanujan for the
forms is the square-root cancellation among the `p + 1` classes, equivalently the Sato–Tate law for the angles, and its source
is the purity of the Kuga–Sato cohomology in dimension `n + 1`: the Weil conjectures in a dimension the curves do not reach.
The port of AxiomMath/Weil (`Ports/AxiomWeil`) is the first hypothesis; the occurrence (Deligne's construction) is the second.

**Triviality.** The proof is the triangle inequality on the two roots; the content is the hypothesis `FormsInCohomology`,
which is the geometric half of Deligne's theorem, and the identification of `FormsRamanujan` as exactly what the Weil
conjectures give once it holds. **Not here:** the Kuga–Sato variety and the occurrence.


## 165. The thesis's fixed-pair limit, on the actual supersingular networks, 2026-12-28

Tom: "The full fixed-pair limit", "so primes sort of act as band gaps". `Vendor/Whole/Dec28/SerreLaw/FixedPair.lean`,
`RH.SerreLaw`, 23 theorems and 3 definitions, 7 with `#print axioms`, standard axioms, built under memguard.

**What was there.** `Coprime.cycMat_mul_eq`, `trace_nmat_le`, `trace_nmat_nonneg`, `step_eq`, `card_vert_tendsto` (§160);
`HeckeMatrix.nmat_eq_cycMat`, `cycMat_transpose`, `cycMat_comm`; `SupersingularSerre.card_ssPlaces_ge`, `level`; the FLT body's
`card_eq_ssCountFormula_of_ssPlaces` and `ssCountFormula`. The thesis's `ss_fixedPair_limit`
(`RHClose/SupersingularTowerInput.lean`, `sorry`, "EXTERNAL INPUT"), its `vClassError`, `vHeckeMatrix` (`V_{q^a}` is `c_a(T_q)`),
`massInnerVAll` and its lemmas `massInnerVAll_self`, `massInnerVAll_same_prime_zero`, `massInnerVAll_distinct_primes_zero`
(`BrandtAllPrimePowerV.lean`), and its consumer chain `TwistedVFixedPairLimit`, `TwistedHorizonFixedPairLimit`,
`SSCarrierFixedPairLimit` (read; RHClose is not built here).

**The proof.**
- All on one sequence of networks, the thesis's: `level 0 j` is the least prime `≥ j + 5`, its `lvl j`. Every statement about
  `q` and `r` holds once the level passes them, so the limits are taken eventually in `j`.
- **`single_trace`**, **`distinct_trace`**: `(1/h) Tr c_m(T_q) → [m = 0]`; for `q ≠ r`, `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]`.
  Eventually the trace is `Tr N_n`, `n = q^m` or `q^a r^b`, at most `ψ(n) · deg Φ_n(X, X)` (`tendsto_trace_zero`).
- **`cyc_shift`**, **`trace_cyc_rec`**: `T c_b = c_{b+1} + w_b c_{b−1}`, `w₀ = 0`, `w₁ = q + 1`, `w_b = q`; since `T` commutes with
  the `c_a`, the traces `J(a, b) = Tr c_a c_b` satisfy `J(a+1, b) + w_a J(a−1, b) = J(a, b+1) + w_b J(a, b−1)` at every level.
- **`tendsto_of_cyc_rec`**, **`same_trace`**: from `J(0, b)/h → [b = 0]` the recursion gives `J(a, b)/h → [a = b] N_a`,
  `N₀ = 1`, `N_a = (q + 1) q^{a−1}`, by induction on `a` (`cnorm_rec` is the tree's identity `N_{a+1} = w_{a+1} N_a`).
- **`card_ssPlaces_le`**, **`ratio_tendsto`**: `(p − 1)/12 ≤ h ≤ (p − 1)/12 + 7/6` from the class-number formula, so
  `12h/(p − 1) → 1`.
- **`fixedPair_limit`**, **`pairMass_teeth`**, **`fixedPair_error`**: `12/(p − 1) · Tr c_a(T_q) c_b(T_r) → q^{a−1} + q^a` if
  `(q, a) = (r, b)`, `→ 0` otherwise, for all prime-power teeth (`a, b ≥ 1`). That is the thesis's `vClassError → 0`, its
  `massInnerVAll` read off its own three lemmas.

**What it teaches.** The mass term of the thesis's trace formula is the tree's own count: `q^{a−1} + q^a` is the number of
non-backtracking walks of length `a` from a vertex of the `(q + 1)`-regular tree, and `Tr V_{q^a} V_{r^b}` per class tends to the
number of pairs of such walks that close up, which on the product of two trees is zero. Each prime is a band
`[−2√q, 2√q]` with the vacuum `q + 1` across a gap `(√q − 1)²`; the fixed-pair limit says the bands at different primes are
independent and each is Plancherel.

**Triviality.** On the diagonal the limit `q^{a−1} + q^a` is not `0` or `1`: it is a walk count, the `L²` norm of `c_a` under the
law. The thesis's `vClassError` is a signed combination; here the limit is proved for the `V` products directly, all pairs.

**Not here.** The thesis's tower `towerSeq` is a `sorry` definition (`def tower … := sorry`), so its chain
(`finiteResidual_tendsto_cutoff_of_ssFixedPairs`, the finite Weil residual tending to the cutoff residual) is compared with the
networks, not wired to them; its Ward bound (`hbound`, `|vClassError| ≤ D m⁵ n⁵`) and the positivity of the residual, which its own
weld note says RH would still need, are not addressed.

## 166. Ramanujan for `τ` from Weil II: the `Sym¹⁰` sheaf and the tower identity, 2026-12-28

Tom: "Yes, τ via sheaf", "Write τ's Ramanujan from weightBound, naming the Sym¹⁰ sheaf and tower identity".
`Vendor/Whole/Dec28/TauSheaf/TauSheaf.lean`, 4 theorems with `#print axioms` (`Axioms/TauSheaf.lean`), standard axioms.

**What was there.** `RH.TowerCancellation` (Dec 18): the Lefschetz sum `towerSum p n` of `Sym¹⁰` Frobenius traces over the
`(A, B)` plane of `𝔽_{pⁿ}`; the tower node `TowerLefschetz p` (`towerSum p n = (pⁿ − 1)(−1 − (αⁿ + βⁿ))`); `Cancellation p`;
`ramanujan_iff_cancellation`, `deligneBound_iff_cancellation`; `RH.LefschetzTau.lefschetz_tau` (`n = 1`, `p ≤ 19`) and
`tower_two` (`n = 2`, `p = 5, 7`). `RH.RankinPower` (pointwise purity, the tensor-power trick). In `Ports/AxiomWeil`
(compiling): Stacks' `LAdicSheaf.weightBound` (Tag 03VH, Weil II with coefficients: `H^i_c` of a lisse sheaf with Deligne's
conclusions is mixed of weight `≤ i`) and the Grothendieck trace formula for sheaves.

**The join.** `Sym10Sheaf p` names the sheaf input as what it gives: a multiset `H` of size-`≤ p^{11/2}` complex numbers with
`towerSum p n = −(pⁿ − 1) Σ_H zⁿ` for all `n ≥ 1`. It is the trace formula for `Sym¹⁰ R¹π_*ℚ_ℓ` on the surface
`4A³ + 27B² ≠ 0` (a `𝔾_m`-family over the `j`-line, whence the factor `pⁿ − 1`) with `weightBound` on `H¹_c` of the `j`-line.
From it `|towerSum/(pⁿ − 1) + 1| = |1 − Σ_H zⁿ| ≤ (#H + 1) p^{11n/2}` (**`cancellation_of_sheaf`**), so with the tower identity
`|τ(p)| ≤ 2p^{11/2}` (**`ramanujan_of_sheaf`**) and `DeligneBound` from both at every `p ≥ 5` (**`deligneBound_of_sheaf`**).
`Sym10SheafW`/`sym10Sheaf_of_weights` take the weights in `weightBound`'s form (`∃ w ≤ 11, ‖z‖ = p^{w/2}`).

**What it teaches.** Deligne's proof for `τ` splits along the tree's own seam. The sheaf input is about elliptic curves over
finite fields only (Hasse makes the stalks pure of weight 10, Weil II bounds `H¹_c` by weight 11) and never mentions `τ`; the
tower identity is the one place `τ` enters, identifying `H¹_c` with the photon and `τ`'s pair. The Kuga–Sato variety is not
needed: Weil II on a curve with coefficients does the work Weil I does on an 11-dimensional variety.

**Triviality.** The two inputs together force `H = {1, α, β}` and so carry Ramanujan's content; that is the design, each half
being a separate theorem of the literature (Weil II with the trace formula; Eichler–Selberg, Ihara). Neither alone mentions
the bound for `τ`. **Not here:** the sheaf on the `(A, B)` surface (in Stacks' framework: the family, `R¹π_*`, `Sym¹⁰`, its
`HasDeligneConclusions`, the `𝔾_m` Künneth splitting, the vanishing of `H⁰_c`, `H²_c`); the tower identity for all `n`.

## 167. Hysteresis: the two wells of the hole's free energy, and the band they share with the spectral gap, 2026-12-28

Tom: "this all seems to be a histeroris", "chase this historsis in other wireing areas". `Vendor/Whole/Dec28/Hysteresis/`
(`DoubleWell.lean`, `Ladder.lean`), `RH.Hysteresis`, 61 theorems and 5 definitions, `#print axioms` (`Axioms.lean`), standard
axioms, built under memguard.

**What was there.** `RH.HorizonFreeEnergy.offShell` and `hasDerivAt_offShell` (the slope of the hole's free energy is
`ρ^(d−3)(1 − λρ + qρ²)`), `offShell_monotoneOn` (monotone for `λ ≤ 2√q`), `offShell_hecke`, `offShell_photon`;
`RH.HorizonHecke`: `hecke_spectral`, `hecke_sub_photon`, `hecke_sub_ramanujan`, `freeEnergy_neg_iff`, `window_eq_gap_floor`;
`RH.HorizonWindow.rungTemp`, `window_iff`, `rh_iff_window_rungs`; `RH.KerrComplexTime.rh_iff_corner`; `RH.HawkingPage`:
`landau_thresholds`, `landau_barrier`, `transition_windows`, `polyakovMass_rung`, `confined_iff`; `RH.HawkingRungs`: `tAdS`,
`kap_eq_ads`, `ads_pair`, `ads_min`, `hawkingPage_photon_rung`; `RH.GapSurvival.ramanujan_two`, `ramanujan_three`. No file in the
tree named hysteresis, metastability or a first-order jump.

**The proof.**
- `factor_split`: above the edge the Hecke factor is `q(ρ − ρ₋)(ρ − ρ₊)`; with `hasDerivAt_offShell` the free energy rises on
  `(0, ρ₋]`, falls on `[ρ₋, ρ₊]`, rises on `[ρ₊, ∞)` (`double_well`), and rises on all of `ρ > 0` at or below `2√q`
  (`single_well`, strict, across the one flat point). `thermal_well`: near `0` the free energy is `ρ^(d−2)` times a positive
  number, so every hole up to `ρ₋` costs free energy. **`bistable_iff`**: a well at some `ρ > 0` exactly when `λ > 2√q`.
- `offShell_large` and `sub_photon_large` (`λ − (q + 1) = (qρ₊ − 1)(ρ₊ − 1)/ρ₊`, `qρ₊ > 1`): **`metastable_iff`**,
  `stable_iff`, `coexistence`. **`band_eq`**: `{λ | two wells, the hole's the higher} = (2√q, q + 1)`; `band_width`.
- `large_hecke` (`qρ² ≥ 1` ⇒ `ρ` is the large hole of its own temperature): **`window_is_strip`**, `½ < s < 1`.
- `hasDerivAt_branch`: along `ρ₊(λ)` the free energy has derivative `−ρ₊^(d−1)/(d − 1)`, the `ρ`-slope vanishing at the horizon.
  **`latent`**: `min 0 F(ρ₊)` has one-sided derivatives `0` and `−1/(d − 1)` at `q + 1`; `not_differentiableAt`.
- `Ladder.lean`: `rungTemp_eq_hecke` (`rungTemp D = hecke 4 (2^(D/4 − 1))`), `rung_band`, **`rh_iff_band_rungs`**;
  `confined_well_iff` (`u = 0` is a well of `mu² − Bu⁴` exactly when `m > 0`), **`rung_confined_iff`**, **`ladder_loop`**,
  `photon_rung`; `kerr_ladder` in the Kerr dictionary `r = (D − 2)/2`; `cusp_one_well_167`.

**What it teaches.** Hysteresis needs two wells and a band in which neither is forced; here the band is the spectral gap. Its
lower edge, where the hole's well is born and its two horizons merge, is Ramanujan's bound and, in the spectral parameter, the
critical line; its upper edge in gravity, where the wells are level, is the trivial eigenvalue and the pole `s = 1`; the gauge
theory supplies the other end of the loop at the same rung, the Polyakov loop going massless at `D = 4`. Ramanujan's bound for a
family, and the Riemann hypothesis for `ζ`, are each the statement that no wave sits inside the band. The jump at the corner is the
hole's entropy term at the anti-de Sitter radius.

**Triviality.** That a function whose slope is a quadratic with two positive roots has two wells is calculus, and
`rh_iff_band_rungs` is `rh_iff_corner` with `D ≤ 4` replaced by an equivalent condition. What is not put in: that the two edges of
the band are Ramanujan's bound and the trivial eigenvalue, the ends of the spectral gap; that the band is the right half of the
critical strip; that the gauge theory's Hagedorn rung and gravity's point of coexistence are the same rung. Checked with numbers
first (`d = 3, 4, 5.5`): the wells, the levels and the two one-sided slopes.

**Not here.** Thermal AdS losing its well in gravity (it does not, classically); the coupling `B` of the theory on `S³` on the
rungs, which separates the transition (`m = B/4`) from the Hagedorn point; the dynamics of the jump. Not wired: the Lee–Yang
circle (`RH.HeckeLeeYang.leeYang_circle`), which says where in the field a jump can sit, and the strict convexity of the charged
gas (`RH.DensityFunctional.free_strictConvexOn`), which says that one prime's gas has no coexistence; `RH.RunningElectron.meeting_selects`
is the coexistence plateau at a corner, for two convex laws on all of `ℝ`.

## 168. The thesis's fixed-pair consumer, wired on the supersingular networks, 2026-12-28

Tom: "fix it or find another route the wires and connects it". `Vendor/Whole/Dec28/SerreLaw/TwistedGram.lean`, `RH.SerreLaw`,
19 theorems and 8 definitions, 5 with `#print axioms`, standard axioms, built under memguard.

**Why not the tower.** The thesis's carrier `InvolutedHeckeTower` is a `sorry` definition (`SupersingularTowerInput.tower`); its
FLTBase build of the carrier (`FLTBase/SSCarrier.lean`) and its consumer port (`rhclose_port`) never finished elaborating, and
even `BrandtVEdgeTrace` pulls 719 modules, 160k lines (SpherePacking, PrimeNumberTheoremAnd), through broad hub imports. The
tree's earlier ports of RHClose made the same call and went tower-free (`Nov01/RicciBrandt/IharaRicciOperator.lean`). The fixed-pair
hypothesis is consumed in one step, `TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs`, which uses Tannery,
a Ward bound and a summable majorant on the edges; the archimedean and horizon limits after it do not involve the tower.

**What was there.** `FixedPair.fixedPair_error`, `cyc_eq_nmat`, `card_ssPlaces_le`, `level_tendsto` (§165); `Coprime.sum_roots_of`,
`ss_roots_pow`; `HeckeMatrix.Nmat`; the FLT body's `dedekindPsi_prime_pow`. The thesis's `MovingDoubleSumConvergence`,
`TwistedVFixedPairLimit`, `TwistedVEdgeTrace` (`twistKernel`, `twistedTraceGram`, `twistedClassError`), `PrimePowerLabelSupport`
(`primePowerLabels`), `BrandtAllPrimePowerV` (`normalizedVEdge`, `massVHilbertGram_normalized_eq_sum`), `PolyaPeterssonEdge`
(`primeEdgeLp`, `norm_sq_primeEdgeLp`), read in `intake/raw/thesis_rh/lean_flt_base/rhclose_port/RHClose/`.

**The proof.**
- **`tendsto_moving_double_sum_zero`**: the thesis's Tannery lemma, verbatim (Mathlib only).
- **`netError_tendsto`**: `fixedPair_error` in the thesis's coordinates (teeth `(q, a)`, `V_{q^a}` the cyclic matrix).
- **`nmat_colsum`**, **`trace_tt_le`**, **`abs_netError_le`**: once `q^a < p`, `V_{q^a} = N_{q^a}ᵀ` is nonnegative and its columns sum
  to `ψ(q^a) ≤ 2q^a` (every root of `Φ_{q^a}(j(x), Y)` is a supersingular class), so `|Tr V_m V_n| ≤ h ψ(m) ψ(n)`, and with
  `12h/(p − 1) ≤ 9/2` (class-number formula) the Ward bound `|vClassError(m, n)| ≤ 20mn`.
- **`twistedNetError_tendsto`**: Tannery with the majorant `W(q, a) = q^a ‖e(q^a)‖`, summable when `Σ n‖e(n)‖ < ∞`, and any phases:
  the twisted class error tends to `0`.
- **`mass_gram`**, **`sum_labels`**, **`twistedTraceGram_tendsto`**: the mass Gram of the normalized edges is diagonal,
  `Σ ‖e(q^a)‖²`, and the labels below `p` are the prime powers below `p`; so the twisted `V`-trace Gram of the networks tends to
  `Σ_{n prime power} ‖e(n)‖²`.

**What it teaches.** The networks carry the prime side of the explicit formula. Tested on any rapidly decaying family of edge
vectors, their normalized trace Gram converges to the diagonal prime packing, with every cross term between different prime powers
dying: the fixed-pair limit at work. For the Pólya edges the packing is `fullWeightedPrimeEnergy f = Σ_n (Λ(n)/√n) · ∫ Φ(w)Φ(w + log n)
(f(w) − f(w + log n))² dw`.

**Triviality.** The statement is for every edge family with `Σ n‖e(n)‖ < ∞` and every phase sequence; with `e = 0` it is empty, and the
content is the uniformity, carried by the Ward bound. The thesis's own statement needs `Σ n⁵‖e(n)‖ < ∞`; the networks' bound is
linear in each prime power, so `Σ n‖e(n)‖` suffices.

**Not here.** The Pólya edges themselves in the tree (ported the same day, §169: `primeEdgeLp` and its `summable_pow5_primeEdge_norm`, `PolyaWeightedJumpRapidTail`,
556 lines; the tree's `RH.Thesis.Polya.Phi` is the same kernel, formula for formula), and the archimedean and horizon limits
(`compactLowerHorizonPackingEnergy_tendsto_of_natCofinal`, `compactHorizonPairCovariance_tendsto_of_natCofinal`) that complete the
thesis's `finiteResidual → cutoffResidual → Weil form`; the positivity of the residual, which its weld note says RH needs, is not
addressed (RH is proved in the tree by the other roots).

## 169. The Pólya prime edges, ported: the networks' limit is the prime side of the explicit formula, 2026-12-28

Tom: "Port the edges". `Vendor/Whole/Dec28/SerreLaw/PolyaEdge.lean`, `RH.SerreLaw`, 19 theorems and 6 definitions, 7 with
`#print axioms`, standard axioms, built under memguard.

**What was there.** The thesis's `RHClose.PolyaPeterssonEdge` (`polyaEdge`, `polyaEdgeLp`, `primeEdgeLp`, `norm_sq_primeEdgeLp`),
`WeightedJumpIdentity.weightedJump`, `PolyaPrimeEnergyLimit` (`fullWeightedPrimeTerm`, `fullWeightedPrimeEnergy`) and
`PolyaWeightedJumpRapidTail` (`phi_exp_tail`, `summable_pow5_primeEdge_norm`, from its `PolyaKernelSchwartz.polya_decay_two_sided`),
read in `rhclose_port`. In the tree: Pólya's kernel `RH.Thesis.Polya.Phi` (`Definitions/Def_RH_Thesis_Polya.lean`, the same formula
as the thesis's `PolyaKernel.Phi`), `Phi_bound` (`|Φ(u)| ≤ C e^{9u/2 − π e^{2u}}`, `u ≥ 0`, `Nov01/Polya.lean`), `HZero.polya_even_vendored`
(`Φ(−u) = Φ(u)`, the theta functional equation twice differentiated), `JensenClosed.Phi_pos` (`Φ > 0`), `Hardy.PhiC_eq_Phi` and
`continuous_PhiC_line_vendored`, and `RH.Thesis.IsWindow` (`Def_RH_Thesis_WeilForm.lean`). `TwistedGram.twistedTraceGram_tendsto` (§168).

**The proof.**
- **`phi_continuous`**: `Φ = Re PhiC` on the real line, and `PhiC` is continuous along lines. **`phi_le_bound`**, **`phi_tail`**: for
  `t ≥ 0`, `9t/2 − π e^{2t} ≤ −kt` once `πt ≥ 9/2 + k` (because `t² ≤ e^{2t}`), so `Φ(t) ≤ C e^{−kt}`; evenness gives `t ≤ 0`.
- **`polyaEdge`** … **`norm_sq_primeEdgeLp`**: the thesis's dictionary, on the tree's kernel; `‖e(n)‖² = (Λ(n)/√n) · weightedJump f (log n)`.
- **`weightedJump_le`**: with `f` bounded by `M` and supported in `[−R, R]`, the integrand vanishes off `[−R − u, R]`, and on it one
  of `Φ(w)`, `Φ(w + u)` sits at distance `≥ u − R` from the origin, so the integral is at most `4M²B · C e^{21R} e^{−21u} · (2R + u)`,
  `≤ K e^{−20u}`.
- **`summable_primeEdge`**: `Λ(n)/√n ≤ log n ≤ n`, so `‖e(n)‖² ≤ K n^{−19}` and `n ‖e(n)‖ ≤ √K / n²`.
- **`twistedTraceGram_tendsto_polya`**: `twistedTraceGram_tendsto` with these edges; on prime powers `‖e(n)‖²` is the prime term, and
  off them `Λ(n) = 0`, so the limit is `fullWeightedPrimeEnergy f`. **`twistedTraceGram_tendsto_window`**: windows are smooth and
  supported in `|w| ≤ log x / 2`.

**What it teaches.** The supersingular networks reproduce the prime side of Weil's explicit formula, in Pólya's form, from Hecke
traces alone: `Σ_{m,n} 12/(p − 1) Tr V_m V_n · ⟨v_m, v_n⟩ → Σ_n (Λ(n)/√n) ∫ Φ(w) Φ(w + log n)(f(w) − f(w + log n))² dw`. The von
Mangoldt weights come from the masses `q^{a−1} + q^a` (the tree's walk counts) cancelled by the normalization of the edges; the
cross terms vanish by the fixed-pair limit. The kernel `Φ` enters only through its decay, and that decay is the theta
functional equation.

**Triviality.** The limit is a positive-weighted sum of integrals of squares; it is `0` only for `f` constant on every shift by
`log n`. The statement holds for every continuous compactly supported `f`, and every window of the tree's Weil form.

**Not here.** The archimedean and horizon limits (`compactLowerHorizonPackingEnergy_tendsto_of_natCofinal`,
`compactHorizonPairCovariance_tendsto_of_natCofinal`) that the thesis adds to this prime limit to get `cutoffResidual` and its
Weil form; they do not involve the networks.

## 170. The `ℓ`-adic characteristic polynomial of Frobenius is `X² − a_p X + p`, 2026-12-28

Tom: "okay awsome how do ti expand, unlock or wire in to open parts". `Vendor/Whole/Dec28/FrobeniusCount/TateTrace.lean`, `RH.FrobeniusCount`, 2 theorems with `#print axioms`, standard axioms, built under `scripts/memguard.sh`. Note 7 §9; `docs/notes/check/EveryStateACurve.lean` prints 85 headline theorems.

**Found and used.** FLT's Tate module (`Def_EllipticCurve_TateModule`: `TateModule ℓ M`, a `ℤ_ℓ`-module; `TateModule.rep`; `basisOfCard`, a basis of rank two from `#E[ℓⁿ] = ℓ²ⁿ`), P2M's `det_frobenius_tateModule_eq_card` (`det(σ | T_ℓ) = q`, through the Weil pairing), `card_torsion_of_isAlgClosed`; `RH.FreyStitch.sq_sub_trace_add_det` (Cayley–Hamilton in rank two), `frobenius_smul_eq`; `frobenius_charPoly_ap` (§152).

**The theorems.**
- `tate_frobenius_quadratic`: `σ² − a_p σ + p = 0` on `T_ℓ`. The relation holds on every point, hence on every compatible sequence.
- **`trace_frobenius_tateModule`**: `tr(σ | T_ℓ) = a_p` and `det = p` for every prime `ℓ ≠ p`. Cayley–Hamilton and the relation give `(tr − a_p) σ = 0`. Taking determinants gives `(tr − a_p)² p = 0` in `ℤ_ℓ`, so `tr = a_p`, with no cyclic vector needed.

**What it teaches.** The `ℓ`-adic cohomology of an elliptic curve over `𝔽_p` has Frobenius with characteristic polynomial `X² − a_p X + p` for every `ℓ ≠ p`: integral and independent of `ℓ`. This is the polynomial of the model's `frob`, of the Galois Frobenius on each `E[n]`, and of `ℤ[ω]`. The model's `H¹` and `T_ℓ ⊗ ℚ̄_ℓ` are the same Frobenius module up to isomorphism, since the roots are distinct, though the isomorphism is not written.

**Where it wires into the open parts.**
- `FreyHasGaloisRep` (`FreyModularity`), the hypothesis of `freyGaloisRep_supersingular` (corrected in §177: `no_freyPackage` is unconditional through OpenAI's Beal, `RH.BealBridge.no_freyPackage`). This file is its local half: the trace at Frobenius on the Tate module over `𝔽̄_p` is `a_p`. Its global half needs three things: the representation of `Gal(ℚ̄/ℚ)` on `T_ℓ(E_{ℚ̄})` (FLT's `TateModule.rep` and `basisOfCard` apply, as `ℚ̄` is algebraically closed of characteristic `0`), its continuity, and Frobenius-equivariance of FLT's reduction map. That map is injective on prime-to-`p` torsion and inertia-equivariant (`exists_inertia_equivariant_reduceHom_of_variableChange_eq_map`); it is not stated for Frobenius.
- The `WireWeil` doors ask for the Weil property of a realization of `End(Pic⁰(X₀(N)))`. At the genus-one levels `Pic⁰` is an elliptic curve, where the property follows from this file and Hasse. The identification of `Pic⁰` of the modular function field with a Weierstrass curve is not in the tree.
- Root I's `RamanujanPetersson` is for Maass waves, which curves do not reach. The Yang–Mills gap has no arithmetic `q`.

**Triviality.** The trace equality is not by construction: the trace is of FLT's `ℤ_ℓ`-linear map on inverse limits, `a_p` is a point count, and they meet through the Weil pairing (`det`) and the kernel bound (`t = a_p`).

## 171. Bose condensation at the edges of the band, 2026-12-28

Tom: "and the bose condesnation", after §167. `Vendor/Whole/Dec28/Hysteresis/Bose.lean`, `RH.Hysteresis`, 13 theorems,
`#print axioms` (`Axioms.lean`), standard axioms, built under memguard.

**What was there.** `RH.FabricEntropy`: `gas`, `frobA`, `frobB`, `gas_summable_iff`, `gas_hole` (the gas of `λ` converges exactly
below `1/α`), `gas_photon`, `gas_edge`, `edge_poles_merge`, `small_hole_at_hawkingPage`; `RH.ChemicalPotential`: `grand`,
`meanCharge`, `pair_summable_iff`, `prime_summable_iff`, `photon_condenses` (at every prime the photon's gas converges exactly for
`s > 1`), OpenAI's Bose functions `potential`, `tail`, `axis`; `RH.Condensation` (Dec 27, Tom: "we have a bose einstein condensate so
we should get a collapse when temperature drops"): `Condensed`, `defect_le_of_condensed`, `condensed_of_defect`,
`uniformGap_of_condensed`; `YangMills.HolonomyTrace.Letters.confined` (`∏ (1 − z(kn))⁻¹`), `confined_le_exp`, `z_le_pow`;
`RH.HawkingPage.polyakovMass_rung`, `confined_iff`, `hagedorn_iff_photon_rung`; §167's `RH.Hysteresis`.

**The proof.**
- `small_eq`, `large_eq`: `ρ₋ = 1/α`, `ρ₊ = 1/β` (`(λ − r)(λ + r) = 4q`). **`gas_condenses_at_barrier`**: `gas_hole` read with
  `1/α = ρ₋`. **`force_mul_gas`**: below `ρ₋` the gas sums to `1/(1 − λρ + qρ²)` and `hasDerivAt_offShell` gives
  `F′(ρ) = ρ^(d−3)(1 − λρ + qρ²)`.
- `small_strip` (`ρ₋ = q^(−σ)` by `small_hecke` and `hecke_spectral` at `1 − σ`), **`gas_strip`** (`q^(−s) < q^(−σ) ↔ σ < s`),
  **`onset_in_band_iff`** (with `window_is_strip`, `metastable_iff`, `band_eq`; at `σ = ½` the temperature is `2√q`).
- **`vacuum_condenses`**: `Σ(λᵢ²)ⁿ = (q + 1)^(2n) + R`, `R ≤ (h − 1)(4q)ⁿ = ε(q + 1)^(2n)`, so `(1 − ε)(P + R) ≤ P`;
  `vacuum_purity` by `defect_le_of_condensed`; `rate_eq_band_ratio` by `hecke_min`, `hecke_one`.
- **`hagedorn_bose`**: `1 − z(y_D) = √(D − 1)(4 − D)/2 → 0⁺` as `D → 4⁻`, then `tendsto_inv_nhdsGT_zero`.

**What it teaches.** Condensation and hysteresis are one picture. The gas of a wave diverges where the hole's free energy stops
rising, at the barrier, and its onset is the wave's own `σ`: at the critical line for matter, at the pole for the vacuum, and
inside the strip only for a wave whose hole would be metastable, which Ramanujan's bound and RH exclude. A network whose waves are
all at the edge condenses onto the vacuum as it cools, at the rate `T_min/T_HP` per half period, the same number as the class–gauge
coupling's one-link ratio (`RH.HorizonHecke.r1_couplingStar_eq_temp_ratio`). The gauge theory's winding mode condenses at the top
edge, `D = 4`. Tom's collapse on cooling is `vacuum_condenses`, with its rate.

**Triviality.** `gas_condenses_at_barrier` is `gas_hole` renamed; `gas_strip` is an Euler factor converging right of its pole;
`vacuum_condenses` is the triangle inequality on a spectrum; `hagedorn_bose` is `polyakovMass_rung` inverted. What is not put in:
that the condensation fugacity is the barrier's radius and the gas the reciprocal of the force; that the onset is in the strip
exactly for a metastable hole; that the cooling rate is the ratio of the band's ends.

**Not here.** That the one box of the 4D lattice has a spectrum of this shape (`uniformGap_of_condensed` asks for an uncondensed
fraction below `1/320` of a box of `SU(N)` links; a Brandt network meets it from the period `n` with
`(h − 1)(2√q/(q + 1))^(2n) < 1/320`, `n ≥ 72` for `h = 15`, `q = 2`, but it is not that box); the multi-trace product of the theory
on `S³` over all windings; an imaginary potential, where the gas of a tempered wave lives and `RH.ChemicalPotential.twist_second_zero`
shows the grand potential is not convex.

## 172. Today's joins as imaginary chemical potentials, 2026-12-28

Tom: "why aren't we using teh chemical potentials as well", "Wire today's joins to imaginary potentials, then attempt the Hurwitz
Lee–Yang model". `Vendor/Whole/Dec28/PotentialJoin/PotentialJoin.lean`, 9 theorems with `#print axioms`, standard axioms.

**What was there.** `RH.ChemicalPotential` (Dec 23): Hartnoll–Yang's gas at `q` for `λ = 2√q cosh m`, a charged pair of energy
`(s − ½) log q` and potential `m`; `ramanujan_iff_imaginary` (`|λ| ≤ 2√q` iff `m` imaginary), `pole_re` (a pole is `|Re m|/log q` off
`Re s = ½`), `pair_summable_iff`, `colour_twist`, `ising_zero_imaginary`. Today's §159 (`WeilRoots`), §162 (`PhaseJoin`), §164
(`HurwitzWeil`), §166 (`TauSheaf`), none of which named the potential.

**The join.** A complex number of size `r` is `r e^{iθ}` (`eq_mul_exp_of_norm_eq`): so every root of every Weil multiset is
`q^{i/2} e^{iθ}` (**`weil_potentials`**), the level-2 forms' Satake roots are `p^{(n+1)/2} e^{iθ}` (**`forms_roots_potential`**), and
an `n`-th root of unity is `e^{2πik/n}` (**`phase_potential`**, Mathlib's `Complex.mem_rootsOfUnity`). For `τ`: Deligne's bound at
`p` is `|τ(p)/p⁵| ≤ 2√p`, so `τ(p)/p⁵ = 2√p cosh(iθ_p)` (**`potential_of_deligne_at`**; `tau_potential_imaginary`,
`tau_potentials_of_sheaf` from `TauSheaf`'s inputs), and `pole_re` at `Re m = 0` puts every zero of
`1 − (τ(p)/p⁵) p^{−s} + p · p^{−2s}` on `Re s = ½` (**`tau_local_on_line`**).

**What it teaches.** Every purity statement of the day is one statement about the gas: the chemical potential of the charge is
imaginary, and then the gas's poles sit on the line. The phases of Artin representations and Hecke characters are the rational
turns of that potential, the centre steps of `colour_twist`.

**Triviality.** Polar form and the tree's two gas theorems; the content is in the four joins it reads. **Not here:** a source of
imaginary potentials other than the joins' inputs (the Lee–Yang attempt, next).

## 173. The networks joined to the tree's Weil form, 2026-12-28

Tom: "Join the Weil form". `Vendor/Whole/Dec28/SerreLaw/WeilJoin.lean`, `RH.SerreLaw`, 16 theorems and 3 definitions, 9 with
`#print axioms`, standard axioms, built under memguard.

**What was there.** The tree's Weil form `RH.Thesis.weilForm x g = 2 M₀(g)² + (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ − 2 primeComb x g`,
`primeComb x g = Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)`, `A_g(t) = ∫ g(w) g(w + t) dw`, and `RH.Thesis.IsWindow`
(`Definitions/Def_RH_Thesis_WeilForm.lean`); `RH.Hub.hub` (Mathlib's `RiemannHypothesis` is `StabilityHypothesis`, `W_x(g) ≥ 0` on
every window); `RH.riemann_hypothesis`. §169's `twistedTraceGram_tendsto_polya` (the networks' limit is the Pólya prime energy
`E(f) = Σ_n (Λ(n)/√n) ∫ Φ(w) Φ(w + log n)(f(w) − f(w + log n))² dw`). The thesis's `WeightedJumpIdentity` and
`PolyaWeightedIdentity.weilForm_eq_polyaWeightedEnergy_sub_correction` (`W_x(Φf) = Lévy(f) + E(f) − (1/8) corr(f)`), read in
`rhclose_port`; its Lévy half (`PolyaLevyEnergyLimit`) is the part not ported.

**The proof.**
- **`weightedJump_eq`**: `(a − b)² = a² + b² − 2ab` under the integral: `∫ ΦΦ(f(w) − f(w + u))² = diagJump f u − 2 A_{Φf}(u)`.
- **`tsum_autocorr_eq_primeComb`**: `g` vanishes for `|w| > log x / 2`, so `A_g(t) = 0` for `|t| > log x`, and the full sum over `n`
  is `primeComb x g`. **`primeEnergy_eq`**: `E(f) = diagEnergy f − 2 primeComb x (Φf)`, the comb a finite sum and `E` summable (§169).
- **`weilForm_eq_primeEnergy`**: `Φ > 0`, so every window is `Φ · (g/Φ)` with `g/Φ` continuous and supported in the window:
  `W_x(g) = archPart g + E(g/Φ) − diagEnergy(g/Φ)`. **`weilForm_network`**: with §169, the networks' twisted `V`-trace Gram on the
  edges of `g/Φ`, plus `archPart g − diagEnergy(g/Φ)`, tends to `W_x(g)`.
- **`diagJump_eq_potential`**: translating the second square by `−u`, `diagJump f u = ∫ f(w)² Φ(w)(Φ(w + u) + Φ(w − u)) dw`.
  **`weilForm_eq_potential`**: `W_x(g) = archPart g + E(g/Φ) − Σ_n (Λ(n)/√n) ∫ g(w)² (Φ(w + log n) + Φ(w − log n))/Φ(w) dw`.
- **`rh_iff_network`**: `RiemannHypothesis ↔ ∀ window g, diagEnergy(g/Φ) − archPart g ≤ E(g/Φ)`, by the hub and the identity.
  **`network_bound`**: the inequality, from `RH.riemann_hypothesis`.

**What it teaches.** The Weil form of a window is a Schrödinger form: an archimedean form, plus a jump energy that the
supersingular networks deliver as the limit of their Hecke trace Gram, less a one-body potential in which no two primes meet.
Each prime's potential is the multiplication by `(Φ(w + log n) + Φ(w − log n))/Φ(w)`, the kernel shifted by `± log n` over the
kernel. The cross terms of the explicit formula, the prime comb `A_g(log n)`, are exactly what the networks carry; what the
networks do not carry is diagonal. RH on windows is then a comparison of two quadratic forms against one multiplication operator.
The thesis splits the same remainder `archPart(Φf) − diagEnergy f` further, into its Lévy jump energy less a pole variance; this
join leaves it whole and needs no archimedean limit.

**Triviality.** `weilForm_eq_primeEnergy` and `weilForm_eq_potential` are identities; their content is the per-prime square, the
window forcing the comb's cutoff, and §169's limit. `rh_iff_network` restates `StabilityHypothesis` through them; it is not vacuous
(`E ≥ 0` and `diagEnergy ≥ 0`, but the archimedean kernel `Re ψ(1/4 + iτ/2) − log π` is negative near `τ = 0`,
`ψ(1/4) = −γ − π/2 − 3 log 2`). `network_bound` is RH read on the networks, not a new
proof of it.

**Not here.** The sum over `n` taken inside the integral (one potential `V(w) = Σ_n (Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`),
and a bound of the potential by the two forms that does not pass through RH.

## 174. The Yang–Mills chain at SU(3) asks one torus; what ym_gap has for the other gaps, 2026-12-28

Tom: "see if there is stuff there that really closes what we have"; "Port the 13 files, then restate ChainOpen for SU(3) on the single input"; "not the openAI"; "my stuff from the Ymgap or anything"; "is there an obvvious
geometric solutoin we are missing with all this linked math"; "did we do a bunch fo connes work on ymgap". `Vendor/Whole/Dec28/OneTorusChain/`, `RH.OneTorusChain`, standard axioms.

**In Lean.** `ChainOpen` (§ of 2026-12-25) carried three open inputs and a door with four. ym_gap's door of 2026-11-22 has one input, the defect of each torus at its own period; `OwnTorus` (§75) reads that defect as a dependence inside the one
torus. **`far_iff_periodRate`** makes the two one statement: §75 had `Mixed → defect`; the way back needs the law of the two slices as a density for every measurable test function (`pairLaw_density`). `gap_of_far`, `chain_su3`,
`target_su3`. SU(3) is simple by ym_gap's `isSimple₃`, which no record here had named. `exists_far` and `exists_not_far`: the input can be met and can fail.

**ym_gap's files without OpenAI's.** `EnergyGap` stood on OpenAI's support lemma (`YM.Paley.supports`). `measure_lt_eq_zero` proves the step from Mathlib for a nonnegative energy: the difference of the two extensions is bounded in a half-plane and zero
on its edge.

**Read against the other gaps** (two readers, their Lean not compiled; the arithmetic of the first item checked by hand here):
- `RH.ClosedPolynomial.hasse_3375` (a `sorry`) follows from theorems of this tree, by the degree-2 endomorphism `ω` of `y² = x³ − 35x − 98`: with `t₀² + 7t₀ + 14 = 0` and `u² = 2 + t₀`, `x(ω) = (x + g/(x − t₀))/(2 + t₀)`, `g = −7(3t₀ + 11)`;
  `ω² − tω + 2 = 0`, `t² < 8`, `t` odd from the 2-torsion, so `2ω − t` squares to `−7`, which is `hasse_3375_of_sqrtNegSevenEnd`'s hypothesis. Written the same day, §180.
- `L(η)` for the cubic character of `ℚ(ω, ∛2)` has no zero right of ½ by `RH.AlpogePortTargets.artinGRH`, given its Euler factors. **Not written.**
- `ManyPoints.UniformTime` holds for bounded coupling and insertions of bounded slope, one lemma short. Written the same day, §181, for slope `C/g_n` and any couplings.
- Nothing in ym_gap for `RamanujanPetersson`, `WaveZerosOnLine`, `LimitsAreArea`, the heat floor or `LatticeCausal`.

**The geometric line, on paper.** ym_gap has its two ends. `SpectralTriple.gap_iff_poincare` and `TripleJoin.sliceRatio_of_slicePoincare` (Tom's Connes work, 2026-11-17): the gap is a Poincaré inequality on a time slice in the vacuum's measure `Ω²`.
`GapCertificate.Bochner` (Lichnerowicz's argument) gives such an inequality from a lower bound on curvature, and `RicciFlow.ricciForm_eq` has the curvature of the group per link, the same in every volume. `RicciFlow` names what is missing: a lower
bound on the Hessian of `−log Ω²`. What no file in either repository has is the curvature gained by dividing out the frames (O'Neill's term, a square of commutators, zero for light). One plaquette, weight `e^{β cos θ}` on the unit three-sphere, computed:
frames kept, curvature plus Hessian is at least `2 − β`, positive for `β < 2`; frames divided out, it is `2/sin²θ + β cos θ`, positive for `β < 3√3 = 5.196`. The gain is largest at the centre element `−1`, where the action curves down most. For light it is
`β cos θ`, never positive throughout. This widens a range of strong coupling; it does not reach weak coupling, where the action still wins between.

**The same test on more than one plaquette, the same day: negative.** The exact curvature of the space of fields with the frames divided out, plus the Hessian of the action (NumPy at stdout, no receipt; SU(2), links as unit three-spheres, action
`β ∑ (1 − ½tr P)`; the code returns `2` and `3√3` for one plaquette). Plaquettes in one frame, positive up to: one `5.22`, two `4.22`, three `3.75`, four `3.34`, against `2` with the frames kept. On periodic lattices with every plaquette near `−1`: `6²`,
`0.33 → 1.00`; `4³`, `0.22 → 0.44` (field spread `0.3`). These are ceilings, since only that family of fields was tried. The gain per direction is about `1.8` on `4³` for a field with no order, does not grow with `β`, and is large only when a small box is
almost flat, because one global frame is then nearly unbroken; it falls with the size. So a curvature bound that holds at every field stops at a coupling of order one half, which `RH.PatchGap.uniformGap_two_fifths` already reaches in four dimensions by
other means. A bound at every field cannot reach weak coupling in any case: it would be a gap of fixed size in lattice units, and there the gap in those units has to go to zero. **Not put in Lean.**

**What it teaches.** The input is about one state and one volume, and it is as strong as the door asks and no stronger. The open part is a rate of forgetting, and curvature is the one thing in the record that gives a rate that does not see the volume.

**Triviality.** `target_su3` is a composition and rests on the door. `far_iff_periodRate` is not a definition unfolded: one way is Seth's mid-slice identity, the other the `L²` argument of `dep_le_purity`. The mass gap is **not proved**.

## 175. A failing gap prime for every one-run pattern whose `3^k` does not begin with `k` ones, 2026-12-28

Tom: "Cycle half. Seek a failing gap prime for every nontrivial pattern; drop half left aside". `Vendor/Whole/Dec27/Collatz/
OneRunPrime.lean`, 7 theorems with `#print axioms` (`Axioms/OneRunPrime.lean`), standard axioms.

**What was there.** `pattern_cycle_iff`; the legs as the failing primes and the denominator of the loop point (§147, §158);
Steiner's circuits with `2^{k+l} − 3^k ∣ 2^l − 1` and `k ≤ 1.7·10¹³` from the two-log bound (`circuit_steiner`, `circuit_run_le`);
`cycle_runs` (finitely many cycles for each number of runs). Searched for the rest of the one-run and `m`-cycle results (Steiner,
Simons–de Weger, Hercher, the continued fraction of `log 3/log 2`, high-precision `log 2`, `log 3`): only `RH.FifthsCircle`
(the irrationality of `log 3/log 2`, `fifths_return`, the Pythagorean comma); no convergents and no precision past Mathlib's.

**The one-run patterns.** `oneRun k`: `k` odd steps, then even; `m = k`, `S = 3^k − 2^k` (`patOdd_oneRun`, `patGap_oneRun`).
**`one_run_cycle_iff`**: for `3^k < 2^{k+l}` the pattern carries a whole-number cycle exactly when `G = 2^{k+l} − 3^k ∣ 2^l − 1`
(`3^k − 2^k = −G + 2^k (2^l − 1)`, `G` odd, `one_run_gap_coprime`). **`one_run_cycle_bits`**: then `G ≤ 2^l − 1`, so
`2^{k+l} − 2^l < 3^k`: the binary expansion of `3^k` begins with `k` ones. **`one_run_failing_prime`**: otherwise the loop
modification has a leg, a prime of the gap at which the cycle test fails.

**What it teaches.** For one run of odd steps, the cycle test at all the primes of the gap at once comes down to the leading binary
digits of one number. The pattern fails unless `3^k` lies in the last `2^l` below `2^{k+l}`, that is unless `k log₂ 3` is within
about `2^{1−k}/log 2` of an integer from below: one Diophantine condition on `log₂ 3`. Beyond `k ≈ 1.7·10¹³` the two-log bound
excludes it; below `k = 5000`, computed at stdout, it holds only at `k = 1`, the loop `1 → 2 → 1`. The range between is where a
certified continued fraction of `log 3/log 2` would close the one-run case (by Legendre, a solution must be a convergent, and about
thirty convergents reach `1.7·10¹³`); that is a computation, not yet done, and it is the next step for one run.

**Triviality.** `one_run_cycle_iff` is `pattern_cycle_iff` with the one-run `S` and a coprimality; the bits are `G ≤ 2^l − 1`.
**Not here:** `2 ≤ k ≤ 1.7·10¹³`; any pattern with two or more runs.

## 176. Triality to Root I's zeros: the symmetric cube as the triality input, 2026-12-28

Tom: "you're not being creative enough", "the trialitity", "Write the join", "Sym³ named as the triality input; WaveFirstLayerSum
left open". `Vendor/Whole/Dec28/TrialityJoin/TrialityJoin.lean`, 4 theorems with `#print axioms`, standard axioms.

**What was there.** `RH.ColeyProblems` (Dec 25): the symmetric-power ladder `SymPowBorn k` (Born positivity of `Sym^k`: its
coefficients square-summable for `σ > 1`), `symPowBorn_one` (proved, Rankin–Selberg), `ramanujanExponent_of_symPowBorn`
(`SymPowBorn k ⟹ RamanujanExponent (1/(2k))`), `ramanujanExponent_quarter` (rung 2 named as Gelbart–Jacquet with
Jacquet–Shalika), `rp_of_symPowBorn`. `RH.PrimeLayer` (Dec 26, `PrimeSumDoor`): `waveZerosOnLine_of_firstLayer` (exponent `1/6`
and `WaveFirstLayerSum` ⟹ `WaveZerosOnLine`) and `waveZerosOnLine_of_firstLayer_born` (the same from `SymPowBorn 3`).
`RH.GravityLaw.Root` (`Now.lean`): `WaveZerosOnLine` is one of Root I's four open inputs; `zeros_on_line_now`. The tree's
triality (`LisiTriality`, `ColourTime`, `ColourStack`) is the `E₈`/`D₄` triality of the octavians and the colours; the
Langlands–Shahidi reading of `D₄` triality is new here.

**The join.** `D₄`'s order-three outer automorphism permutes the three outer nodes of its diagram; the Levi `GL₂³/Δ` of `Spin(8)`
acts on the unipotent radical by `2 ⊗ 2 ⊗ 2`, which is how the triple product `L(s, π × π × π)` arises (Garrett,
Piatetski-Shapiro–Rallis, Langlands–Shahidi). Clebsch–Gordan splits it, `π ⊗ π ⊗ π = Sym³ π ⊕ 2(π ⊗ ω)`, at a prime
`(α + β)³ = (α³ + α²β + αβ² + β³) + 2(α + β)` when `αβ = 1` (**`triple_decomp`**). Kim–Shahidi's `Sym³` automorphy on `GL₄`, proved
through these `L`-functions, with Jacquet–Shalika's Rankin–Selberg theory, is the tree's rung three: **`SymCubeLift`** (named, not in
the tree). Then `RamanujanExponent (1/6)` (**`ramanujanExponent_sixth`**), and with the first-layer bound **`WaveZerosOnLine`**
(**`waveZerosOnLine_of_triality`**), every zero of every wave's `Λ` on its centre line (`zeros_on_line_of_triality`).

**What it teaches.** Root I's zeros input does not need Ramanujan, only the exponent `1/6`, and `1/6 = 1/(2·3)` is exactly what the
cube gives: the third rung of the symmetric-power ladder, and triality is the group that reaches it. The first layer
(`WaveFirstLayerSum`, a prime sum with square-root error) is what is left, and it carries the zeros' content.

**Triviality.** `SymCubeLift` is `SymPowBorn 3` named for its source; the theorems are the tree's doors composed, and
`triple_decomp` is one `linear_combination`. The content added is the identification of the door's exponent with the cube and of
the cube with triality, and the removal of the Ramanujan input from the zeros door. **Not here:** `Sym³` automorphy and the GL₄
Rankin–Selberg theory (Kim–Shahidi, Jacquet–Shalika), `WaveFirstLayerSum`; `Sym⁴` and Kim–Sarnak's `7/64` (not needed).

## 177. One Frobenius on every degree: the hole is cohomology, the `Sym¹⁰` stalks, the legs at the good primes, 2026-12-28

Tom: "you're not specultaing enough look at where we are", "go ham claude its candy land here".
`Vendor/Whole/Dec28/OneFrobenius/` (`HoleCohomology`, `SymStalk`, `Legs`), `RH.OneFrobenius`, 32 theorems and 5 definitions,
26 with `#print axioms` (`OneFrobenius/Axioms.lean`), standard axioms, built under memguard, no warnings.

**What was there.** `RH.HeckeHoles.kerrDelta_hole`, `kerrDelta_hole_eq_zero_iff` (a horizon is half a root of
`z² − λz + q`); `RH.PastExtremal.Step`, `hole_vac`, `Root`, `StrictRoot`; `RH.CMTorus.HodgeRing.holeShape`, `frob`, `Fr`,
`frob_e`, `frob_eb`, `Fr_Hpq`, `root_mul_conj`, `ιMulti_bas_ne_zero`; `RH.FreyStitch.hasse_bound`, `freyAB`,
`reductionMod_freyAB`, `FreyHasGaloisRep`; `RH.CurveZeta.powerSum`, `powerSum_eq`, `count_eq`, `trace_rep_pow`, `frob₁`
(December 25); `RH.LefschetzTau.symTrace`, `RH.RankinPower.symTrace_eq_symSum`; `RH.TauSheaf` (`Sym10Sheaf`, its summand
`symTrace 10 a_E q`); `RH.FrobeniusCount.trace_frobenius_tateModule`, `uroot`, `wroot`; `RH.GluedGenus.HasGaloisRep`;
`RH.GLnPolarized.WeilRoots.InCohomology`; `RH.SerreLaw.weilForm_eq_potential`, `network_bound` (§173).

**Correction to §170.** The trace half of `trace_frobenius_tateModule` was already in the Fermat tree,
`WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub` (`tr(σ | T_ℓ) = #F + 1 − #W(F)` over every finite field),
and `RH.CurveZeta.trace_rep_pow` carries it to every `σⁿ`. §170's proof is a second route; its docstring now says so. And
`no_freyPackage` takes no Galois input (it is unconditional through Beal); `FreyHasGaloisRep` is the hypothesis of
`freyGaloisRep_supersingular` only.

**The proof.**
- **`vacuum_kerrDelta`**, **`vacuum_frobenius`**: `kerrDelta((q+1)/4, √q/2, r) = (r − ½)(r − q/2)`; in `Λ 1`, `Fr 1 = 1` and
  `Fr = q` on `H^{1,1}` (`Fr_Hpq`, `root_mul_conj`).
- **`hole_kerrDelta_complex`**: `Δ(r) = (r − π/2)(r − π̄/2)` over `ℂ`, from `π + π̄ = λ`, `ππ̄ = q`.
- **`trace_sq_lt`**: `a_p² = 4p` gives `p ∣ a_p`, `a_p = pm`, `pm² = 4`, so `m² ≤ 2`, `m ∈ {−1, 0, 1}`, `p = 4`: not prime.
- **`curve_root_pow`**: `s_n = 2 Re πⁿ` and `(Re πⁿ)² ≤ |π|^{2n} = pⁿ`. **`supersingular_edge`**: `s₂(0, p) = −2p`.
- **`count_eq_mass_deficit`**, **`lefschetz_tate_pow`**: `count_eq`; `trace_rep_pow` with `det σ = p`, `det(σⁿ) = pⁿ`.
- **`symTrace_add_two`**: `h_{k+2} = s_{k+2} + q h_k` by two-step induction. **`symStalk_tate`**: `trace_rep_pow` and
  `count_eq` give `tr(σⁿ | T_ℓ) = s_n`. **`sym10_counts`**: five steps of the recursion and five `count_eq`.
- **`Fr_ksClass`**: `ExteriorAlgebra.map_apply_ιMulti`, `frob_e`/`frob_eb` on the two blocks, `AlternatingMap.map_smul_univ`,
  `Fin.prod_univ_add`. **`ksClass_ne_zero`**: the projection killing every `dxᵢ` sends the class to `dy₁ ∧ … ∧ dy_{s+t}`,
  nonzero by `ιMulti_bas_ne_zero`. **`kugaSato_trace`**: `symTrace_eq_symSum` at `π, π̄`.
- **`local_legs`**, **`frey_local_legs`**: `trace_frobenius_tateModule` at the reduction, `apOfModel` unfolded.
  **`leg_degree`**, **`one_degree`**: `uroot_norm`, `wroot_norm`, `Real.log_inv`, `vonMangoldt_apply_pow`,
  `vonMangoldt_apply_prime`.

**What it teaches.** The root is a statement about cohomology degree by degree. The vacuum is `H⁰ ⊕ H²` (its horizons are
half of `1` and `q`), a state is `H¹` (half of `π` and `π̄`), and the point count of the curve is the vacuum's trace less
the state's, four times the mass the state's hole lacks; the supersingular curves are the extremal holes at `q = p²`.
TauSheaf's sheaf has its stalks in the tree: at a curve the `Sym¹⁰` trace is a combination of the Tate module's traces of
powers of Frobenius, of the point counts over `𝔽_{p²}, …, 𝔽_{p¹⁰}`, and of Frobenius on the eleven Kuga–Sato classes of
`E¹⁰`, each nonzero and pure of weight `10`. What is left of TauSheaf's sheaf input is global: the sheaf on the `j`-line and
Weil II for it. Every good prime carries a leg's local data (étale trace and determinant, crystalline slopes, degree
`log p = Λ(p^m)`), so the explicit formula's prime side is a sum over legs, the way it is over the closed points of a curve
over `𝔽_q`.

**Speculative, named.** `LegsGlue W` (`HasGaloisRep 2` for `apOfModel W`): the local legs proved here are its fibres, and
`FreyHasGaloisRep` is the Frey curve's case (`freyHasGaloisRep_iff`). Not written as Lean: `NetworkHodgeIndex`, that the
networks' twisted Gram is the intersection form of Hecke correspondences on the supersingular locus with the vacuum
(Eisenstein) vector as the fibre class removed by the `12/(p − 1)` normalisation, so that the Weil form's positivity is the
limit of finite Hodge indices (§173 gives the decomposition and the inequality from RH); `ShtukaPurity`, that purity at
the archimedean leg of a Maass wave carries to its finite legs (for the waves it is `RamanujanPetersson` restated, since
the archimedean purity is a clause of `RootI`, so it stays a direction, not a statement).

**Triviality.** `vacuum_kerrDelta`, `count_eq_mass_deficit`, `symTrace_add_two`, `sym10_counts`, `local_legs`,
`freyHasGaloisRep_iff` and `one_degree` are algebra or bookkeeping on the tree's theorems: they are the join. Content:
`trace_sq_lt` (the divisibility argument), `curve_root_pow` (the norm bound on powers), `lefschetz_tate_pow` (the
determinant beside December 25's trace), `ksClass_ne_zero` (without it `Fr_ksClass` would be vacuous), `kugaSato_pure`
with Hasse strict.

**Not here.** The sheaf `Sym¹⁰ R¹π_*ℚ_ℓ` and the Kuga–Sato variety; Weil II on the `j`-line; the action of `Gal(ℚ̄/ℚ)` on
`T_ℓ(E_{ℚ̄})` and the gluing of the legs; the curve's count over `𝔽_{pⁿ}` as a strict root at even `n` (it fails at the
supersingular primes); `NetworkHodgeIndex` and `ShtukaPurity` as Lean.

## 178. The flux average and Heilmann–Lieb, joined to the band, 2026-12-28

Tom: "Prove both and join", "Lean for the flux average and Heilmann–Lieb, joined to DoubleWell's band".
`Vendor/Whole/Dec28/Hysteresis/FluxAverage.lean`, `HeilmannLieb.lean`, `RH.FluxAverage`, 29 theorems and 7 definitions,
`#print axioms` (`Axioms.lean`), standard axioms or fewer, built under memguard.

**What was there.** Tom's receipts `intake/raw/thesis_rh/sage/315` (the Brandt networks are ferromagnets, Lee–Yang angles are not
the Satake angles), `316` (Heilmann–Lieb puts every matching root of the level-`p` graph inside `[−2√2, 2√2]`), `317` (Godsil's
cycle expansion `charpoly = Σ_C (−2)^{|C|} μ(G − V(C))`, and the uniform cycle-activity path, which goes complex at 197, 263 and on);
`RH.Condensation.noFlux3Z_eq_avg` (the Yang–Mills box's zero-flux sector is the average over its centre flips);
`RH.ChemicalPotential.ramanujan_iff_imaginary`; `RH.Hysteresis.band_eq`, `ramanujan_one_well`, `edge_lt_photon`;
`RH.Thesis.Framework.Brandt.B167`. No matching polynomial, Heilmann–Lieb or Godsil–Gutman in Lean in the tree or in Mathlib.

**The proof.**
- `mu a L x := Σ_{σ involution fixing ∁L} sign σ Π_{i∈L} (x if σ i = i, −a(σ i, i) otherwise)`. **`mu_erase`**: split by `σ v`;
  `σ v = v` gives `x μ(L − v)` (`filter_fixed`, `term_fixed`), `σ v = u` gives `−a(u, v)a(v, u) μ(L − v − u)` by `τ ↦ swap v u * τ`
  (`swap_mul_mem`, `swap_mul_mem'`, `term_swap_mul`). `mu_neg` by induction; `map_mu` by `map_sum`, `map_prod`.
- **`flux_average`**: `Matrix.det_apply'`, exchange the sums; for an involution the flux squares away (`prod_flip_involution`, by
  `Finset.prod_ninvolution` with `σ` itself); for any other permutation some `i₀` has `σ(σ i₀) ≠ i₀`, the edge `{σ i₀, i₀}` is used
  once, and reversing the flux on it negates the term (`sum_noninvolution`, by `Finset.sum_ninvolution`).
- **`halfPlane`**: strong induction on `L`; by `mu_erase` the ratio `μ(L)/μ(L − v)` is `z − Σ_u a(u, v)²/(μ(L − v)/μ(L − v − u))`,
  and `Im(1/w) < 0` when `Im w > 0`. **`real_roots`**: the other half-plane by `starRingEnd ℂ` and `map_mu`.
- **`bound`**: strong induction; at a vertex with at most `k` neighbours the ratio is at least `x − k/√k ≥ √k`, at any vertex at least
  `x − (k + 1)/√k > 0` (`k ≥ 1`). **`root_bound`** with `mu_neg`.
- **`no_hole`**: `flux_average` over `ℂ`, `real_roots`, `map_mu` with `Complex.ofRealHom`, `root_bound` at `k = q`, and
  `ramanujan_one_well`. `pos_above_edge`, `band_free` (with `band_eq`), `no_condensate` (with `edge_lt_photon`).
- `brandt167_deg`: every class of `B₂(167)` has at most three neighbours (`decide`); **`brandt167_no_hole`**.

**What it teaches.** Strong coupling, every flux averaged, is the monomer–dimer gas, and its Lee–Yang theorem, Heilmann and
Lieb's, keeps every root at or below the edge where the hole's well is born: averaged over the fluxes a network holds neither a
condensate nor a metastable hole, with no arithmetic input. Both can only come from the cycles, the zero-flux sector. In the
chemical-potential reading (`ramanujan_iff_imaginary`) the flux is an imaginary potential through each cycle; the average over it is
what the Yang–Mills box calls its zero-flux sector. Numerically (not in Lean): on the gauge-coupling path from this average to the
network, a bias `w` on every link, the polynomials stayed real-rooted at 167, 197 and 263, where the uniform cycle activity of
receipt 317 does not, and only the condensate left the band, crossing `2√2` at `w ≈ 0.78`, `0.80`, `0.775`. Of the flux sectors
themselves, 136 of 256, 432 of 512 and 3024 of 4096 lie wholly inside the band.

**Triviality.** `flux_average` is the expectation of a determinant over independent signs, `mu_erase` a bijection of involutions,
`halfPlane` and `bound` Heilmann and Lieb's induction. What is not put in: that the strong-coupling average of a network over its
fluxes is this polynomial, and that its root bound is the lower edge of the hysteresis band.

**Not here.** Real-rootedness along the gauge-coupling path (Marcus, Spielman and Srivastava's interlacing families), which would give
a flux sector wholly inside the band for every network; weighted multigraphs (the symmetrized Brandt operator, whose bound needs the
weighted degree); the zero-flux network, whose second root at the edge is Eichler–Deligne.

## 179. The primes' potential, one function, 2026-12-28

Tom: "Prove the single V(w)". `Vendor/Whole/Dec28/SerreLaw/WeilJoin.lean` (§173's file), 11 theorems and 2 definitions more,
7 more with `#print axioms`, standard axioms, built under memguard.

**What was there.** §173's `weilForm_eq_potential` (`W_x(g) = archPart g + E(g/Φ) − Σ_n (Λ(n)/√n) ∫ g² (Φ(w + log n) + Φ(w − log n))/Φ(w)`);
§169's `phi_le_bound`, `phi_tail` and the step `Λ(n)/√n ≤ log n ≤ n` of `summable_primeEdge`; Mathlib's
`integral_tsum_of_summable_integral_norm` and `IsCompact.exists_isMinOn`.

**The proof.**
- **`phi_exp_bound`**: `Φ(t) ≤ D e^{−k|t|}` for every `t`, with `D = C + B e^{kT}`: the tail beyond `T`, the bound `B` inside.
- **`primePot_le`**: on `|w| ≤ R`, `|w ± log n| ≥ log n − R`, so `Φ(w ± log n) ≤ D e^{3R} n^{−3}`; `Φ ≥ m > 0` on `[−R, R]` (its
  minimum on a compact set); `Λ(n)/√n ≤ n`. So each term is at most `(2D e^{3R}/m) n^{−2}`, uniformly in `w`.
- **`summable_primePot`**, **`primePotential_nonneg`**, **`primePotential_even`**: `V(w)` converges at every point, is `≥ 0`, and
  `V(−w) = V(w)` by the evenness of `Φ`.
- **`tsum_integral_primePot`**: for `g` continuous and supported in `[−R, R]`, `∫ ‖g² · term_n‖ ≤ K n^{−2} ∫ g²`, so the sum over
  `n` passes under the integral: `Σ_n (Λ(n)/√n) ∫ g² (Φ(w + log n) + Φ(w − log n))/Φ(w) = ∫ g² V`.
- **`weilForm_eq_primePotential`**: `W_x(g) = archPart g + E(g/Φ) − ∫ g(w)² V(w) dw` for every window. **`rh_iff_potential`**: RH iff
  `∫ g² V − archPart g ≤ E(g/Φ)` on every window; **`potential_bound`** from `RH.riemann_hypothesis`.

**What it teaches.** The Weil form of a window is `archPart + (jump energy) − ⟨g, V g⟩`: two positive kinetic terms, the
archimedean form and the networks' Hecke jump energy, against one attractive potential `−V`. `V` is a lattice of sites at
`± log n`, weighted `Λ(n)/√n`, each site the kernel moved there and divided by the kernel. RH on windows is stability of this
one-particle Hamiltonian: no window has negative energy. The two prime terms are large and cancel: `E(g/Φ) − ∫ g² V =
−2 primeComb x g` exactly (`primeEnergy_eq`), with no `Φ` left. Reading, not proved: the sites `log n ≈ |w|` dominate `V(w)`,
which grows like `Φ(0)/Φ(w)`, so like `e^{π e^{2|w|}}`, and the jump energy of `g/Φ` carries the same growth; the networks deliver
the one large positive term, and the comb is what is left between it and the potential.

**Triviality.** `V` is a genuine function, the swap is a theorem (summable integral norms), and `weilForm_eq_primePotential` is
an identity; read back through `primeEnergy_eq` it is the Weil form's own `archPart − 2 primeComb`, the comb written as a
difference of two positive terms. `rh_iff_potential` restates `StabilityHypothesis` through it. `potential_bound` is RH read on
the potential.

**Not here.** Continuity of `V` (locally uniform convergence, from the same bound), the growth of `V` above, and a bound of
`∫ g² V` by `archPart g + E(g/Φ)` that does not pass through RH.

## 180. `(1 + √−7)/2` from a 2-isogeny: the `sorry` of `hasse_3375` is gone, 2026-12-28

From §174's first item, whose argument was found by reading the tree. `Vendor/Whole/Dec28/SqrtNegSeven/{SqrtNegSeven, Cm7Split}.lean`,
17 new theorems, 12 with `#print axioms`, standard axioms, built under memguard; `RH.ClosedPolynomial.hasse_3375` and
`ssRootsTwo_eq_coins` print `propext`, `Classical.choice`, `Quot.sound`.

**What was there.** `hasse_3375_of_sqrtNegSevenEnd` (2026-12-24) with one hypothesis, a rational `γ` on `y² = x³ − 35x − 98` with
`γ ∘ γ = [−7]`; `cm7_supersingular`'s 7-isogeny, whose square was never computed; `cm8_alpha`'s pattern (Vélu at a 2-torsion point,
then a scaling); the Fermat tree's degree form `d` with `q_charPoly` and `d_eq_zero`; `WeilPos.eq_intCast_or_trace_sq_lt`.

**The proof.**
- **`cm7_omega`**: `x³ − 35x − 98 = (x − 7)(x² + 7x + 14)`. At `(t, 0)`, `t² + 7t + 14 = 0`, Vélu's quotient is
  `y² = x³ − 35u⁴x − 98u⁶` with `u² = 2 + t`, the curve scaled by `u`. So `ω` is a rational endomorphism with
  `(2 + t)(x − t) x(ωP) = x(x − t) − 7(3t + 11)`.
- **`cm7_omega_deg`**: that fraction is in lowest terms (`7(3t + 11) ≠ 0`, the norm of `3t + 11` is 16), so `deg ω = 2`.
- **`cm7_omega_charPoly`**: `ω² − sω + 2 = 0` for an integer `s`; `ω` is no integer, since `2 ≠ r²`, so `s² < 8`; `ω` carries `(7, 0)`
  to `(−7 − t, 0)` and fixes that point, so at `(7, 0)` the relation reads `(1 − s)(−7 − t, 0) = 0` and `s` is odd. So `s = ±1`.
- **`exists_cm7_omega`** (`±ω` has `ω² + 2 = ω`), **`exists_cm7_sqrt_neg_seven`** (`γ = 2ω − 1`), **`sqrtNegSevenEnd`**.
- **`cm7_ordinary`**, `cm28_ordinary` (along the 2-isogeny at `(14, 0)`), **`deuring_criterion_neg3375`**,
  **`deuring_criterion_16581375`**, `hasse_cm7_iff`, **`hasse_f3375_iff`**, then `hasse_3375` in place.

The part of `Dec24/SorryFill/Hasse3375.lean` that does not mention `ClosedPolynomial` moved, names unchanged, to `Cm7Split.lean`, which
`ClosedPolynomial.lean` imports.

**What it teaches.** The square root of `−7` is not where to start: the curve's own endomorphism is the 2-isogeny, of degree
`N((1 + √−7)/2) = 2`, and no composition of maps has to be computed. A degree, a positivity and one point of order 2 fix the
quadratic relation. All five discriminants of class number one on rungs 1 and 2 (`−4, −8, −7, −16, −12`) and rung 3's `−28` now have
Deuring's criterion in both directions, and the count of supersingular roots of `Φ₂(X, X)` is the coin formula at every prime
`q ≥ 5`, `q ≠ 7`, with no certificate. Reading, not proved: `t² + 7t + 14` has two roots, so the curve has two such
2-isogenies to itself, `ω` and its conjugate, which is the double root `(x + 3375)²` of `phi2_diag`; the third 2-torsion point
`(7, 0)` is the kernel of the step to `j = 16581375`.

**Triviality.** `ω` is an explicit nonconstant map, its relation is proved at every point, and both sides of `hasse_f3375_iff` occur
(`q = 11`: `−7 ≡ 2²`, ordinary; `q = 5`: `−7 ≡ 3`, no square, supersingular).

**Not here.** That the coin formula is the trace of the Brandt matrix `B₂` at every prime level (`trace_eq_ssRoots_q` has it at the 58
certified levels); the level-`N` `HeckeMatch` statements of §8's list.

## 181. The two uniform bounds of `ContinuumCore`: one is a theorem, the other is about the vacuum, 2026-12-28

From §174's third item. `Vendor/Whole/Dec28/CircleTime/{WordEnergy, VacuumDominates, FieldModulus, CouplingFloor}.lean`, `RH.GravityLaw.CircleTime`, 49 theorems, 33 with `#print axioms`,
standard axioms, built under memguard. `ContinuumCore T` is **not** proved.

**What was there.** `insertion_energy` (one exponential, any `n`, any coupling), `act_energy_static` (the same induction in real time), `exists_of_coeff`, `heat_hasSum`, `insertion_near_line`,
`res_nonneg'` and `heatN_nonneg` (positivity, uncoupled tables), `exists_kernel`, `core_coupling_bounded`; the paper argument of `notes/ManyPoints.verify.md` §5a.

**In Lean.**
- **`heat_energy`**: `e^{−t(H − E₀)}` keeps the form domain and does not raise the energy above the lowest one. **`word_energy`**: with slopes at most `C_v S_n`, `(n + 1) · enN(word w) ≤ S_n² E_w` for
  every `n` and every coupling. **`time_modulus`**: `|K_n(w, t w) − K_n(w, w)| ≤ t (g_n S_n)² E_w/2L`.
- **`uniformTime_of_normalised`**: `UniformTime` for slopes at most `C/g_n`, at any positive couplings. **`uniformTime_of_slope`**: for bounded slope and `0 ≤ g_n ≤ G`.
- **`word_le_vac`**: `|word w| ≤ |vac|` almost everywhere, for every word, every `n`, all couplings and insertions, from **`heat_nonneg`** (the coupled evolution is positive) and its kernel.
  **`uniformField_iff_vacuum`**: so `UniformField` says only that `⟪vac, e^{iΦ(h)} vac⟫ → 1` as `h → 0`, uniformly in `n`.
- **`not_uniformField_const`**: `UniformField` does **not** survive for slope alone: the insertions `A n v = n` have slope `0`. **`uniformField_of_gap`**: with the vacuum mean subtracted
  (`centre`, which keeps the slope) and a uniform gap `γ` it does: `‖(e^{iΦ(h)} − 1) word w‖² ≤ (2L (g_n C)²/γ) sup|h|²` (`field_modulus`).
- **`continuumCore_of_gap`**: `ContinuumCore T` from positive couplings, centred insertions of slope at most `C/g_n`, `CircleUniformGap`, and `SpeedOne` and `Interacting` in every limit.
- **`still_of_tendsto_zero`**: where `g_n S_n → 0` every limit stands still, so it has neither `SpeedOne` nor `Interacting`. **`pinned_of_slope`**: insertions of bounded slope inside `ContinuumCore`
  have `0 < c ≤ g_n ≤ G`; **`critical_of_slope`**: and a lattice gap at most `B/(n + 1)` with `g_n⁻⁴` in a compact set of positive numbers.

**What it teaches.** One estimate decides both ways. The smearing pays `1/n`, the rate is `g_n² n`, and what is left is `(g_n S_n)²`: bounded, the limit is continuous in time; tending to zero, it does not
move. So the slope `1/g_n`, the field in units of the coupling, is the one scale at which the time is neither lost nor torn, and it is the scale Root II's `Normalised` asks for the Gowdy lattice. The second
bound was never about words: the evolution is positive and fixes the vacuum, an exponential is a phase, so every word lies under the vacuum and the vacuum's fluctuation is the only one there is. The
gap that gives `Clustering` bounds that fluctuation, so one input, the gap, now gives two clauses. What is left of `ContinuumCore` is what the limit is, not whether there is one.

**Triviality.** `heat_energy`, `heat_nonneg` and `centred_phase_le` hold for any such operator; the lattice enters through `insertion_energy` with `smear_cost`, `insertion_near_line` and the uniqueness of
the vacuum. The hypotheses of the two bounds can be met with nothing assumed (`bounds_at_weak`, constant `g` with `g⁻⁴ ≤ epsStar T`), where every limit is trivial (`factorises_of_gap_top`). Whether
anything meets the hypotheses of `continuumCore_of_gap` is not known.

**Bounded slope cannot serve the target.** A paper argument when this section was written; in Lean since the same day, §185: no couplings and insertions of bounded slope satisfy the clauses, so the
theorems of `CouplingFloor.lean` about them have no instance; with slopes `C/g_n` the couplings tend to `0`. If the gap is uniform too, `field_modulus` makes every field of fixed slope a number in the
limit: only fluctuations of the size `g_n` are left.

**Still open in `ContinuumCore`.** `SpeedOne`; `Interacting`; `Clustering`, which follows from a uniform gap, at couplings outside the window of `gap_small`. **Not here:** Root II, whose coupling depends on
the time.

## 182. Steiner's theorem in the kernel: a cycle with one run of odd steps is `1 → 2 → 1`, 2026-12-28

Tom: "how compute heavy is it", "with sage", "do it lets see". `Vendor/Whole/Dec27/Collatz/OneRunSteiner.lean`, 38 theorems and
`logRatio`, 14 with `#print axioms` (`Axioms/OneRunSteiner.lean`), standard axioms, built under memguard (32 s for the module).

**What was there.** §175 (`OneRunPrime`): a one-run pattern is a cycle exactly when `2^{k+l} − 3^k ∣ 2^l − 1`, which forces
`2^{k+l} − 2^l < 3^k < 2^{k+l}`. `CycleCircuit`: `Circuit`, `circuit_steiner`, `circuit_three_lt`, `circuit_linear`, and the
two-log bound `circuit_run_le` (`k ≤ 1.7·10¹³`). `FiveLevels` (§171): the line of slope `log₂ 3` meets `ℤ²` only at `0`
(`slope_line`, `logForm_eq_zero_iff`), the qualitative form of what is needed here. Mathlib: `Real.hasSum_log_one_add_inv`,
`Real.log_two_gt_d9`. Searched for convergents of `log 3/log 2`, best approximation, Legendre's theorem and digit bounds of
`log 2` past nine places: none in the tree.

**The proof.** (1) `log 2` from 34 terms and `log (3/2)` from 24 terms of `log (1 + 1/a) = Σ 2/(2j+1) (2a+1)^{−(2j+1)}`, the tail
bounded by a geometric series (`log_series_bounds`): 36 digits each, so `α = log 3/log 2` to `10⁻³⁴` (`logRatio_bounds`).
(2) **`best_approx`**: if `p'q − pq' = ±1` and `α` lies between `p/q` and `p'/q'`, then for `0 < k < q'` and any `r`,
`|r − kα| ≥ |p − qα|`. Write `(r, k) = a(p, q) + b(p', q')` in that basis of `ℤ²`; `k < q'` forces `a ≠ 0` and `ab ≤ 0`, and
`p − qα`, `p' − q'α` have opposite signs, so the two terms of `r − kα` add in absolute value. (3) The 29 convergents
`p_m/q_m` of `α`, `q₂₈ = 52449289519716 > 1.7·10¹³`; for `q_m ≤ k < q_{m+1}`, `best_approx` at `(p_m, q_m)`, `(p_{m+1}, q_{m+1})`
gives `|r − kα| ≥ |p_m − q_m α| > 3/2^{c_m}` (`steiner_case_m`, `m = 4 … 27`). (4) The bits give `0 < (k + l) − kα < 3/2^k`
(`bits_real`, from `log x ≤ x − 1`); for `13 ≤ k` this is below the convergent's error, for `2 ≤ k ≤ 12` a finite check
(`small_no_bits`). So **`no_leading_ones`**: for `2 ≤ k ≤ 1.7·10¹³`, `3^k` never begins with `k` ones in binary; with
`circuit_run_le` above, **`steiner`**: every circuit is `n = 1`, `k = 1`, `l = 1`. **`one_run_no_cycle`** and
**`one_run_failing_prime_all`**: every one-run pattern but `(k, l) = (1, 1)` has no whole-number cycle, and when it contracts its
loop modification has a leg.

**What it teaches.** The one-run cycle test at every prime of the gap is one inequality on `log₂ 3`: `k log₂ 3` would have to sit
within `3/2^k` of an integer from below. `best_approx` is the lattice of §171 made quantitative: the points of `ℤ²` nearest the line
of slope `α` are the convergents, two adjacent ones form a basis of `ℤ²` (a `GL₂(ℤ)` change of basis, as in the eigenlattice of
§147), and nothing between them comes closer. The convergents' errors shrink like `1/q_{m+1}`, polynomially in `k`, while the
bits ask for `2^{−k}`: the two-log bound handles large `k` by the same comparison in general form (`|k log 3 − r log 2| ≫ k^{−C}`),
and the 29 convergents handle the rest exactly. Ones in binary, primes of the gap, and the closeness of the slope line to `ℤ²` are
one condition.

**Triviality.** `steiner` is not vacuous: `Circuit 1 1 1` holds (`1 → 2 → 1`); `one_run_failing_prime_all` applies to every
`(k, l)` with `3^k < 2^{k+l}` other than `(1, 1)`, e.g. `(2, 2)`. The convergent data are inputs checked by `norm_num`, the
36-digit bounds are proved from the series, and `best_approx` and the large-`k` bound are proofs, not data. **Not here:** cycles
with two or more runs of odd steps.

## 183. Alpöge and Sussman's cube bound bounds the finite-size correction: `SmallExcess` up to its constant, 2026-12-28

From the reading of their `FiniteSizeComparison` and `ScaleLimits` against `SmallExcess` (Tom: "Finite-size first", "Read their
FiniteSizeComparison and ScaleLimits against SmallExcess; no new Lean yet", then "I think we can massage that into our framework").
`Vendor/Whole/Dec28/BoundedExcess/BoundedExcess.lean`, `RH.CubeExcess`, 9 theorems with `#print axioms`, standard, built under memguard.

**The source.** `github.com/ethanwsussman/QFT` at `d4fb85792c77f6ee6948da85433e9ea25e289ece`, `YM4_general_v1`: Alpöge and Sussman's Lean
construction of four-dimensional lattice Yang–Mills in the continuum, for every compact connected simple gauge group (Lean v4.37.0,
Mathlib `b19a33db`; by their own account written by language models under their supervision). Read: every statement of
`Ultraviolet/ScaleLimits` (8 files) and `Ultraviolet/FiniteSizeComparison` (15), and of `RectangularTori/{UVBulk, UVCompactBulk,
UVCube, UVCompactWeights, UVRectangle}`; no proof read, nothing built.
- `ScaleLimits` has no statement on the free energy: cumulants of the smeared action density against their free values, the
  calibrated running coupling (`CalibrationFlow`, `passage_slope`), and uniqueness of the short-distance limit.
- `FiniteSizeComparison` compares those cumulants on nearby rectangular tori. Its one free-energy input is `HasBulkBounds`
  (`log Z(s) − p·vol(s) ∈ [log z_min, 0]` on all nearby rectangles), supplied by `CubeBound` ⟶ `matchedBulk_of_passage` ⟶
  `MatchedBulk` ⟶ `cut_bulk`.

**The join.** Their `CubeBound` on our `boxZ` is `CubeBoundAt N β K q n₀ n₁ ℓ`; their action is ours (`1 − Re tr U/d` against `plaq`).
The free energies cancel in it, so letting the larger torus grow gives `torusExcess N β (nℓ) ≤ K n⁴` (`torusExcess_le_of_cubeBoundAt`).
At their passage of a level `P` the constant is `C(1 + log P)` and the side is `e^{oneLoop·β}` up to factors that do not grow
exponentially (their `passage_slope`; read, not Lean), which `PassageCubeBound` takes as its hypothesis: then `BoundedExcess N c D` at
every large `β` (`boundedExcess_of_passage`). Placed against the tree: `D < 1/1280` gives the gap (`uniformGap_of_boundedExcess`);
otherwise at each large `β` the gap holds or the correction lies in `[1/1280, D]` (`window_of_boundedExcess`, `window_of_passage`).

**What it teaches.** Their renormalisation group gives `SmallExcess` in every respect but the size of the constant: the right quantity,
the right torus (side `e^{cβ}` for `c` above the one-loop constant), uniform in `β`. The tree's own bound on that quantity was `12βL⁴`
(`torusExcess_le_trivial`); theirs is a constant per renormalisation block. What is left is to take the bounded correction at the
passage scale below `1/1280`, which by `torusExcess_dichotomy` is the gap: it needs tori many correlation lengths across, beyond the
floor where their flow stops, and their bound grows like `n⁴` with the coarse side. The short-distance half is theirs; the
long-distance half is all of what is open.

**Triviality.** `CubeBoundAt` alone holds with `K = 12βℓ⁴` (`cubeBoundAt_trivial`), so the hypothesis is the uniformity of `K`;
`BoundedExcess` is not trivially true, since the lattice alone gives only `12βL⁴`.

**Not written.** That their `cubeZ` at `SU(N)` is our `boxZ` (the measure identification, as `RH.OpenaiLawBridge` did for OpenAI's
law), and so `PassageCubeBound` from their theorem; their proof of `CubeBound` and its hypotheses (`HasExpansion`,
`MirrorComparison`); the chessboard `RatioBound` that `pressure_at_mirrors` also returns.

## 184. Their `cubeZ` at `SU(N)` is our `boxZ`: the cube bound needs no translation, 2026-12-28

From §183's "Not written" (Tom: "Identify cubeZ with boxZ", "Write the measure identification on our side first; leave their proofs
unported"). `Vendor/Whole/Dec28/BoundedExcess/TheirLattice.lean`, `RH.CubeExcess.Theirs`, 9 theorems with `#print axioms`, standard,
built under memguard.

**Restated, not ported.** From `github.com/ethanwsussman/QFT` at `d4fb857`, `YM4_general_v1`: `Wilson.GaugeModel`, its Borel
σ-algebra, `Site`, `Field`, `Face`, `energy` and `law` from `Challenge.lean`, and `specialGroup` from
`Solution/GaugeGroups/SkewHermitianExponential.lean`, word for word (a diff of the normalised text against their files, this pass);
`haar`, `action`, `haarField`, `bare`, `cubeZ` as their `Solution` files define them, read on the model (`S.model`, which their
`traceModel_eq_model` makes `S.traceModel`). `suModel N d c` is `traceModel` for their `specialUnitaryDatum N`: carrier
`specialGroup N`, trace `Re tr U / N`; the two numbers `lieDim` and `adjointCasimir` enter neither `law` nor `cubeZ`. The cone of
their `CubeBound` (measured the same day: 794 of their 822 modules, behind `continuum_and_mirrors`; Lean v4.37.0 against our
v4.33.1, Mathlib 3,323 commits apart) is not ported.

**The identification.** Our `SUN N` and their `specialGroup N` are the same matrices (`toSpecial`), and the two Haar probability
measures are the one Haar probability measure of the group (`map_sunHaar`); on links `latticeHaar` goes to `haarField`
(`measurePreserving_fieldEquiv`); their plaquette is `plaquetteHolonomy` and their face sum is our double sum (`sum_face`,
`bare_fieldEquiv`). So `cubeZ (suModel N d c) β L = wilsonPartitionFunction N L β = boxZ N β L L L L`
(`cubeZ_eq_wilsonPartitionFunction`, `cubeZ_su_eq_boxZ`, with `RH.OneBox.boxZ_wilson`). Their `CubeBound` at one coupling and block
scale is then `CubeBoundAt` (`cubeBoundAt_iff_theirs`, for a positive floor and scale, which theirs are), and their bound at the
passage gives `BoundedExcess` (`boundedExcess_of_theirs`).

**What it teaches.** The two constructions are one lattice: the same sites, the same plaquette orientation, the same action
`1 − Re tr/N` with no factor of `N`, the same Haar measure. Everything their renormalisation group proves about `cubeZ` at `SU(N)` is a
statement about `boxZ`. Between their `CubeBound` and our bounded finite-size correction there is now only their proof of it and the
reading of their passage scale.

**Triviality.** Not definitional: the two integrals are over different types with different Haar measures, summed in different orders,
and they meet through the uniqueness of Haar measure on a compact group. `law_eq` is definitional and only records that `cubeZ`
normalises `law`.

## 185. Insertions of bounded slope are refused by `SpeedOne`; with slopes `C/g` the coupling runs to zero, 2026-12-28

From §181's paper paragraph; Tom: "Prove it in Lean". `Vendor/Whole/Dec28/CircleTime/{OnePoint, Spectrum, LinearField, Arcs, Rest, SlopeRefused}.lean`, `RH.GravityLaw.CircleTime`, 111 theorems, 29 with
`#print axioms`, standard axioms, built under memguard. `ContinuumCore T` is neither proved nor refuted.

**What was there.** The argument on paper, in the limit space with its spectral measure (`notes/ManyPoints.verify.md`, second pass items 1 to 6, third pass §5b); `height_QN` (the walls pay for the height at each
point), `dist_I_sq_le_im`, `phase_form`, `bump`, `circDist`, `RealTime.unique`, `insertion_near_line`.

**In Lean.**
- **`not_coreAt_of_slope`**: insertions whose slope is bounded in `n` never satisfy the clauses of `ContinuumCore`, at any couplings. **`coreAt_tendsto_zero`**: with slopes at most `C/g_n` the clauses force
  `g_n → 0`. Both from **`refused_along`**: no limit along lattices with `0 < c ≤ g ≤ G` and slopes at most `C/g` has `SpeedOne` and `Clustering`.
- **`height_moment`**, **`fourth_moment`**: the mean of `y²` at one point in the vacuum is at most `(1 + g⁻⁴/π²) e₀/4π²` for every `n`, so `f(z_i) vac` has a norm bounded in `n` when `g ≥ c`.
- **`lattice_realTime`**: the lattices' correlations converge at every **real** time, for all words: one modulus of continuity on the closed half plane, from the energy of the words.
- **`im_tendsto`**: `Im ⟪Φ(h) vac, e^{iτH} Φ(k) vac⟫ → 0` inside the light cone: `SpeedOne` read to second order in the exponentials (`comm_abstract`: the first order cancels exactly).
- **`rest_limit`**: so `Φ(h) vac` is at rest in the limit. **`fld_tendsto`**: and by `Clustering` it tends to `0`.

**The argument.** Cut the circle into arcs of width `w`. In the time `w` only neighbouring arcs can fail to commute. A piece of the field has norm at most `3 B w ‖f(z_i) vac‖`, and it moves by that times `ρ`,
`ρ` the part of the one-point state with energy near `1/w`. There are `L/w` arcs with at most seven neighbours each, so the commutator of the whole field with itself is at most `w ρ`. The scales
`w, w/q, w/q², …` share one state of norm at most `√(1 + M)`, so `ρ` is small at one of them (`sum_scales_le`), and a commutator that is small against the time leaves the state at rest
(`still_of_integral`). No limit space, no spectral measure and no momentum is used.

**What it teaches.** A sharp light cone is paid for at one point. If the field at a point has a finite norm, its commutator across a time `w` lives on an arc of width `w` and is smaller than `w`; an equation
of motion needs it to be of the size `w`. So a signal at speed one needs a field whose size at one point grows with the number of points, as a free massless field does like `log n`. The table lets no observable
of bounded slope grow, because its walls bind the height to the energy. Only the coupling can: `f/g_n` with `g_n → 0` has size `1/g_n`. So in this class the target forces the neighbour coupling `g_n⁻⁴ → ∞`: `ContinuumCore`,
if it holds with slopes `C/g_n`, holds at the end of the coupling line that is farthest from the window `ε ≤ epsStar T` where the gap is known. Reading, not proved: it is what `Z_zero_normalised` says of the
Gowdy lattices of Root II, whose normalised slopes `C/√(ħZ)` force `Z → 0`.

**Triviality.** `Spectrum.lean` and `Arcs.lean` are about a list of energies and about a circle. The table enters in `fourth_moment` (its walls), the lattice in `phase_form` (the energy of the field is a sum over the
points) and the translation. The hypotheses of `refused_along` other than `SpeedOne` and `Clustering` can be met (`bounds_at_weak`). It does not speak about insertions with no bound `C/g_n` on the slope, which
`ContinuumCore` allows.

**Still open in `ContinuumCore`.** `SpeedOne`, `Interacting` and `Clustering` at couplings `g_n → 0` with slopes that grow; there `UniformTime` holds for slopes `C/g_n`, and `UniformField` from a uniform gap. **Not here:** a
gap uniform in the number of points in physical units as `g_n → 0`.

## 186. Their cube bound is the two-cube defect: a small constant gives a gap of fixed size per passage block, 2026-12-28

From §184 and what it wires to (Tom: "whats the big take away here and wiring to the open parts", "wire it up cheif").
`Vendor/Whole/Dec28/BoundedExcess/CubeGap.lean`, `RH.CubeExcess`, 5 theorems with `#print axioms`, standard, built under memguard.

**The join.** `RH.DefectClimb.TwoCubes` (2026-12-27) put the one-box criterion on cubes, `cubeDefect N β L = 16 log Z(L⁴) − log Z((2L)⁴)`,
with `blocked_gap` (a cube defect below `u < 1/80` on the sides `bP`, `2bP` gives the ratio `e^{−m/b}`, `m = −log(80u)/P`, on every
side `≥ 2bP`), and recorded that at weak coupling "nothing bounds `16 log A − log B`". Their cube bound at `m = 2n` is that number:
`cubeDefect N β (ℓn) ≤ 16 K n⁴` (`cubeDefect_le_of_cubeBoundAt`), with no infinite-volume limit. So `K n⁴ < 1/1280` gives the gap with a
mass `−log(1280 K n⁴)/n` per block of `ℓ` sites (`gap_of_cubeBoundAt`), and with one `K` at every large `β` the mass per passage block
does not depend on `β` (`gap_of_passage`, `uniformGap_of_passage_small`, `gap_of_theirs`).

**What it teaches.** The threshold is the one found before, `K n*⁴ < 1/1280`, but what comes out is stronger. The passage block is the
length at which their running coupling reaches a fixed level, a fixed physical length (their `passage_slope`; read, not Lean), so the
mass is fixed in physical units as the spacing goes to zero: a small enough constant in their cube bound would give the continuum gap
itself, not a lattice gap at each `β`. The two halves of the problem meet in one number: their renormalisation group bounds it, the gap
needs it below `1/1280`.

**Corrected.** §183 and the answer before this pass guessed that `DefectClimb`'s `totalExcess` is `torusExcess` summed. It is the flux
free energy along Migdal–Kadanoff bond moving (`excess_is_flux_energy`), an inexact blocking their bound does not reach. The
exact-blocking statement of `DefectClimb` is `TwoCubes`, joined here.

**Triviality.** `cubeDefect_le_of_cubeBoundAt` is the hypothesis at `m = 2n`; `gap_of_cubeBoundAt` is `blocked_gap` after it. The content
is that the two numbers are one, and the uniform mass per block at the passage.

## 187. Simons's theorem in the kernel: a cycle with two runs of odd steps is `1 → 2 → 1` twice round, 2026-12-28

Tom: "yeah go for it" (after Steiner, §182). `Vendor/Whole/Dec27/Collatz/TwoRunSimons.lean`, 42 theorems and 4 definitions, 18 with
`#print axioms` (`Axioms/TwoRunSimons.lean`), standard axioms (317 s for the module).

**What was there.** §105 (`CycleTwoRuns`): `TwoRun`, the two run equations `2^{k₁}(2^{l₁} b + 1) = 3^{k₁}(n + 1)` and its mirror,
`3^m < 2^K`, `K ≤ 2m + 1`, and from the two-log floor `K ≤ 1.1·10¹⁴` (`tworun_bound`), with the uniqueness left open. §103
(`CycleCircuit`): `odd_run_dvd`, each run starts at `−1 mod 2^k`. §182 (`OneRunSteiner`): `logRatio_bounds`, `best_approx`,
the convergents. §158, §147: `cycle_iff_den_one`, `loop_legs_eq_den`.

**The proof.** Write `G = 2^K − 3^m`. (1) The run equations are linear in the starts; solved, `G (n + 1) = 2^{k₁+l₁+k₂}(2^{l₂} − 1)
+ 3^{k₂}2^{k₁}(2^{l₁} − 1)` and the mirror for `b + 1` (`tworun_gap_mul`). With `n + 1 ≥ 2^{k₁}`, `b + 1 ≥ 2^{k₂}`:
`G 2^{k₁} < 2^K + 3^{k₂}2^{k₁+l₁}` and `G 2^{k₂} < 2^K + 3^{k₁}2^{k₂+l₂}`. Since `3^m < 2^K`, one circuit contracts, say
`3^{k₂} < 2^{k₂+l₂}`; then the first gives `G 2^{k₁} < 2·2^K` and the second, with `3^{k₁} ≤ 4^{k₁}`, gives
`G 2^{k₂} < 2^{k₁+1}2^K`; squaring the first and multiplying, **`tworun_cube`**: `G³ 2^m < 8 (2^K)³`. (2) From the cube,
`2^K < 2·3^m` once `m ≥ 6` (`tworun_two_lt`), and for `m ≥ 22`, `G ≤ 2^K/40`; with `Λ = log(2^K/3^m) ≤ G/3^m`:
`0 < K − mα ≤ (3/2) G/2^K`, so `(K − mα)³ 2^m < 27` (**`tworun_real`**). (3) `best_approx` at the convergents `q₄ = 12`, …,
`q₂₉ = 431166034846567`: below `q_{j+1}`, `|K − mα| ≥ |p_j − q_j α| ≥ E_j` with `E_j³ 2^{c_j} ≥ 27` (`c₄ = 22`, `c₅ = 41`,
`c₆ = 53`, then `200`), so no `m` in `[22, 1.1·10¹⁴]` (`tworun_no_window`). (4) For `m ≤ 21` the kernel evaluates every split:
the divisibility `G ∣ A` and the two start bounds hold only at `(1, 1, 1, 1)` (`tworunCheck_eq`, `tworun_small_check`).
**`tworun_simons`**: every two-run cycle is `n = 1`, `k₁ = l₁ = k₂ = l₂ = 1`. **`two_run_failing_prime_all`**: every other
contracting two-run pattern has a leg (through `legs_nonempty_of_no_cycle`, which holds for every pattern).
**`le_two_runs_trivial`**: with Steiner, a cycle with one or two runs is `1 → 2 → 1`.

**What it teaches.** The one-run bound `G ≤ 2^l` came from one start; with two runs each start bounds the gap only against the
other circuit, and an expanding circuit can hide a short run. The product of the two bounds removes the split: whichever circuit
contracts, `G/2^K < 2^{1−m/3}`. So two runs are again a single inequality on `log₂ 3`, exponentially small in the number of odd
steps, against convergents whose errors fall only like `1/q`. The exponent drops from `m` (one run) to `m/3` (two runs). For `r`
runs the same product loses more, §110's bound grows like `9^r`, which is why the argument goes run count by run count.

**Triviality.** `tworun_one` is a `TwoRun`, so `tworun_simons` is not vacuous; `two_run_failing_prime_all` applies to every
contracting `(k₁, l₁, k₂, l₂)` other than `(1, 1, 1, 1)`, e.g. `(2, 2, 1, 1)`. The cube and real bounds are proofs; the convergents
are Sage's, checked by `norm_num`; the small range is the kernel's evaluation of a Boolean. **Not here:** three or more runs.

## 188. The ceiling on a twist's current was in the math; with colours the field carries its tails are Gaussian, 2026-12-28

Tom: "you sure we have this just in the math just look for it". `Vendor/Whole/Dec28/CarriedColour/{Carry, Speed, Ceiling, Lattice}.lean`, `RH.CarriedColour`, 13 statements with `#print axioms`, standard, built under memguard.

**Corrected.** The answer before this pass said that a ceiling of size `1/β` on the fluctuations a twist meets was in neither repository. It was in both, and it is Tom's. The search had gone by textbook names and not by the object, the current of a twist.

**What was there.**
- ym_gap's `CurrentMoment.current_moment` (2026-11-18): `β ∫ J² w ≤ ‖C‖² speedSq · Z` for the current `J` of an exact twist, for every gauge group, direction, volume and `β ≥ 0`, from the Ward identity `ward_current`. It is on OpenAI's lattice; its last nine
  modules came into this build the same day (§190).
- `RH.SharedLink.variance_flatTwist` (§ of 2026-12-25): for a twist of one plane of plaquettes the variance is `β² curSq Σ w²`, an equality at every scale.
- Seth's `R35.Ward.ward`, whose weights may read the whole field, and `RH.SharedLink.frame_sum`, where the other links carry the colour of one link.
- In all of these the colour of the turn is fixed in advance or carried from one link. ym_gap's `PLAN.md` (row R8) asks for tests that are a function of the configuration.

**In Lean.**
- **`carried_preserving`**: turn each link `l` of a list by `W l U · R l t · (W l U)⁻¹`, the frame `W l U` read from the field. If each frame is blind to its own link and to the links after it, all the turns together keep Haar measure, with no Jacobian; `carried_apply`: each
  link is turned by its frame at the starting field.
- **`subgaussian_of_motion`**: a motion that keeps the measure and moves the energy by `t J` up to `b t²/2` has a current with `E e^{sJ} ≤ e^{(b/β)s²/2}`. The partition function does not change under the motion; put `t = −s/β`. No derivative under an integral.
- **`carried_ceiling`**, **`carried_second_moment`**: for `SU(N)`, all plaquettes of `(ℤ/L)⁴`, every `L` and `β > 0`, the current has Gaussian tails of width `√(price/β)`, and `E J² ≤ price/β`, `price = Σ_p (the turns on ∂p)²`, whatever the frames.
- **`carried_ceiling_of`** takes any bound on how far each plaquette bends, and **`together`** gives a plaquette whose opposite links turn together the price `0`, when the field carries the colour of the first link to the second along the side between them.

**What it teaches.** A bound of size `1/β` needs only that the turn keeps Haar measure, so the colours may follow the field. The plaquettes along the paths that carry the colour then cost nothing, and a twist is paid for only where two paths to one place disagree, which is the field
strength. What the bound cannot do is give the gap. The argument uses nothing about the group, so light has the same ceiling: the size of the current does not tell light from gluons. What is left to tell them apart is how the currents of distant places are correlated.

**Triviality.** `pair_frames` and `pair_shared`: two neighbouring links, the second frame `(U x ν)⁻¹` read from the field, meet the hypotheses, and the plaquette between them costs nothing. The constant is right for one link of SU(2) turned at the rate `θ`: the price is `6θ²`, and
the Ward identity gives `β E J² → 6θ²` as `β → ∞` (on paper). For `price ≥ β` times the largest value of `J²` it says nothing. **Not here:** frames carried round a closed path; the price of a tree of paths across a slab, counted; any correlation between two currents; the gap.

## 189. The price of a twist is the deficit of a relative colour: none in light, a floor for two cycles that do not commute, 2026-12-28

Tom: "its a relative color swap on that lattice so it has to"; "its the cycle in 4d we have this"; "colour is perfectly balanced in light"; "the deficit in colour gives curavture and mass". And H14 (2026-10-21): "Its the photon.. it perfectly colour balanced".
`Vendor/Whole/Dec28/CarriedColour/{Round, TwoCycles, Deficit}.lean`, `RH.CarriedColour`, 13 statements with `#print axioms`, standard, built under memguard. It continues §188, which had listed frames carried round a closed path as not there.

**What was there.** `RH.SharedLink.slip_commute`: nothing slips where the colours commute. `RH.FreeTurns.free_iff`: one element for a sheet is free exactly when it is central. ym_gap's `SO3Lift.cube_bianchi`: the six faces of a cube multiply to one. `RH.AxisField.common_axis`, and the proof of `axis_field_nat`:
the two holonomies of a torus have for commutator the product of all its plaquettes, and if that is small they nearly share an axis. The other direction, a floor, was not there.

**In Lean.**
- **`swap_price`**: two neighbours turn by `r` in frames `W₁`, `W₂`, with `g` the link between them. The plaquette between them is multiplied by `h r⁻¹ h⁻¹ r`, `h = W₁⁻¹ g W₂` their relative colour, and by nothing else. **`swap_free_iff`**: free whatever the plaquette carries exactly when `r` commutes with `h`.
  `light_balanced`: where all colours commute there is never a deficit. `swap_energy`, `swap_energy_pos`: with no flux on the plaquette the deficit is an energy, positive unless they commute.
- **`balanced_round`**: round a closed path, frames with no relative colour exist exactly when the holonomy is one. **`free_round_iff`**: a turn can go round free exactly when it commutes with a conjugate of the holonomy.
- **`deficit_floor`** (SU(2)): for two cycles through one point with holonomies `A`, `B`, and any axis `q` carried round both, `sz [A,B] ≤ sz [q,A] + sz [q,B]`. **`balanced_pair_iff`**: one axis goes round both free exactly when `A B = B A`. `cost_floor` for the energies; `flux_floor`: with a unit of 't Hooft flux
  through the two cycles the floor is one, whatever their length.
- `cube_closes`: `cube_bianchi` on this tree's `plaquetteHolonomy`.

**What it teaches.** The relative colour is all that a twist can feel, and round a closed path it cannot be carried away: it is the curvature. One cycle can always be balanced, by turning about its own axis. It takes two cycles that do not commute to make a deficit that no choice of colour removes, and in light there are none.
So the deficit and the curvature are one thing, in Lean. The mass is not: the floor holds for two holonomies in one field.

**How it changes with the grid** (corrected the same day; Tom: "doesn't the floor change with the grid?"). This section first said that spreading a deficit over a cycle of `n` links thins its energy to about `1/n`, and that a mass needs a deficit that does not thin out. That counted one cycle. On `(ℤ/n)⁴` a turn spread
over `n` steps and a deficit spread over `n` links leave a commutator of size `1/n²` on each plaquette, so `1/n⁴` of energy on each of `n⁴` plaquettes: the total does not change with `n`, and that is so in four dimensions only (`n^{d−4}` in `d`). On paper for the deficit; in Lean for a flat twist of fixed total `A`,
at most `(βA)²` whatever the side (`RH.SharedLink.variance_flatTwist`, `flat_drop_unit_flux`). What changes with the grid is the coupling in front. For light it does not move (`light_stays`); for SU(2) it falls at every step of the simplified unfolding and is of order one after at most `4β + 8 log β + 36` steps (`peak_step_sharp`,
`steps_sharp`). The mass is that running, for Wilson's own theory: link 5 of `LIVE_PROOF.md`, where only one twist's loss at each doubling is proved (`one_twist`), for about `½ log₂ (β/log β)` doublings.

**Triviality.** `swap_price`, `balanced_round` and `free_round_iff` are identities in a group, short once the relative colour is named. `deficit_floor` is an inequality between three vectors, and it is sharp: at `A = i`, `B = j`, `q = i` both sides are `2`. For `A B = B A` it says nothing.

## 190. ym_gap's Ward identities are in the build, and its current has Gaussian tails for every gauge group, light included, 2026-12-28

Tom: "make it part of the tree". Nine modules by `scripts/ymgap_port/bring_in.py`, whole, no cuts and no repairs, 6,216 lines: `Vendor/Whole/Nov17/YmGapNewer/{CornerTwist, TwistCalculus, TwoAxis, CommutatorForm, FourthWard, CommutatorBound, TwoSidedWard, MixedWard, CurrentMoment}.lean`. Then the join, `Vendor/Whole/Dec28/CarriedColour/CurrentTails.lean`,
`RH.CarriedColour`, 5 statements with `#print axioms`, standard; `current_moment` and `ward_current` print standard axioms here too. Built under memguard.

**What was there.** `CurrentMoment.current_moment` (2026-11-18): the second moment of the current of an exact twist, for every gauge group, direction, volume and pinning. The file stood on `PinnedStiffness`, which was in the build, through eight modules that were not.

**In Lean.** An exact twist is a motion that keeps the law of the free links (`exactTwist_preserving`), and the twists along one direction compose (`exactTwist_add`), so ym_gap's bound on the second derivative at the start (`abs_axE_two_le`) holds at every `t` (`exactTwist_bend`). With `subgaussian_of_motion`: **`current_tails`**,
`E e^{sJ} ≤ e^{‖C‖² speedSq s²/2β}` for every gauge group, direction, volume, pinning and `β > 0`. **`light_tails`**: the same for U(1), with the direction `i` (`light_axis`).

**What it teaches.** §188 said on paper that light has the same ceiling; it is a theorem now. So nothing about the size of a twist's current, not even all its exponential moments, can tell light from gluons. What tells them apart is the deficit of §189, which light does not have.

**Not brought in.** `SO3Lift`, whose `cube_bianchi` stands on OpenAI's whole construction; its identity is `cube_closes` here (§189).

**Triviality.** The second moment follows from `current_tails` and was ym_gap's; the exponential moments are new. The bound is that of the corners, where what cancels between neighbours is already taken off.

## 191. Collatz on Hartnoll and Yang's table, the 2, 3 and π of its corners, and no cycle has gap 5, 2026-12-28

Tom: "isn't there a big interactions with pi and 3:2 2:3 and collataz", "and the involution of the torus", "can you join them prove them", "and 2+3=5", "the 2,35 proof more". `Vendor/Whole/Dec28/CollatzTable/{CollatzTable, TwoThreeFive}.lean`, `RH.CollatzTable`, 35 theorems
with `#print axioms` (`Axioms.lean` beside them), standard, built under memguard.

**What was there.** Steiner's and Simons's theorems on the convergents of `log₂ 3` (§182, §187); the irrationality of `log 3/log 2` (`RH.FifthsCircle.log_three_div_log_two_irrational`, 2026-11-21); the eras of the BKL map (`RH.GravityLaw.GaussErgodic.era_eq`, `epochs_eq`); the
table's area `π/6` (`RH.GravityLaw.TwoDim.lintegral_table_density`) and the automorphism groups at its corners (`RH.CMTorus.HodgeLocus.card_aut_I`, `card_aut_ρ`); the triangle family with its areas at `5`, `7`, `8` (`RH.TriangleFamily`); the hole's triple `(2, 3, 5)` and the icosians
(`RH.QueensKerr.cell_tfae`, `cell_icosahedral`); Gersonides and the gap primes (`RH.Collatz.nontrivial_cycle_prime`); the icosian tower (`RH.Collatz.frob_pow_eq_iff`); the crossover that reverses a boost (`RH.Collatz.crossover_reverses`).

**In Lean.**
- **`convergent_era`**: for irrational `u > 1` the convergents of `u` are read off its BKL history, one era at a time, the era lengths being the digits. **`one_run_convergent`**: a cycle of one run of `k ≥ 5` odd steps puts `K/m` at a convergent of `log₂ 3`; **`cycle_convergent`**: so does every cycle
  whose least element is at least `2m²`. Steiner's search is a walk along one history of the billiard, the one started at `log₂ 3`.
- **`table_area_corners`**: the table's area is `π(1 − 2/|Aut E_i| − 2/|Aut E_ρ|) = π(1 − ½ − ⅓)`; `area_eichler`: `π(1 − H(4) − H(3))`; `weyl_constant`: over `4π` it is `1/24`; **`table_is_half_modular`**: it is half the `(2, 3, ∞)` orbifold.
- **`cycle_reversed_by_wall`**: the table's wall `|z| = 1`, the crossover `S` after the wall `x = 0` (`circle_wall_is_crossover`), turns a cycle's composite about its start, the boost by `−Λ`, into the boost by `Λ`.
- **`two_three_spherical_iff`**, `two_three_flat_iff`, **`two_three_hyperbolic_iff`**: `(2, 3, n)` is spherical up to `5`, flat at `6`, hyperbolic from `7`. **`spherical_classification`**, **`spherical_primes_unique`**: `(2, 3, 5)` is the only spherical triple of three different primes.
- **`herschfeld_five`**: `2^K = 3^m + 5` only at `(3, 1)` and `(5, 3)` (mod 64 and mod 17). **`gap_five_no_cycle`**: no cycle of any length has gap `5`; none of the `3 + 10` patterns closes. **`nontrivial_cycle_gap_ge_seven`**: every cycle other than `1 → 2 → 1` once round has gap at least `7`, and twice
  round has exactly `7`.
- `two_three_five_cell_and_klein` and `two_three_five_galois_bridge` put the tree's own theorems on `2, 3, 5` side by side: the hole in eight dimensions, the 120 icosians, `E₈`'s 30, Klein's identity; the golden periods of `ζ₅`, the orders of `2` and `3` in the tower, and the 5-part of a gap as `σ₂^K = σ₃^m`.

**What it teaches.** Gap `1` is Gersonides, gap `5` is Herschfeld, `2`, `3`, `4`, `6` fail by parity and by 3; so the first gap a second cycle could have is `7`, and `1 → 2 → 1` already sits there when it is walked twice. Each excluded gap costs one exponential equation and a finite list of patterns. The equations
`2^K − 3^m = D` have finitely many solutions for every fixed `D`, so what stays open is not any one gap but all of them at once, which is the size of the gap against `m`: the same statement on `log₂ 3` as in §182 and §187, and the billiard's history of `log₂ 3` is where that statement is read.

**Triviality.** `convergent_era` is Mathlib's recursion once `era_eq` and `epochs_eq` are put in. `nontrivial_cycle_gap_hyperbolic` is `D ≥ 7` said on the triangle `(2, 3, D)`; the triangle group does not act on the cycle. §3 of `TwoThreeFive` is a conjunction of theorems that were there. Not put in: `gap_five_no_cycle`,
`spherical_primes_unique`, and that a cycle's `K/m` must be a convergent. **Not here:** three or more runs; a gap of `7` or more; a lower bound on the eras of `log₂ 3`; which climb into the cusp a long era is.

## 192. A Collatz composite is a Frobenius pair at the imaginary angle `iΛ/2`, and modulo its gap it is a turn about the cusp, trivial exactly for a cycle, 2026-12-28

Tom: "is the collatz rellay just frobius playing out over the primes when I look at the sato-tate", then "Lean first. Prove the angle reading (cos θ = cosh(Λ/2)) and the X(D) one before any page". `Vendor/Whole/Dec28/CollatzTable/{FrobeniusAngle, LevelCurve}.lean`, `RH.CollatzTable`, 23 theorems and 1 definition with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** `holo_eq`, `holo_trace`, `holo_det` (the composite `(3^m S; 0 2^K)`); `circleRoot`, `circleRoot_add` (the roots `√q e^{±iθ}`); `Band` and `loop_outside_band` (no composite is in the band `l² ≤ 4q`); `loop_boost` (`sinh²(Λ/2)`); `pattern_cycle_iff` (a cycle iff `D ∣ S`); `gap_not_three`; `patLoopPt_den`, `den_div_int` (the loop point's denominator `D/gcd(D, S)`); `nontrivial_cycle_gap_ge_seven` (§191); `cycle_gap`; Mathlib's `card_GL_field`.

**In Lean.**
- **`holo_roots`**: the composite's two entries are the roots on the circle of radius `√q`, `q = 2^K 3^m`, at the imaginary angle `±iΛ/2`, `Λ = K log 2 − m log 3`. **`loop_angle`**, **`loop_angle_cosh`**: the trace is `2√q cos θ` at `θ = iΛ/2`, so `cos θ = cosh(Λ/2)`.
- **`real_angle_iff_band`**: a pair with real trace `l` and product `q ≥ 0` has a real angle exactly when `l² ≤ 4q`. **`loop_no_real_angle`**: for `K ≥ 1` a Collatz composite has no real angle; Hasse's bound puts every Frobenius angle of an elliptic curve on the real interval. **`cycle_edge`**: `(3n₀ + 1)(1 − e^{−Λ}) ≤ m` for a cycle with least element `n₀`.
- **`holo_mod_gap`**: modulo `D = 2^K − 3^m` the composite is `(3^m S; 0 3^m)`; **`holo_mod_gap_translation`**: `3^m` times the translation `(1 S·3^{−m}; 0 1)` fixing the cusp; **`det_holo_mod_gap`**: its determinant is `3^{2m}`, the same for every pattern with these counts.
- **`cycle_iff_scalar_mod_gap`**: a pattern carries a cycle exactly when its composite is scalar mod `D`. **`addOrderOf_gap_translation`**: the translation has order `D/gcd(D, S)`, the loop point's denominator; **`cycle_iff_translation_order_one`**: a cycle exactly when that order is `1`. **`nontrivial_cycle_scalar`**: every nontrivial cycle has `D ≥ 7` and a composite scalar mod `D`.
- **`gap_five_translation_order`**, `'`: each of the `3 + 10` patterns of gap `5` turns by a fifth.
- **`card_SL_two`**: `|SL₂(𝔽_p)| = p(p² − 1)`. **`riemann_hurwitz_level`**: `(|SL₂(𝔽_p)|/2) · groupArea 2 3 p = 4π(g(p) − 1)`, `g(p) = 1 + (p² − 1)(p − 6)/24`; **`genusX_values`**: `0, 3, 26, 50` at `5, 7, 11, 13`; **`genusX_ge_three`**.

**Cited, not in Lean.** `GL₂(ℤ/D)` acting on the modular curve `X(D)`, and `PSL₂(ℤ/D)` as the deck group of `X(D)` over the table with branching `2, 3, D` (Shimura §1.6), so that `g(p)` is the genus of `X(p)`; Hasse's bound for elliptic curves and Sato–Tate for non-CM curves.

**What it teaches.** A Collatz pattern has two parts, and each tool sees one. The diagonal `(3^m, 2^K)` is a Frobenius pair, the Sato–Tate parametrisation applies to it verbatim, and its angle is imaginary, at distance `Λ/2` from the interval where every curve's Frobenius lies; how near it comes bounds the cycle's size. The corner `S` is seen only modulo the gap, where the composite becomes a turn about the cusp of the level-`D` curve, of the order of the loop point's denominator. Frobenius, the determinant and the Sato–Tate angles see only the diagonal; a cycle is the corner vanishing.

**Triviality.** `holo_roots` is `√(2^K 3^m) √(3^m/2^K) = 3^m`; `cycle_iff_scalar_mod_gap` is `pattern_cycle_iff` mod `D`. Not put in: that the composite is a pair at one complex angle, that a cycle is central mod `D`, that the turn's order is the loop point's denominator, and the order of `SL₂(𝔽_p)`. **Not here:** the action on `X(D)` itself; composite gaps in the genus formula; any bound on `S`.

## 193. Every epoch of the billiard violates Turok's free boundary condition; for power laws the condition is `∑ pᵢ > 1`, 2026-12-28

Tom: "Lean: every billiard epoch violates Turok's free boundary, from kasner_not_free". `Vendor/Whole/Dec28/FreeBoundary/EpochsNotFree.lean`, `RH.FreeBoundary`, 12 theorems and 5 definitions with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** `RH.TurokRecent.kasner_not_free` (`(pᵢ/t) t^{∑p} = pᵢ` when `∑p = 1`, some `pᵢ ≠ 0`), `power_law_free`, `free_iff_w`, with `K` and `μ` entered by hand; `RH.BilliardBound.kasner`, `kasner_sum`; `RH.GravityLaw.Kasner.kasnerMetric`, `kasner_isVacuum_iff`, `kasner_epoch_isVacuum`. The reader of arXiv:2606.18128 (`literature/papers/tzanavaris2026freeboundary.md`) found the join one application away and the tree's "exactly" too strong.

**In Lean.**
- `mixedK`, `volDensity`, `freeQuantity`, `SatisfiesFreeBoundary`: `K^i_i = ½ g^{ii} ∂_t g_{ii}`, `μ_t = √(g₁₁ g₂₂ g₃₃)`, `K^i_i μ_t → 0` as `t ↓ 0`, read off a metric `−dt² + g_{ii}(t) dxᵢ²`.
- **`kasner_mixedK`**, **`kasner_volDensity`**, **`kasner_freeQuantity`**: for `diag(−1, t^{2pᵢ})`, `K^i_i = pᵢ/t`, `μ_t = t^{∑p}`, `K^i_i μ_t = pᵢ t^{∑p−1}`, from the metric.
- **`kasner_free_iff`**: a power-law metric satisfies the condition exactly when `p = 0` or `∑ pᵢ > 1`.
- **`epoch_freeQuantity`**: on every epoch `K^i_i μ_t = pᵢ` for every `t > 0`, by `kasner_not_free`. **`epoch_not_free`**: every epoch `kasner u` is a vacuum solution and violates the condition; **`history_not_free`**: every epoch `kasner (bkl^[n] u)` of every BKL history.
- **`radiation_free_metric`**: `diag(−1, t, t, t)` satisfies it; **`stiff_not_free`**: `pᵢ = ⅓`, not vacuum, violates it too; **`isotropic_freeQuantity`**: `α t^{3α − 1}`, the expression of `power_law_free`.

**What it teaches.** The free boundary, on power laws, is `∑ pᵢ > 1`, and the vacuum Kasner circle `∑ pᵢ = 1` is exactly its edge, where `K^i_i μ_t` is the constant `pᵢ`. So Turok's bang and Hartnoll and Yang's billiard exclude each other, from Einstein's equations, at every epoch of every history. The exclusion is not exactly the billiard: the stiff isotropic universe sits on the same edge.

**Triviality.** `epoch_freeQuantity` is `kasner_not_free` once `K` and `μ` are computed; the computation from the metric and the `iff` at `∑ p = 1` are what is new. `K` is the slice's for unit lapse and zero shift, on the time axis. **Not here:** inhomogeneous metrics, the paper's `pᵢ(x)`, the solution between epochs.

## 194. The BKL map predicts Hartnoll and Zhiboedov's Table 1 from its second row, 2026-12-28

Tom: "Lean: the BKL map from M2 gives the veiled paper's rows M3–M7". `Vendor/Whole/Dec28/VeiledTable/VeiledTable.lean`, `RH.VeiledTable`, 7 theorems and 1 definition with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** Table 1 of arXiv:2611.41791 (p. 19): `q_in/q_out` of the magnetic bounces M1–M7 of a numerical solution, `26.81432` for M2 and `1.480897, 1.630756, 1.913094, 2.628063, 6.966583` for M3–M7; footnote 2 (p. 18): `q_in/q_out = ((u + 1)/(u − 1))²`. The paper never applies the bounce map to the table. In the tree: `RH.BilliardBound.bkl`, `bkl_of_two_le`, `bkl_of_lt_two`, `RH.GravityLaw.GaussErgodic.bkl_iterate_sub`. The reader (`literature/papers/hartnoll2026veiledbkl.md`) found M2 predicts M3–M7.

**In Lean.**
- `qRatio u = ((u + 1)/(u − 1))²`; **`qRatio_anti`**: decreasing on `u > 1`.
- **`bkl_three`**: for `4/3 < u < 3/2`, `bkl³ u = (u − 1)/(3 − 2u)`; **`bkl_even`**: the epochs `4, 6, …, 12` bounces later are that minus `1, 3, 5, 7, 9`.
- **`m2_epoch`**: a `u` whose ratio is M2's printed value to its last digit lies in `[1.4786687, 1.4786689]`; **`m2_epoch_exists`**.
- **`table_one`**: for every such `u`, the ratios of the epochs `4, 6, 8, 10, 12` bounces later are M3–M7 within `5·10⁻⁶, 8·10⁻⁶, 1.5·10⁻⁵, 5·10⁻⁵, 5·10⁻⁴`.

**What it teaches.** From `u = 1.47867` the BKL map makes an era of one epoch, one of two, then one of eleven, `u = 11.21994, 10.21994, …`, and the table's M3–M7 are its epochs `10.21994, 8.21994, …, 2.21994`, every other one. The paper's numerical bounces follow BKL's map, and inside the long era every other bounce is magnetic. Precision: the step `u ↦ (u − 1)/(3 − 2u)` multiplies M2's rounding by about 550, so the agreement is to five or six digits, what M2's printed digits allow; the reader's "to the digits shown" was slightly too strong at M3.

**Triviality.** `bkl_three`, `bkl_even` are the map applied twelve times; `table_one` is interval arithmetic. Not put in: the paper's numbers, and that one parameter fits all six rows. **Not here:** which bounces are magnetic (read from the table); the veil positions.

## 195. The density of a prime, the chemical potential and the fabric's hole are one formula; Mermin's minimum is the log of the off-shell force over ρ^{d−3}, 2026-12-28

Tom: "look at the viewer at density functional theorem and line it up with our chemical potentials and also our fabric energy". `Vendor/Whole/Dec28/DensityFabric/DensityFabric.lean`, `RH.DensityFabric`, 27 theorems and 1 definition with `#print axioms` (`Axioms.lean`), standard, built under memguard; page `dag/viewer/density.html` §One formula.

**What was there.** The density page's three bodies, proved on different days and never joined. `RH.DensityFunctional` (Dec 24): `density lam σ p θ = P_{p^{−σ}}(θ − θ_p)`, Hohenberg–Kohn, and the Legendre transform `free`/`grand` of the one-prime gas at a real potential (`young`, `grand_eq`, `exp_grand`, `hyFactor_legendre`), with the page saying "within the bound the potential is imaginary, and there is no transform" and "a minimum principle: nothing here". `RH.ChemicalPotential` (Dec 23): `grand`, `meanCharge`, `charge_law` (the twist is the characteristic function of the charge, `(1 − r)/(1 + r)·P_r(θ)`), `potential_temps` (`2πT_L = cosh m`, `2πT_R = sinh m` for `λ = 2√q cosh m`), `ramanujan_iff_imaginary`, `pair_summable_iff`, `photon_condenses`. The fabric (Dec 13–14): the hole of `λ` with `M = λ/4`, `a = √q/2`, `RH.KerrCFT.twoPi_tL_hole`, `RH.FabricEntropy.entropyL_eq`, `entropyR_eq`, `attractor_polar`; `RH.HorizonFreeEnergy.offShell` with slope `ρ^{d−3}(1 − λρ + qρ²)`, `factor_eq`. `RH.Hysteresis.force_mul_gas` (today) already had the gas as the reciprocal of the off-shell force, in the gas's sum; not in its chemical potential, and not with the Legendre transform.

**In Lean.**
- **`density_charge`**: the density's Fourier coefficients are `r^{|Q|} e^{−iQθ_p}`, the charge-sector weights of the gas against the neutral one. `pairZ r w = 1/(1 − 2r cosh w + r²)`: **`pairZ_real`** (`exp (grand 1 ε μ)` for real `|μ| < ε`, `r = e^{−ε}`), **`density_pairZ`** (the density over `1 − r²` at `w = i(θ − θ_p)`), **`one_gas`** (both at `r = p^{−σ}`, `ε = σ log p`).
- **`poissonK_exp`** (`P_{e^{−ε}}(φ) = sinh ε/(cosh ε − cos φ)`), **`density_temps`** (`= 2πT_R(Λ)/(2πT_L(Λ) − 2πT_L(2√q cos φ))`, `Λ = 2√q cosh ε`), **`density_entropies`** (`= S_R/(S_L − 2πJ cos φ)`), **`density_fabric`** (for a prime: the hole of `2√p cosh(σ log p) = p^{σ+½} + p^{½−σ}`), **`attractor_angle`** (`attractor (Re λ_p) p = √p e^{iθ_p}` inside the cone).
- `exp_grand_cosh`, `grand_cosh`, **`meanCharge_cosh`** (`sinh(μ/t)/(t(cosh(ε/t) − cosh(μ/t)))`), **`meanCharge_temps`** (`2πT_R(λ_m)/(2πT_L(Λ) − 2πT_L(λ_m))`), **`factor_temps`** (`1 − λρ + qρ² = 2√qρ(2πT_L(1/ρ + qρ) − 2πT_L(λ))` for every real `λ`), **`gap_pos_of_ramanujan`**, **`summable_iff_colder`**.
- **`mermin`**, **`mermin_eq_iff`**: `free t ε Q − μQ` has least value `−grand t ε μ`, attained exactly at `Q = meanCharge t ε μ`. `exp_grand_hecke`, `hecke_gap_pos`, **`grand_hecke`** (`grand 1 (−log √qρ) m = −log ρ − log(hecke d ρ − 2√q cosh m)`), **`grand_offShell`** (`= (d − 3) log ρ − log F′(ρ)`), **`mermin_fabric`** (the least value is `log F′(ρ) − (d − 3) log ρ`, at the mean charge only).

**What it teaches.** The density, the gas's mean charge and its partition function are one formula: a right temperature over the gap of left temperatures between two holes of the fabric, the hole of the energy `ε = σ log p` (`Λ = p^{σ+½} + p^{½−σ}`, the hole of the pair `(p^s, p^{1−s})` at `s = σ + ½`) and the hole of the potential. The density takes the right temperature of the energy's hole, and the mean charge takes that of the potential's hole. Ramanujan's bound decides the side. Under it the potential's hole is over-extremal, its `2πT_L = cos φ ≤ 1` sits below every horizon off `ρ = 1/√q` (the critical line), the gap is open there, and the object is the density, with no Legendre transform. Above it the gap closes where the two holes are equally hot on the left; the gas condenses there, and the Legendre side has Mermin's minimum principle, whose minimum is `log F′(ρ) − (d − 3) log ρ = log(1 − λρ + qρ²)`, the logarithm of the off-shell force over `ρ^{d−3}` (corrected 28 December after a reading against the Lean; `mermin_min_eq_log_factor`). In conceptual DFT terms, `hasDerivAt_free` is Parr's `μ = ∂F/∂N` and `hasDerivAt_potentialOf` the hardness `∂μ/∂N = 1/chargeVar`.

**Triviality.** Every identity is algebra once the objects are lined up: `density_charge` is `charge_law` at a turned angle, `pairZ_real` is `exp_grand`, the temperature forms are `twoPi_tL_hole` and `potential_temps`, `mermin` is `young` with `grand_eq` read as a least value, and `grand_offShell` is `exp_grand` with `factor_eq` and `hasDerivAt_offShell`. Hypotheses checked satisfiable (`mermin_fabric` needs `ρ < e^{−|m|}/√q`). **Not here:** a minimum principle for the density at an imaginary potential (the page's open item); the sum over all the primes.

## 196. The tempered gas condenses only on the critical line, and there the density of a prime is a delta at its angle, 2026-12-28

Tom: "Prove it", of the reading of §195 that a tempered gap closes only at `ε = 0`, `φ = 0`. `Vendor/Whole/Dec28/DensityFabric/CriticalLine.lean`, `RH.DensityFabric`, 10 theorems with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** §195 (`factor_temps`, `poissonK_exp`, `density_fabric`, `gap_pos_of_ramanujan`: the gap is positive off `ρ = 1/√q`). `RH.ChemicalPotential.pole_re`, `pole_line` (complex zeros of a tempered factor on `Re s = ½`; a zero `|Re m|/log q` off the line). `RH.DensityFunctional.integral_poissonK_shift`, `integral_shift`, `periodic_poissonK`, `poissonK_pos`; `RH.PrimeLayer.integral_poissonK`, `continuous_poissonK`; `RH.FabricEntropy.edge_entropy`. No limit of the density as `σ → 0` anywhere in the tree (searched `poissonK` with `Tendsto`, "approximate identity": only `ClassicalLimit/PreTrace`'s kernel on `ℍ` and the strip kernels of `SpherePackingRest`, neither on the circle).

**In Lean.**
- `cosh_sub_cos_eq_zero_iff`; **`tempered_factor_eq_zero_iff`**: for `|λ| ≤ 2√q`, `ρ > 0`, `1 − λρ + qρ² = (1 − √qρ)² + (2√q − λ)ρ` is zero exactly at `√qρ = 1`, `λ = 2√q`; **`tempered_gap_eq_zero_iff`**: the gap of left temperatures closes only at the extremal hole.
- **`tempered_real_zero_iff`**: `1 − λq^{−s} + q·q^{−2s} = 0` for real `s` exactly at `s = ½` and `λ = 2√q`; **`real_potential_zero_iff`**: for `λ = 2√q cosh m`, exactly at `|s − ½| log q = |m|`.
- **`extremal_at_line`**: at `σ = 0` the energy's hole is the hole of `2√q`, with `S_R = 0`, `S_L = 2πJ`.
- **`poissonK_exp_tendsto_zero`** (off `cos φ = 1`, `P_{e^{−ε}}(φ) → 0`), `integral_poissonK_sym`, **`poisson_delta`** (`∫₀^{2π} f(θ) P_{e^{−ε}}(θ − a) dθ → 2π f(a)` for continuous periodic `f`), **`density_tendsto_delta`** (`∫₀^{2π} f ρ_p → 2π f(θ_p)` as `σ → 0⁺`).

**What it teaches.** The condensation point of the one-prime gas at a real fugacity `q^{−s}` is `|Re w|/log q` off the line for the potential `w`. Ramanujan's bound is `Re w = 0`, which puts it on the line, and then only at the edge `λ = 2√q` for a real `s`. Inside the strip the tempered gap is open at every radius. At the line it closes at the single angle `θ_p`: the density concentrates its mass `2π` there, and on the fabric the energy's hole is extremal (`S_R = 0`, `S_L = 2πJ`, so `S_R/(S_L − 2πJ cos φ)` is `0/0` at `φ = 0` and `0` elsewhere). The critical line is where the density of a tempered prime becomes a point mass at its Satake angle.

**Triviality.** `tempered_factor_eq_zero_iff` is a sum of two nonnegative terms; `real_potential_zero_iff` is `pole_re` on the real axis by `cosh ε − cosh m`; `poisson_delta` is the approximate-identity property of Poisson's kernel, proved from positivity, mass `2π` on `[−π, π]` and the bound `sinh ε/(1 − cos δ)` off `(−δ, δ)`. **Not here:** the sum over the primes (the product of the densities at the line); complex `s` is `pole_line`.

## 197. Turok's 2021 and 2022 moduli are one Landen step apart, and their Legendre curves are 2-isogenous, 2026-12-28

Tom: "Landen join in Lean while the port builds". `Vendor/Whole/Dec28/LandenJoin/LandenJoin.lean`, `RH.LandenJoin`, 4 theorems and 2 definitions with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** `RH.SheetSwap.turok_eq6` (the 2021 modulus `m′ = A₁/A₂` has `(1 + m′)²/m′ = (3κ)²/(λr)`), `RH.CMCorners.jLegendre_eq_jTurok`, `jSn`, `snCurve_j`, `jSn_turokX` (the torus of `sn` with modulus `m′` has `j = jSn x`), `RH.SheetSwap.sheet_quotient_isogenous` (`Φ₂(jSn x, jTurok x) = 0`). The 2022 paper (arXiv:2210.01142, eq. 11a) uses the cross-ratio of the four roots of `V`; the reader (`literature/papers/boyle2022thermodynamic.md`) found the two moduli one Landen step apart.

**In Lean.**
- `crossRatio`, `landen t = 4t/(1 + t)²`; **`crossRatio_pm`**: the roots `α, β, −β, −α` have cross-ratio `landen (α/β)`.
- **`jLegendre_landen`**: `jLegendre (landen t) = jSn (turokX (t²))`, the `j` of the `sn` torus with modulus `t²`.
- **`landen_isogenous`**: `Φ₂(jLegendre (landen t), jLegendre (t²)) = 0`.
- **`universe_landen`**: for a universe with turning points `α², β²`: `±α, ±β` are the roots of `λa⁴ − 3κa² + r`, the 2022 modulus is Landen's transform of the 2021 modulus `(α/β)²`, their Legendre curves have `j = jSn x` and `jTurok x`, `x = (3κ)²/(λr)`, and they are 2-isogenous.

**What it teaches.** The 2022 modulus is the Legendre modulus of the time torus itself, the torus of `sn`; the 2021 modulus is that of its quotient by `a ↦ −a`. Landen's transformation is the 2-isogeny, and the two papers' elliptic functions are its two ends.

**Triviality.** Identities of rational functions, with two theorems of the tree. Checked at `t = 2`: both `j` are `1556068/81`, and `Φ₂` with an unrelated modulus is not zero. The labelling of the roots is the one giving the reader's `4√m′/(1 + √m′)²`. **Not here:** dust, the periods.

## 198. The product of the densities over all the primes vanishes at the centre to order rank + 1, 2026-12-28

Tom: "do the product over all primes at the line... holy shit". `Vendor/Whole/Dec28/DensityFabric/AllPrimes.lean`, `RH.DensityFabric`, 11 theorems with `#print axioms` (`AxiomsAllPrimes.lean`), standard, built under memguard.

**What was there.** `RH.PrimeLayer.poisson_of`, `wave_poisson` (`∏_p P_{p^{−σ}}(θ_p) = L/ζ(2σ)` for a wave, `σ > 1`); `RH.DensityFunctional.Presentation`, `hasProd_tempered`, `exists_presentation` (every curve over ℚ), `wave_presentation`, `waveRank_spec` (`waveRank ≥ 1`), `order_curveL_eq_finrank` (OpenAI's weak BSD in the tree), `rank_residue`/`rank_density_curve_unconditional` (the order of `L` as minus the residue of the excess). `Rank.lean`'s note: the first moment's residue "differs from the rank by the pole of the squares". No statement about the order of the product of the densities itself, and no order of `ζ` at `1` anywhere in the tree (searched `meromorphicOrderAt riemannZeta`, `MeromorphicAt riemannZeta`; Mathlib has only `riemannZeta_residue_one`).

**Which line.** The product converges only for `σ > 1`. At `σ → 0` (Hartnoll's `s = ½`, where each density is a point mass, §196) it has no value; what has a limit there is the joint law of the angles. At `σ = ½` (Hartnoll's `s = 1`, the centre of the wave's and the curve's `L`-function, `RankJoins`' `w = 1`) the product has a meromorphic continuation, and that is where its order is computed.

**In Lean.**
- **`zetaShift_order`**: `ζ(2u − 1)` is meromorphic at `u = 1` of order `−1` (removable singularity of `(u − 1)ζ(2u − 1)`, limit `½`); `meromorphic_zetaShift`.
- **`hasProd_density`**: for tempered `c` and `σ > 1`, `∏_p P_{p^{−σ}}(arccos(c_p/2)) = exp(logL c σ)/ζ(2σ)` (`poisson_of` for any tempered `c`).
- `densityL L G = L/(G · ζ(2u − 1))`; **`densityL_hasProd`** (for a presentation it is the product at `σ + ½`), **`densityL_order`** (order `n + 1` when `L` has order `n`), `meromorphic_densityL`.
- **`order_eq_of_eq_on_ray`**: meromorphic functions on the plane agreeing at `σ + ½`, `σ > 1`, have the same order at `1` (identity theorem: `frequently_eq_iff_eventuallyEq` at `2`, `meromorphicOrderAt_ne_top_of_isPreconnected`).
- **`curve_density_product`**: every elliptic curve over ℚ, no hypothesis: the product of its densities at the photon's angle has a meromorphic continuation, and every meromorphic continuation has order exactly `rank E(ℚ) + 1` at the centre.
- **`wave_density_product`**: an odd Hecke wave inside the light cone: order `waveRank ψ + 1 ≥ 2`, for every continuation.
- `density_product_tendsto_delta`: at `σ → 0`, `∏_{p ∈ S} ∫ f_p ρ_p → ∏ 2π f_p(θ_p)` (factor by factor from §196).

**What it teaches.** The density functional of the Hohenberg–Kohn page, `∏_p ρ_p(0)`, reaches the centre only by continuation, and there it vanishes, for every elliptic curve over ℚ, to one more than its rank. The one is `ζ(2σ)`'s pole at `σ = ½`, the primes' squares (the `(1 − p^{−2σ})` in each Poisson kernel); the rest is the Mordell–Weil rank. Rank `0` curves have a simple zero; the excess's residue counts the `L`-function, the product's order counts the rank plus the squares. For a wave the order is at least two. At the other line, `σ → 0`, the same product read as a law on the angles collapses to the one point `(θ_p)_p`, which by `hohenberg_kohn` is the wave.

**Triviality.** `densityL_order` is `n − (0 + (−1))`; the work is `zetaShift_order` (new: the tree had no order of `ζ` at `1`), `order_eq_of_eq_on_ray` (the identity theorem), and `order_curveL_eq_finrank` (OpenAI's BSD rank theorem, already in the tree). `density_product_tendsto_delta` is the one-prime limit prime by prime. **Not here:** weak convergence on the infinite torus against all continuous functions; the value of the continued product at `σ → 0`.

## 199. The joint law of all the primes' densities converges weakly to the Satake point, on the full torus, 2026-12-28

Tom: "do the weak convergence on the full torus". `Vendor/Whole/Dec28/DensityFabric/TorusLaw.lean`, `RH.DensityFabric`, 11 theorems with `#print axioms` (`AxiomsTorusLaw.lean`), standard, built under memguard.

**What was there.** §196–198: `density_tendsto_delta` (one prime), `density_product_tendsto_delta` (finite products of one-prime test functions only). Mathlib: `Measure.infinitePi` (products of arbitrary families of probability measures, `Probability/ProductMeasure.lean`), `measurePreserving_eval_infinitePi`, `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `nhds_pi`, `Filter.mem_pi'`. The tree had no product measure over the primes (searched `infinitePi`, `Measure.pi` over `Nat.Primes`).

**In Lean.**
- `circ θ = e^{iθ}`, `norm_exp_sub_sq` (`‖e^{iθ} − e^{iφ}‖² = 2 − 2 cos(θ − φ)`); `angleLaw` (`ρ_p(θ)/2π dθ` on `(0, 2π]`), `angleLaw_univ` (mass `1`, from `integral_poissonK_shift`); `primeLaw` (its image on the circle for `σ > 0`), `primeLaw_isProb`; `jointLaw = Measure.infinitePi (primeLaw lam σ)` on `ℂ^ℙ`, `jointLaw_isProb`; `satakePoint lam = (e^{iθ_p})_p`.
- **`jointLaw_torus`**: the complement of the torus `{z | ∀ p, ‖z_p‖ = 1}` is null.
- **`primeLaw_far_le`**: `primeLaw σ p {z | δ ≤ dist z e^{iθ_p}} ≤ 2 sinh(σ log p)/δ²`; `primeLaw_far_tendsto`.
- **`jointLaw_integral_tendsto`**: for every bounded continuous `F` on `ℂ^ℙ`, `∫ F d(jointLaw σ) → F(satakePoint)` as `σ → 0⁺`.
- **`jointLaw_tendsto_dirac`**: `jointProb σ → satakeProb` in `ProbabilityMeasure (Nat.Primes → ℂ)`.

**What it teaches.** The proof needs only the continuity of `F` at the one point: a neighbourhood of the Satake point in the product topology constrains finitely many primes, so the union bound is a finite sum of one-prime tails, each `≤ 2 sinh(σ log p)/δ²`. No rate uniform in `p` is needed or true. At `σ → 0`, Hartnoll and Yang's `Re s = ½`, the joint law of the angles of every prime together is a single point of the torus, the Satake point; by `hohenberg_kohn` that point fixes the wave.

**Triviality.** The product measure is Mathlib's; the content is the one-prime tail bound and the reduction to finitely many coordinates. For `σ ≤ 0` `primeLaw` is defined as the point mass (so that `infinitePi` gets probability measures for every `σ`); the limit is taken in `𝓝[>] 0`, where the law is the density's. **Not here:** a rate; the law at `σ > 0` against the Sato–Tate product law.

## 200. The densities at their imaginary potential satisfy a minimum principle, and the minima multiply to 1/ζ(2σ), 2026-12-28

Tom: "prove the minimum principle for the densities at imaginary potential". `Vendor/Whole/Dec28/DensityFabric/GibbsDensity.lean`, `RH.DensityFabric`, 14 theorems with `#print axioms` (`AxiomsGibbsDensity.lean`), standard, built under memguard.

**What was there.** §195: Mermin's principle at a real potential (`mermin`, `mermin_fabric`), over the charge, and the page's open item "a minimum principle for the densities at imaginary potential". `RH.ChemicalPotential.boltz_unique_min`, `hawking_unique_min` (Dec 23): Gibbs's variational principle for finite laws (mean cost plus `T` times relative entropy). `pairZ_imag`, `density_charge`, `integral_poissonK_shift`, `riemannZeta_eulerProduct_hasProd`. No continuum Gibbs principle on the circle.

**Why on the circle.** At an imaginary potential the charge law `r^{|Q|} e^{−iQθ_p}` is complex, so there is no Legendre transform and no Mermin principle over the charge. Its Fourier transform, the density, is positive, and the principle lives on the angle.

**In Lean.**
- `extPot r a θ = log(1 − 2r cos(θ − a) + r²)`; **`extPot_eq_pairZ`**: `pairZ r (i(θ − a)) = e^{−extPot}`, the potential is `−log` of the gas at the imaginary potential.
- `grandFunctional r a q = ∫₀^{2π} q (log q + extPot)`; `log_poissonK_shift` (`log P_r(θ − a) = log(1 − r²) − extPot`); `mul_log_sub_mul_log_ge`, `mul_log_sub_mul_log_eq_iff` (from `log t ≤ t − 1`); `gibbs_pointwise`.
- **`grandFunctional_poisson`** (`2π log(1 − r²)` at the density), **`grandFunctional_ge`**, **`grandFunctional_eq_iff`** (equality iff `q = P_r(· − a)` on `[0, 2π]`, via `integral_eq_zero_iff_of_le_of_nonneg_ae`, `Measure.eqOn_open_of_ae_eq`, closure).
- **`density_minimizes`**: the density of `p` at `σ > 0` is the unique minimiser, minimum `2π log(1 − p^{−2σ})`.
- **`density_zero_split`**: `ρ_p(0) = e^{min_p/2π} · (1 − 2r cos θ_p + r²)⁻¹`; **`minima_hasProd`**: `∏_p e^{min_p/2π} = 1/ζ(2σ)` for `σ > ½`.

**What it teaches.** The density functional has its minimum principle at the imaginary potential after all: the entropy is universal, the wave enters only through its Satake angle as the external potential `−log Z(i(θ − θ_p))`, and each prime's density is the unique minimiser. The minimum is minus the logarithm of the neutral sector of the prime's gas, and the minima over all the primes multiply to `1/ζ(2σ)`, which is the `+1` of §198: `∏_p ρ_p(0) = (∏_p e^{min_p/2π}) · L = L/ζ(2σ)`. The total minimum `−log ζ(2σ)` goes to `−∞` as `σ → ½`, the centre: the ground states of all the primes together condense at the centre, and that condensation is the extra order of the product's zero there.

**Triviality.** The principle is Gibbs's (relative entropy `≥ 0`); every positive density is the Gibbs state of its own `−log`. It is the continuum form of `boltz_unique_min`. What is particular is the potential (the gas at the imaginary potential), the minimum (minus the log of its neutral sector) and the product of the minima (`1/ζ(2σ)`). Trial densities are continuous. **Not here:** a Kohn–Sham equation, a principle with interaction between the primes.

## 201. A Kohn–Sham equation for a family of states: the interaction between two primes is the covariance, and on the networks it vanishes, 2026-12-28

Tom: "prove the Kohn–Sham equation with interaction between primes". `Vendor/Whole/Dec28/DensityFabric/KohnSham.lean`, `RH.DensityFabric`, 20 theorems with `#print axioms` (`AxiomsKohnSham.lean`), standard, built under memguard.

**What was there.** §199–200: for one wave the joint law of the angles is a product (`TorusLaw`), and each prime's density is its own Gibbs minimiser (`GibbsDensity`): no interaction. `RH.ChemicalPotential.jointZ`, **`joint_response`** (Dec 23: over a set of states, the mixed derivative of the log of the two-prime gas at zero fugacity is the covariance of the eigenvalues). `RH.SerreLaw.jointLaw`, `tendsto_of_jointLim`, `jointPlanch`, `innerPl` (today: on the supersingular networks the joint eigenvalue pairs at `q ≠ r` equidistribute in `μ_q ⊗ μ_r`). `RH.HeckeAngleLaw.average_heckePow`, `plancherel_mass`.

**Where the primes interact.** Hecke's relations make one wave's primes independent; a family of states (a network's eigenvectors, Hartnoll and Yang's level model) makes them interact, because its gas is a sum over states of products over primes.

**In Lean.**
- `gibbs_general`: `∫ q log(q/g) ≥ 0` for any positive continuous `g` of mass `2π`, equality only at `q = g`.
- `famDensity α β r s θ φ = avg_a P_r(θ − α_a) P_s(φ − β_a)`; **`famDensity_marginal_left`**, **`famDensity_marginal_right`**: its one-prime densities are `ksDensity = avg_a P(· − α_a)`.
- `ksPot α r θ = −log avg_a e^{−extPot r α_a θ}`; **`ks_equation`** (`ksDensity = (1 − r²) e^{−ksPot}`), **`ks_minimizer`** (unique minimiser of `∫ q (log q + ksPot)`, minimum `2π log(1 − r²)`), **`ksPot_le_mean`** (`ksPot ≤ avg_a v_a`: the exchange–correlation potential is never positive).
- **`connected_correlation`**: `∫∫ cos θ cos φ (famDensity − ksDensity ⊗ ksDensity) = (2π)² r s Cov_a(cos α_a, cos β_a)`.
- **`covariance_eq_response`**: with `λ_a = 2√q cos α_a`, `μ_a = 2√r cos β_a`, that covariance is `joint_response / (4√q√r)`.
- `planch_cos_zero` (the Plancherel mean of `cos θ` is `0`), `covariance_tendsto_zero` (under any joint law of independent Serre laws), **`network_interaction_vanishes`**: on the networks of `jointLaw`, the covariance of the joint eigenvalues at `q` and `r` tends to `0`.

**What it teaches.** A family of states makes the primes interact, through the covariance of their eigenvalues. The Kohn–Sham system of independent primes reproduces every one-prime density in an effective potential that is the family's average gas at the imaginary potential, and the exchange–correlation potential it adds is never positive. The minimum of each prime's functional stays the neutral sector. The interaction the Kohn–Sham system leaves out is the covariance; on the networks Serre's joint law sends it to `0`, so in the level limit the primes stop interacting and the Kohn–Sham description is exact.

**Triviality.** The Kohn–Sham equation holds by the definition of `ksPot`, as in DFT, where the Kohn–Sham potential is defined to reproduce the density. The content is the marginals, the sign of the exchange–correlation potential (Jensen), the interaction as the covariance (iterated integrals of Poisson's kernel; `joint_response`), and its limit (`jointLaw` at `xy`, `x`, `y`). **Not here:** the interaction beyond the first harmonics; a uniqueness statement for the joint density on the two-torus; a ground state on the critical line.

## 202. The ground state of all the primes' densities is at the critical line σ = ½, and its energy is −log ζ(2σ), 2026-12-28

Tom: "prove the ground state on the critical line". `Vendor/Whole/Dec28/DensityFabric/GroundState.lean`, `RH.DensityFabric`, 12 theorems with `#print axioms` (`AxiomsGroundState.lean`), standard, built under memguard.

**What was there.** §200 (`density_minimizes`, `minima_hasProd`); Mathlib's `Nat.Primes.summable_rpow`, `Nat.Primes.not_summable_one_div` (Euler). In the tree under the name "ground state", searched after the Lean was written (`rg GroundState`): `Vendor/Whole/Nov12/GroundStateDoor.lean`, `QiGroundStateDoor.lean` (Connes–van Suijlekom's ground states of the truncated Weil form: `RH.ConnesVS.theorem_6_1`, `Vendor/Oct31/ConnesVSFull.lean:1311`, the ground state's transform has only real zeros, given the gap H2 and the approximation H3 as hypotheses; the doors to RH through Hurwitz) and `Dec24/GravityLaw/ManyPoints/GroundState.lean` (the lattice vacuum is unique). Neither is about the densities' functional.

**In Lean.** `groundEnergy σ p = log(1 − (p^{−σ})²)`, `totalGround σ = Σ'_p groundEnergy σ p`.
- **`groundEnergy_eq_min`**: `2π groundEnergy σ p` is each prime's minimum for every wave (`density_minimizes`).
- `groundEnergy_le`, `groundEnergy_ge` (`−2y ≤ log(1 − y) ≤ −y`, `y ≤ ½`); **`summable_groundEnergy_iff`**: for `σ > 0`, summable exactly when `σ > ½`.
- **`totalGround_strictMonoOn`** (strictly increasing on `σ > ½`), **`totalGround_tendsto_atBot`** (`→ −∞` as `σ → ½⁺`: a finite set of primes with `Σ 1/p > 1 − M` already pushes the sum below `M` near `½`).
- **`exp_totalGround`**: `e^{totalGround σ} = 1/ζ(2σ)` (`HasSum.rexp` mapped to `ℂ`, against `minima_hasProd`).
- **`ground_state_at_critical_line`**: for any wave, the minima add up to `2π totalGround σ` for `σ > ½`, are not summable for `0 < σ ≤ ½`, the total rises strictly on `σ > ½` and falls below every level as `σ → ½⁺`.

**What it teaches.** The ground state of the whole system of independent primes sits at the critical line of the wave's `L`-function, `σ = ½` in the analytic variable, `s = 1` in Hartnoll and Yang's: right of it the total minimum is finite and rises with `σ`, at it the total falls to `−∞`, left of it there is no total. The cause is Euler's divergence of `Σ_p 1/p`, the pole of `ζ(2σ)` at `σ = ½`: the same pole that adds one to the order of the product of the densities at the centre (§198) and that condenses the photon's gas (`photon_condenses`).

**Triviality, and what it does not say.** The minima `log(1 − p^{−2σ})` do not depend on the wave, so the statement locates the ground state of the density functional, which is built from `ζ(2σ)`; it does not locate the zeros of a wave's own `L`-function. That sharper sense is Connes and van Suijlekom's Theorem 6.1 in the tree, with H2 and H3 as hypotheses. **Not here:** a ground state that depends on the wave and whose position gives its zeros.

## 203. The torus of complex time, glued by the bang's `a ↦ −a`, is twisted exactly when the universe never turns, 2026-12-28

Tom: "where is the twisting ?", then "Prove it". `Vendor/Whole/Dec28/TwistedTime/` (`ComplexTime`, `Existence`, `TwistedTime`, `RealTime`), `RH.TwistedTime`, 12 theorems with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** `RH.AeonCurve.epochPoint_sheet` (the swap is the translation by `scri`), `RH.HalfTurns.aeon_swaps_are_half_turns`, `RH.SheetSwap.sheet_quotient_isogenous`, `RH.GravityLaw.Friedmann.close_to_flat_universe_iff`; the FLT tree's `PeriodPair.jLattice_surjective`, `PeriodPair.isUniformization_toPoint`; Mathlib's `℘`. The curve was algebraic: no function of time on it.

**In Lean.**
- `IsAeon K a`: `a` meromorphic, `a(0) = 0`, `a'(0) = 1`, `a'² = a⁴ − K a² + 1`; `IsAeon.same` (one solution, by the order of vanishing of the difference), `exists_aeon` (`a = −2(℘ − K/6)/℘'`, `g₂ = 1 + K²/12`, `g₃ = K³/216 − K/6`), `exists_periodPair`, `exists_swap`.
- `shift_of_zero'` (a zero is a shift), `inv_of_pole` (a pole is a crossover, `a(z + x) a(z) = ±1`), `rot` (`−i a(iz)` is the universe of `−K`).
- `two_le_of_swap`, `le_two_of_pole`, `half_loops`; **`IsComplexUniverse.twisted_iff`**, `swap_real_iff`, `swap_imag_iff`, **`twisted_iff_never_turns`**, `isUniverse_near_bang`.

**What it teaches.** The three swaps of the universe (`−1/a`, `1/a`, `−a`) are the three half-way shifts of its time torus, and which one the bang performs is decided by the discriminant. Close to flat the crossover `−1/a` is half the loop of ordinary time and the duality `1/a` half the loop of imaginary time (their signs are computed on the Turok page; in Lean `inv_of_pole` has them up to sign), so the swap is both together and the gluing is twisted (`half_loops`); far from flat the turning points become real and the swap falls into one of the two times. So the sign of Boyle and Turok's discriminant is the topology of the gluing over the reals.

**Triviality.** `Twisted` is defined from the shifts of `a` and does not mention the constants. The flat universe is twisted and `λ = r = κ = 1` is not (`flat_twisted`, `recollapse_not_twisted`). The periods in closed form are section 204, the entropy section 207.

## 204. The loop of ordinary time is twice the universe's conformal length, and the period lattice is two Gauss means, 2026-12-28

Tom: "Prove the length". `Vendor/Whole/Dec28/TwistedTime/Loop.lean`, `Periods.lean`, `RH.TwistedTime`, 10 more theorems in `Axioms.lean`, standard, built under memguard.

**What was there.** `RH.AeonCurve.aeon_length`, `integrableOn_clock` (Dec 25: the aeon's length is finite), `RH.GaussMean.aeon_life` (`π/M(2, √(2 − K))`), `line_step`, `gauss_circle`; the scale factor over complex time of the join above. `GaussMean.lean` says "What is not here: the second period".

**In Lean.** `clock_run` (the size measures the time), **`end_of_time`** (`K < 2`: analytic and positive until `∫₀^∞ clock`, a pole there), `swap_of_turn` (symmetric about a turning point, by the second-order equation), **`turn`** (`K > 2`), **`period_iff`** (for every `K² ≠ 4` the periods are `2 life(K) ℤ + 2 life(−K) iℤ`), `mean_step`, `quarter`, **`life_of_gt`** (`π/M(√(K + 2), √(K − 2))`), `conformalLength_eq_integral`, `conformalLength_eq_mean`, `conformalLength_eq_mean_of_gt`, `IsComplexUniverse.period_iff`.

**What it teaches.** The second period that `GaussMean.lean` lacked is the life of the universe of opposite curvature. One formula covers all universes: the time torus is always a rectangle, its sides the two lives, and what changes at Einstein's static universe is only which half-way point the bang's swap sits at.

**Check.** The closed forms agree with the loops the Turok page computes from its theta functions (6.95452 and 6.04261 at `3κ = 0.6`; 8.6636 and 5.3125 at `3κ = 2.4`). The entropy, the action integrated over the loops, is section 207.

## 205. Turok's φ⁴ field, Ward identity, Krein index and Born rule, on his own objects, 2026-12-28

Tom: "where is turoks krien index, ward identity, born rule, and phi^4 feild here". `Vendor/Whole/Dec28/GhostField/GhostField.lean`, `RH.GhostField`, 15 theorems with `#print axioms`, standard, built under memguard. Drawn on the Turok page as "Turok's field in one plane".

**What was there.** `RH.TurokRecent.perfect_square_line`, `cubic_vertex`, `ghost_swap`; `RH.SharedLink.host_curvature`; `RH.GhostParity.ZeroHost.weakGhost_nonneg` and `Scratch.weakGhost_iff` (the Born rule for a vector, on the zeros of zeta). Under the same words, other objects: `RH.KreinLanger.kernel_card_negEigen_le_one` (index at most one, at a finite level), ym_gap's `ward_two_axis` (Ward identities of Wilson's lattice), `RH.BrandtCells.ward` (a row sum), `RH.GravityLaw`'s `born_probability` (the Born measure of a wave on the table).

**In Lean.** `complete_square`, **`phi4_is_square`**, `phi4_coupling`; `shift_is_boost`, `current_conserved`, **`ward_quartic`**, **`ward_protects_square`**; **`krein_index`**; **`born_total`**, `born_ghost_even`, **`born_weak`**, `born_negative`.

**What it teaches.** One plane carries all four: the norm is `ΩΥ`, the interaction is its square, the shift is the boost that keeps it, and the ghost parity is its reflection. The Ward identity protects the square because `ΩΥ` is the only thing the boost leaves.

**Triviality.** Completing a square, powers of `e^s`, linear algebra, traces: the paper's steps at a point or in finite dimension. **Not here:** the path integral, the renormalisation constants, weak ghost symmetry of the theory's processes. The ghost-parity paper's text is not on disk.

## 206. The densities of the primes in Connes and van Suijlekom's form: a diagonal of Satake traces, whose trace is the density at 0, and Theorem 6.1 with every hypothesis proved, 2026-12-28

Tom: "Join to Connes–vS / Wire the densities' functional to the tree's Connes–van Suijlekom ground states and theorem_6_1". `Vendor/Whole/Dec28/DensityFabric/ConnesJoin.lean`, `RH.DensityFabric`, 33 theorems with `#print axioms` (`AxiomsConnesJoin.lean`), standard, built under memguard.

**What was there.** `RH.ConnesVSQuad.qDensity`, `psiDensity`, `qPt`, `Ub` (`Definitions/Def_U63_ConnesQuadProp41.lean`); `qPt_off_vendored`, `qPt_diag_vendored` (equations (8), (9)), `specialQ_continuousOn_vendored`, `qForm_qDensity_vendored`, `abs_phiV_le_vendored`, `qWeil_lower_vendored`, `H1_weil_vendored`, `theorem_6_1_weil_vendored` (`Vendor/Nov08/ConnesQuadProp41.lean`: H1 is proved for the Weil matrix, H2 and H3 are hypotheses); `RH.ConnesVS.theorem_6_1`, `SpecialQ`, `trunc`, `Idx`, `extZ`, `ftl2`, `hk` (`Definitions/Def_RH_DoorsMisc_ConnesVSFull.lean`, proof through `Solutions`); `riemannHypothesis_of_density_ground_states` (`Vendor/Whole/Nov15/Compositions.lean:150`, any continuous densities `D k` whose ground states' transforms converge to `Ξ`); `RH.Hammer.WeilCohnElkies.hasSum_tower` (`P_r = 1 + 2Σ rᵏ cos kθ`); `integral_poissonK`, `integral_cos_poissonK` (`PrimeLayer`); `integral_shift`, `periodic_poissonK`, `density`, `angle`, `cos_angle`, `radius_mem`, `density_zero`, `functional`, `wave_functional` (`HohenbergKohn`); Mathlib's `Polynomial.Chebyshev.T_real_cos`, `HasSum.of_add_one_of_neg_add_one`.

**In Lean.**
- **`qDensity_reflect_off`**, **`qDensity_reflect_diag`**: for `D` integrable on `[0, L]` with `D(L − y) = D(y)`, `q_{mn} = 0` for `m ≠ n` and `q_{nn} = ∫₀ᴸ D(y) cos(2πny/L) dy` (the sine coefficients of (8) vanish, and the weight `1 − y/L` of (9) reflects to `y/L`).
- **`integral_cos_mul_poissonK`** (`∫₀^{2π} cos(nθ) P_r(θ) dθ = 2πrⁿ`, by the recurrence `r(I_{n+2} + I_n) = (1 + r²) I_{n+1}` from `(1 − 2r cos θ + r²)P_r = 1 − r²`), `integral_sin_mul_poissonK`, **`integral_cos_mul_poissonK_shift`** (`2πrⁿ cos(na)`).
- `classDensity lam σ p θ = (ρ_p(θ) + ρ_p(−θ))/2`, the density of the unordered pair `{θ_p, −θ_p}`; `classDensity_reflect` (`θ ↦ 2π − θ`).
- **`qDensity_class`**: `qDensity (2π) (classDensity lam σ p) m n = if m = n then 2π p^{−σ|n|} cos(|n|θ_p) else 0`; **`qDensity_class_chebyshev`**: inside the light cone the entry is `2π p^{−σ|n|} T_{|n|}(Re λ_p/2√p)`, i.e. `π(α_pⁿ + β_pⁿ)p^{−n(σ+½)}`; **`qDensity_class_one`**: `q_{11} = π Re λ_p p^{−σ}/√p`.
- **`class_trace`**: `HasSum (n ↦ q_{nn}) (2π ρ_p(0))` over `ℤ`; **`wave_trace`**: `Σ b_n n^{−σ} = ζ(2σ) ∏'_p ((Σ'_n q_{nn})/2π)` for `σ > 1`, from `wave_functional`.
- `class_form` (`v·Q_N v = Σ_n q_{nn} v_n²`), `classEnergy_le` (`≤ 2π`), `classEnergy_le_of_ne` (`≤ 2πp^{−σ}` off `0`).
- **`class_specialQ`** (`−Q_p` has the special form with `a = −q_{nn}`, `b = 0`), **`class_H1`** (`λ = −2π`), **`class_H2`** (gap `δ = 2π(1 − p^{−σ})` on `e₀^⊥`), **`class_H3`** (`u = e₀ ∈ ℝ^{Idx 0}`), `ftl2_topState` (`ftl2 e₀ = hk · 0`), **`class_theorem_6_1`**: `RH.ConnesVS.theorem_6_1` applied with every hypothesis proved: every zero of `ftl2 e₀` is real.
- **`class_odd_partner`**, **`class_H2_fails`**, **`negClass_H2_fails`**: for `k ≠ 0`, `v = e_k − e_{−k}` is orthogonal to `e_k + e_{−k}` and `v·Q v = q_{kk} v·v`, so for every `δ > 0` no `λ` at or above the level of `e_k + e_{−k}` (under `Q_p` or `−Q_p`) has the gap.

**What it teaches.** On the circle, Connes and van Suijlekom's matrix of a prime's density is its Fourier side: diagonal, with the traces of the powers of the Satake matrix on the diagonal, the Hecke eigenvalue first. The densities' functional (`wave_functional`) is then a product of traces: `L(ψ, σ) = ζ(2σ) ∏_p tr Q_p/2π`. Theorem 6.1 has a case with no hypothesis left, the top state `e₀` with the gap `2π(1 − p^{−σ})`, which closes as `σ → 0` (Re s = ½ in Hartnoll and Yang's variable), where the density becomes the point mass at `θ_p` (`density_tendsto_delta`).

**Triviality, and what it does not say.** The conclusion of `class_theorem_6_1` is elementary on its own (`(e^{−iz} − 1)/(−iz)` has its zeros at `2πk`); the content is the instance, with H2 and H3 proved, against `theorem_6_1_weil` where they are hypotheses, and the diagonal and trace formulas, which the page checks against the integral (`data-err` 1e−14). The parity pairing `n ↔ −n` is why the instance stops at `e₀`: an even ground state needs a level of its own (`class_H2_fails`). The ground state is `e₀` for every prime, so the door `riemannHypothesis_of_density_ground_states` is not fed. **Not here:** a density without the pairing (the unsymmetrised `ρ_p` gives a non-diagonal matrix, `b_n = −2r^{|n|} sin(nθ_p) ≠ 0`), or a sum over primes placed on one line at `y = n log p` as in the Weil matrix's prime comb.

## 207. Turok and Boyle's gravitational entropy is the action around the loop of imaginary time, and its first law gives the sign of the temperature, 2026-12-28

Tom: "Prove the entropy". `Vendor/Whole/Dec28/TwistedTime/EntropyIntegral.lean`, `Instanton.lean`, `GravitationalEntropy.lean`, `RH.TwistedTime`, 23 more theorems in `Axioms.lean`, standard, built under memguard. Drawn as picture 4 of the Turok page.

**What was there.** The scale factor over complex time and its period lattice (203, 204), `RH.GravityLaw.Friedmann.close_to_flat_universe_iff`, `RH.GaussMean.aeon_life`; for other space-times `RH.GravityLaw.AdsHole.action_euclid` (the same method on the AdS hole), `RH.FabricEntropy.cardy_eq_area`. No action of a universe over its loop.

**In Lean.**
- `Instanton`: along the line half way between poles the scale factor is a pendulum, in closed form (`line_eq`, `loop_of_line`); `loop_action`: the action around the loop is one real integral, `loopE K`.
- `EntropyIntegral`: `loopE_eq` (in the two elliptic integrals), `loopE_two` (`0` at `K = 2`), **`first_law_unit`** (`3E − 2K E' = 4 life(−K)`), `loopE_tendsto`.
- `GravitationalEntropy`: **`exponent_eq`**, `exists_loop`, `entropy_static`, `entropy_pos`, `entropy_neg`, **`first_law`**, **`temperature_neg`**, **`temperature_pos`**, `entropy_flat`, `entropy_eq_rel`, `rel_strictAnti`, `tendsto_deSitter`, `tendsto_flat`, `entropy_strictAnti`, **`never_turns_of_deSitter_lt`**.

**What it teaches.** The first law carries the rest. The derivative in the radiation is the second period of 204, which is a length and so positive; that is why the entropy rises strictly through zero at the static universe, why flat space has the most, and why the threshold at one de Sitter entropy exists (the turning side is trapped between `0` and de Sitter's). With the total energy zero, gravity has energy `−U`, so the positive derivative in `U` is Boyle and Turok's negative temperature for a universe that never turns.

**Whose it is.** The exponent, its invariance under deforming the contour, the values for static, flat and empty universes, "the larger the entropy, the flatter" and the signs of the temperature are Turok and Boyle's (arXiv:2201.07279, 2210.01142; both read whole). The first law and the threshold at one de Sitter entropy are in neither paper; their example is a thousand de Sitter entropies, with curvature at most a hundredth.

**Triviality.** The exponent is defined from the scale factor over complex time and the action; that it is real, does not depend on the line and has the loop as its derivative are theorems. **Check.** The formula gives the paper's Table I to eight digits at `K = 2.5, 3, 5`, and the action summed along three loops of the theta-function solution on the page agrees with it to `10⁻¹⁴`. The radiation's entropy is section 211. **Not here:** that the number counts states; dust; their temperature in ordinary time, `∮ a dη`; open universes with `3κ < −2√(λr)`; the perturbations.

## 208. σ is the defect: the purity of a prime's density is coth(σ log p), the doubling defect of one Bose mode, and over all the primes the primon gas's 2 log ζ(2σ) − log ζ(4σ), 2026-12-28

Tom: "thats perfect that sigma is the defect", "Prove it". `Vendor/Whole/Dec28/DensityFabric/DoublingDefect.lean`, `RH.DensityFabric`, 16 theorems with `#print axioms` (`AxiomsDoublingDefect.lean`), standard, built under memguard.

**What was there.** `RH.GapSurvival.partition`, `doublingDefect` (`2 log Z(t) − log Z(2t)`), `doublingDefect_eq` (the collision entropy `−log Σ ρ_i²`), `doublingDefect_le` (`≤ 2(H − 1)e^{−dt}` for a gap `d`), `Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean`, for a finite set of states; `RH.Hammer.WeilCohnElkies.hasSum_tower`; §206's `integral_cos_mul_poissonK`; §202's `sq_rpow_neg`; `integral_shift`, `periodic_poissonK`, `density`, `radius_mem` (`HohenbergKohn`); Mathlib's `riemannZeta_eulerProduct_hasProd`, `zeta_eq_tsum_one_div_nat_cpow`, `intervalIntegral.hasSum_integral_of_dominated_convergence`. The tree's other defects (`boxDefect`, `TwoCubes`, the Yang–Mills box) are the same formula `Z(2L)/Z(L)²` on lattice volumes.

**In Lean.**
- **`integral_sq_poissonK`**: `∫₀^{2π} P_r² = 2π(1 + r²)/(1 − r²)` for `0 < r < 1`: `P_r · P_r = P_r + 2Σ_k rᵏ cos(kθ) P_r`, integrated term by term (dominated by `rᵏ (1 + r)/(1 − r)`, `poissonK_le_bound`) with the harmonics `2πrᵏ`.
- `purity lam σ p = (1/2π)∫₀^{2π} ρ_p²`; **`purity_eq`**: `(1 + p^{−2σ})/(1 − p^{−2σ})`; **`purity_eq_coth`**: `cosh(σ log p)/sinh(σ log p)`; `one_le_purity`.
- `boseZ p β = (1 − p^{−β})⁻¹`, **`hasSum_boseZ`**: `= Σ_n e^{−β n log p}`; **`bose_doubling`**: `2 log Z_p(2σ) − log Z_p(4σ) = log purity`; **`doublingDefect_bose_tendsto`**: `RH.GapSurvival.doublingDefect (fun n : Fin (N + 1) => n log p) (2σ) → log purity`.
- **`log_purity_le`**: `0 ≤ log purity ≤ 2r²/(1 − r²)`, `r² = e^{−(log p)(2σ)}`.
- **`purity_hasProd`**: `∏_p purity_p = ζ(2σ)²/ζ(4σ)`, `σ > ½`; `primonZ β = Σ_n n^{−β}`, **`primonZ_eq`** (`= ζ(β)`, `β > 1`), `primonZ_pos`; `totalDefect`, `summable_log_purity`, `exp_totalDefect`; **`totalDefect_eq_doubling`**: `Σ_p log purity_p = 2 log primonZ(2σ) − log primonZ(4σ)`.

**What it teaches.** `σ` enters a density only through `r = e^{−σ log p}`, and the density's purity is `coth(σ log p)`, a function of `σ log p` alone. Through the charge (the density's Fourier coefficients are the sector weights `r^{|Q|}`, `density_charge`) it is the inverse collision probability of one Bose mode of energy `log p` at `β = 2σ`: sharp in the angle, spread in the quanta. Large `σ` freezes the mode and the defect is `≈ 2e^{−dt}` with `d = log p`, `t = 2σ`, `GapSurvival`'s two-level bound; `σ → 0` (Re s = ½ in Hartnoll and Yang's variable) makes it unbounded. Over the primes the defects add to the primon gas's doubling defect `2 log ζ(2σ) − log ζ(4σ)`, infinite at `σ = ½`, the pole that places the ground state there (§202); at `σ = 1` it is `log(5/2)`. The same `σ log p` opens the Connes–van Suijlekom gap `2π(1 − e^{−σ log p})` (§206).

**Triviality, and what it does not say.** Parseval for Poisson's kernel is classical, proved here; `bose_doubling` and `purity_eq_coth` are algebra after it; `totalDefect_eq_doubling` is Euler's product. The purity does not depend on the wave. `doublingDefect_bose_tendsto` uses the tree's definition by name, for the Bose mode; the primon gas itself is infinite and is not a `Fintype` instance of it. The page checks the identities numerically (`data-err` 1e−15).

## 209. The densities' defect is the Yang–Mills box defect: one prime's mode has box defect 1 − tanh(σ log p), passes the one-box test exactly when p^{2σ} > 159, and the test's rate tends to log p; the primon box is a `Box`, 2026-12-28

Tom: "tie the defect to the Yang–Mills box defect". `Vendor/Whole/Dec28/DensityFabric/BoxDefect.lean`, `RH.DensityFabric`, 14 theorems with `#print axioms` (`AxiomsBoxDefect.lean`), standard, built under memguard.

**What was there.** `RH.OneBox.boxDefect` (`1 − Z(2L₀, 2L₀, 2L₀, 2L₀)/Z(L₀, 2L₀, 2L₀, 2L₀)²`), `uniformGap_of_box`, `transfer_hasRatio_of_box` (rate `−log(80u)/L₀`), `SmallBox` (`Dec23/OneBox/OneBox.lean`); `boxZ`, `box_boxZ` (`BoxTorus.lean`); the abstract `Spectral`, `Box` (positive, symmetric in the four periods, a sum of powers in each), `Spectral.double`, `exists_top`, `Box.purity_cube` (`Doubling.lean`); `RH.DefectClimb.cubeDefect` (`16 ×` ym_gap's `StiffnessDoor.doublingDefect`, `TwoCubes.lean`); `RH.SpectralWeight` (`Dec25/SpectralWeight/DoublingDefect.lean`, `trace_doubling`); `RH.GapSurvival.doublingDefect`; §208 (`boseZ`, `purity_eq`, `purity_eq_coth`, `primonZ`, `totalDefect_eq_doubling`, `summable_log_purity`).

**In Lean.**
- **`boxDefect_eq_exp`**: `boxDefect N β L₀ = 1 − exp(−(2 log Z(L₀, 2L₀, 2L₀, 2L₀) − log Z(2L₀, 2L₀, 2L₀, 2L₀)))`, `β ≥ 0`.
- `bose_period` (`Z_p(2t)/Z_p(t)² = (1 − p^{−t})/(1 + p^{−t})`), **`boseBox_defect`** (`1 − Z_p(2t)/Z_p(t)² = 2p^{−t}/(1 + p^{−t})`), **`boseBox_defect_tanh`** (at `t = 2σ`: `1 − tanh(σ log p)` and `1 − 1/purity`).
- **`spectral_bose`**: `RH.OneBox.Spectral (n ↦ Z_p(n h))`, eigenvalues `p^{−kh}`, any step `h > 0`.
- **`bose_smallBox_iff`**: the box defect at `2σ` is `< 1/80` iff `159 < p^{2σ}`.
- **`bose_box_rate_tendsto`**: `−log(80 u(t))/t → log p` as `t → ∞`.
- `primonBox s t a b c = if tabc = 0 then 1 else primonZ(s·tabc)`; **`box_primonBox`**: `RH.OneBox.Box (primonBox s)` for `s > 1`; `primonBox_purity_cube` (`Box.purity_cube` on it).
- **`primonBox_purity`** (`Z(2L₀, …)/Z(L₀, 2L₀, …)² = e^{−totalDefect(4sL₀⁴)}`), **`hasProd_tanh`** (`∏_p tanh(σ log p) = e^{−Σ_p log coth(σ log p)}`, `σ > ½`), **`primonBox_defect_prod`** (`∏_p tanh(4sL₀⁴ log p) = 1 − box defect`).

**What it teaches.** The box defect and the density defect are one functional, `1 − Z(2t)/Z(t)²`, of a partition function that is a sum of powers: the weight off a pure state when the period doubles. On one prime it is computed in closed form, `1 − tanh(σ log p)`, so the one-box test becomes `p^{2σ} > 159` and the rate it certifies, `−log(80u)/2σ`, converges to the true gap `log p` (slowly: `log p − log 160/2σ + o(1/σ)`): the criterion loses nothing in the limit. The period of the box is twice the density's `σ`; the line `σ = 0` is where the box defect is `1` and the test cannot pass. Over all the primes the box defect is `1 − ∏_p tanh(σ log p)`.

**Triviality, and what it does not say.** `boxDefect_eq_exp` is `exp ∘ log`; the Bose formulas are algebra after §208; the rate is an elementary limit; `primonBox_defect_prod` is Euler's product through §208. `box_primonBox` is the one check that is about the tree's structure: the primon gas meets the four `Box` axioms, so the one-box theorems apply with nothing translated. The primon box is not a gauge theory: its energies `s·abc·log n` grow with the slice and its gap with the volume. Nothing here bounds the Yang–Mills box defect at weak coupling, which stays the open input of link 5.

## 210. The density defect is a function of the condensate fraction c = 1 − p^{−2σ}, and the condensate of all the primes, 1/ζ(2σ), evaporates at the critical line, 2026-12-28

Tom: "tie the density defect to the condensate fraction". `Vendor/Whole/Dec28/DensityFabric/CondensateFraction.lean`, `RH.DensityFabric`, 18 theorems with `#print axioms` (`AxiomsCondensateFraction.lean`), standard, built under memguard.

**What was there.** `RH.Condensation.Condensed z n ε` (one state carries `≥ 1 − ε` of `z n` in a spectral representation), `defect_le_of_condensed` (box defect `≤ 2ε`), `condensed_of_defect`, `uniformGap_of_condensed`, `condensed_of_smallBox` (`Dec27/Condensation/Condensation.lean`, the Yang–Mills gap as one box condensing); `RH.Hysteresis` (`vacuum_condenses`, `gas_condenses_at_barrier`, `Dec28/Hysteresis/Bose.lean`); `photon_condenses`; §202 (`groundEnergy`, `groundEnergy_eq_min`, `exp_totalGround`, `totalGround_tendsto_atBot`, `summable_groundEnergy_iff`); §200 (`density_zero_split`); §208, §209 (`boseZ`, `purity_eq`, `purity_eq_coth`, `boseBox_defect`, `primonZ_eq`).

**In Lean.**
- `condFrac p σ = 1 − p^{−2σ}`; `condFrac_eq` (`1 − (p^{−σ})²`), `condFrac_mem` (`0 < c < 1`), **`condFrac_eq_weight`** (`c = 1/Z_p(2σ)`).
- `hasSum_bose_pow`, **`bose_condensed`**: `Condensed (m ↦ Z_p(mh)) n (p^{−nh})`, the empty state at `i₀ = 0`.
- **`condFrac_eq_exp_ground`** (`c = e^{groundEnergy σ p}`), **`min_eq_log_condFrac`** (minimum of the grand functional `= 2π log c`).
- **`purity_condFrac`** (`(2 − c)/c`), **`tanh_condFrac`** (`tanh(σ log p) = c/(2 − c)`), **`boxDefect_condFrac`** (`2(1 − c)/(2 − c)`).
- **`tree_bound`**: `defect_le_of_condensed` on the mode at `n = 2`, step `σ`: box defect `≤ 2(1 − c)`; **`defect_ratio_tendsto`**: box defect over `1 − c` tends to `2` as `σ → ∞`.
- **`gap_condFrac`**: `2π(1 − p^{−σ}) = 2π(1 − √(1 − c))`; **`density_zero_condFrac`**: `ρ_p(0) = c · (1 − 2p^{−σ} cos θ_p + p^{−2σ})⁻¹`.
- **`exp_totalGround_eq`** (`e^{totalGround σ} = 1/primonZ(2σ)`), **`hasProd_condFrac`** (`∏_p c_p = 1/ζ(2σ)`, `σ > ½`), **`primon_condensed`** (`Condensed (m ↦ primonZ(ms)) n (1 − 1/primonZ(ns))`, the state `k = 1`), **`condensate_evaporates`** (`1/ζ(2σ) → 0` as `σ → ½⁺`).

**What it teaches.** One number per prime carries the defect: the condensate fraction `c_p` of a Bose mode of energy `log p` at `β = 2σ`. The Gibbs minimum is its logarithm, the purity `(2 − c)/c`, the box defect `2(1 − c)/(2 − c)`, the Connes–van Suijlekom gap `2π(1 − √(1 − c))`; the density at `θ = 0` is `c` times the Euler factor, the only part that sees the wave. `σ → 0` (Re s = ½ in Hartnoll and Yang's variable) is `c → 0`: no condensate, box defect 1, gap 0, the density a point mass. Large `σ` is `c → 1`, where the box defect is twice the uncondensed fraction: the tree's factor 2 is attained. Over all the primes the condensate is the primon gas's vacuum weight `1/ζ(2σ)`, and it evaporates at `σ = ½`, the pole of `ζ(2σ)`, the same place the ground-state energy of all the primes falls to `−∞` (§202) and their defect becomes infinite (§208).

**Triviality, and what it does not say.** The identities are algebra in `p^{−σ}` after §200–§209; `tree_bound` is the tree's theorem applied, and `defect_ratio_tendsto` shows the constant is sharp; `hasProd_condFrac` and `condensate_evaporates` are Euler's product and §202. The condensate fraction does not depend on the wave. Nothing here is about the Yang–Mills box at weak coupling, whose condensation stays open.

## 211. The entropy of the radiation: the gas of Planck modes on the three-sphere is E₄, and it decides whether the universe turns, 2026-12-28

Tom: "Prove the radiation's entropy". `Vendor/Whole/Dec28/RadiationEntropy/` (`ModeSums`, `SphereGas`, `SphereModes`, `ExactEnergy`, `Lemniscate`, `RadiationEntropy`), `RH.RadiationEntropy`, 40 theorems with `#print axioms` (`Axioms.lean`), standard, built under memguard. Drawn as picture 5 of the Turok page.

**What was there.** `RH.GravityLaw.RootIILimit.Planck`: one mode (`mode_thermal`, `entr_bose'`), its integrals in one dimension (`integral_entF = π²/3`), the circle with its flip through `E₂` and `η` (`kos_flip`). `SpherePacking.finrank_harmonicHomogeneousSubmodule`; `RH.RotorLeeYang.lap`, `spectral`; `SPPort.E₄_S_transform`; `RH.OneUnit.scalar_zero_point`, `light_zero_point` (`1/240`, `11/120` as values of `ζ`). Section 207 for the gravitational entropy. Nothing joined the Planck modes to a sphere, or to a universe.

**In Lean.**
- `SphereModes`: `modes_count` (`(l + 1)²`), `modes_frequency`, `wave_solves_iff` (the conformal wave equation has the whole numbers as frequencies).
- `SphereGas`: **`gasEntropy_boltzmann`**, `gas_trace`, **`gas_first_law`**, `gas_limits`; fermions by `ent_fermi` (`Φ(x) − Φ(2x)`), which gives the `7/8`.
- `ExactEnergy`: **`cub_eq_E4`**, `cub_flip`, **`scalar_exact`**, `light_exact`.
- `RadiationEntropy`: **`stefan_boltzmann`**, `adiabatic`, `light_first_law`, **`radEntropy_curv`**, **`never_turns_iff_radiation`**, `entropy_lt_iff`, `total_lt_iff`, **`entropy_flat_radiation`**, `turok_D`, `entropy_per_radiation`, `entropy_ratio_flat`. `Lemniscate`: `ellK_eq` (`K(½) = Γ(¼)²/(4√π)`).

**What it teaches.** The frequencies of a conformal field on the three-sphere are whole numbers, so its heat is a sum over `n`, and the square in the count of modes lifts the circle's `E₂` to `E₄`. The flip `y ↦ 1/y` exchanges the two ends: the lowest energy `½ζ(−3)` at one is Stefan and Boltzmann's `T⁴` at the other. For the universe, `S_r` is the one invariant: the size drops out, `K` is a function of `S_r/S_Λ^{3/4}`, and Einstein's static universe sits at `S_r⁴ = (π⁴g/720) S_Λ³`. So the trichotomy of 203 is a statement about one entropy.

**Whose it is.** The comparison of `S_g` with `S_r`, its figure, `Tr e^{−βH} = e^{S − βU}`, the adiabatic invariance and `D` are Turok and Boyle's (arXiv:2201.07279); the laws of radiation are Stefan's, Boltzmann's and Planck's; that such sums over modes are modular is known (Cardy 1991; Kutasov and Larsen 2001). The threshold and the exact constant are not in their paper.

**Triviality, and what it does not say.** `adiabatic` is the scale invariance of the sums. The statements about the universe use the law for short waves (`lightEntropy`), which `stefan_boltzmann` proves to be the limit of the gas, not the gas at a finite temperature. **Check.** At `T√κ⁻¹ = 1/2, 1, 3` the sum over modes agrees with `scalar_exact` to `10⁻¹⁵`, light on the page likewise. The counts `2(n² − 1)` of light and `2(ν² − ¼)` of a Weyl fermion are section 213. **Not here:** interactions; `g` changing with temperature; that `S_g` counts states.

## 212. The condensate is the neutral channel of Hartnoll and Yang's gas, a photon of each charge per pair, and it evaporates at s = 1, where the photon condenses at every prime, 2026-12-28

Tom: "tie the condensate to the photon condensing at s = 1". `Vendor/Whole/Dec28/DensityFabric/PhotonCondensate.lean`, `RH.DensityFabric`, 13 theorems with `#print axioms` (`AxiomsPhotonCondensate.lean`), standard, built under memguard.

**What was there.** `RH.FabricEntropy.gas` (`αᵃβᵇρ^{a+b}`), `gas_hasSum`, `hecke_factor_split`; `RH.ChemicalPotential.photon_potential` (`√q e^{±η} = (q, 1)`), `photon_condenses` (the photon's gas at `q^{−s}` converges iff `s > 1`), `sector_hasSum` (the sector of charge `Q` is `r^{|Q|}/(1 − r²)`), `prime_summable_iff`, `average_neutral` (`ChargedGas.lean`); `RH.Hysteresis.gas_strip`, `gas_condenses_at_barrier` (`Hysteresis/Bose.lean`); `zetaShift`, `zetaShift_order` (§198, `AllPrimes.lean`); §202, §210 (`summable_groundEnergy_iff`, `condFrac`, `hasProd_condFrac`, `condensate_evaporates`).

**In Lean.**
- **`gas_neutral`** (`gas α β ρ (n, n) = (αβρ²)ⁿ`), **`neutral_hasSum`** (`(1 − αβρ²)⁻¹`), **`neutral_eq_photon`** (`αβ = q ⟹ gas α β ρ (n, n) = gas q 1 ρ (n, n)`).
- `neutral_fugacity` (`p · (p^{−s})² = p^{−(2s−1)}`), **`neutral_is_bose`** (at `ρ = p^{−s}`, `s > ½`: the neutral sector is `boseZ p (2s − 1) = (condFrac p (s − ½))⁻¹`).
- `photon_fugacity`, **`photon_vacuum`** (`HasSum (gas p 1 (p^{−s})) ((1 − p^{1−s})(1 − p^{−s}))⁻¹`, `s > 1`), **`photon_vacuum_tendsto`** (`(1 − p^{1−s})(1 − p^{−s}) → 0` as `s → 1⁺`).
- **`photon_iff_neutral`**: `Summable (gas q 1 (q^{−s})) ↔ Summable (groundEnergy (s − ½))` for `s > ½` and every prime `q`.
- **`neutral_hasProd`** (`∏_p condFrac p (s − ½) = 1/primonZ(2s − 1)`, `s > 1`), **`neutral_eq_zeta`** (`= riemannZeta (2s − 1)`, which is `zetaShift s` by definition), **`neutral_condensate_tendsto`** (`→ 0` as `s → 1⁺`).
- **`neutral_at_photon_point`**: at `s = 1`, `αβ(p^{−1})² = p^{−1}`, and the neutral sector at `p` is `(1 − p^{−1})⁻¹`.

**What it teaches.** The Bose mode behind the condensate (§208–§210) is the neutral channel of Hartnoll and Yang's charged gas, and since `αβ = q` for every wave, a neutral pair is a photon of each charge: this is why the condensate is blind to the wave. The pair's exponent is the sum of the photon's two, `2s − 1 = (s − 1) + s`, so the neutral channels of all the primes are `ζ(2s − 1) = zetaShift s`, and their pole `2s − 1 = 1` is `s − 1 = 0`, the photon's charge `+1` quanta becoming free. At `s = 1` the photon condenses at every prime (its empty state empties) and the neutral pairs of all the primes condense together (their empty state `1/ζ(2s − 1)` empties) because a pair then costs one photon of charge `−1`, `1/q`, and `Σ 1/q` diverges. The same pole is the `+1` of `rank + 1` in the product of the densities (§198) and the place where the ground state of all the primes sits (§202, at `σ = ½`).

**Triviality, and what it does not say.** `gas_neutral`, `neutral_eq_photon`, `neutral_at_photon_point` are algebra; `neutral_is_bose` a geometric series; `photon_iff_neutral` is the tree's `photon_condenses` beside Euler's `Σ 1/p = ∞` through `summable_groundEnergy_iff`; the global statements are §210 at `σ = s − ½`. The photon's own product over all the primes, `ζ(s)ζ(s − 1)`, has its pole at `s = 2`; what coincides at `s = 1` is the photon at each prime and the neutral channels of all of them. In the tree's language (`RH.Condensation.Condensed`) the condensate is the empty state; Bose–Einstein condensation of a mode empties it.

## 213. The modes of light and of a Weyl fermion on the three-sphere, counted from their field equations, 2026-12-28

Tom: "Prove the mode counts for light and fermions". `Vendor/Whole/Dec28/RadiationEntropy/` (`SolidHarmonics`, `LightModes`, `LightHands`, `WeylModes`, `WeylCount`, `ModeCounts`), `RH.RadiationEntropy`, 29 more theorems in `Axioms.lean`, standard, built under memguard. Drawn as picture 6 of the Turok page.

**What was there.** `SpherePacking.harmonicHomogeneousSubmodule`, `finrank_harmonicHomogeneousSubmodule`, `homogeneousLaplacian_surjective` and Fischer's inner product (the metric codes); `modes_count` (211); `RH.OneUnit.light_zero_point`, which takes `2(n² − 1)` as given; `RH.DiracTwistor.maxwell_iff` and the Dirac equation in flat and Kerr space-time. No count of the solutions on a sphere.

**In Lean.**
- Light: `conformal_four`, `cylinder_metric`, `lightModes l` (homogeneous solutions of Maxwell's equations with `x · V = 0`), `mem_lightModes_iff`, **`light_count`**; `curl_eps`, `curl_rsq`, **`curl_curl`**, `light_wave_iff`, **`light_count_hand`**, **`light_complete`**; `hopf_light`, `hopf_hand`, `hopf_circle`.
- Spinors: `quat_clifford`, `bar_weyl`, `weyl_slashBar`, `lapC_surj`, `dirac_rsq`, `weyl_iff_dirac`, `dirac_pos`, `dirac_neg`, `weyl_wave_iff`, **`weyl_count`**, **`fermion_count`**, **`weyl_complete`**.
- `har_dense` (on the sphere every polynomial is a sum of harmonics); **`gasEntropy_modes`**, `gasEnergy_modes`, `stefan_boltzmann_modes`.

**What it teaches.** The three counts are one statement, that a first or second order operator is onto: `n² = P(l) − P(l − 2)` for the Laplacian, `4n² − (n − 1)² − (n + 1)² = 2n² − 2` for the divergence and the radial part, `2(P(l + 1) − P(l))` for Weyl's operator, `P` the number of homogeneous polynomials. The missing constants, `−2` for light and `−½` for a Weyl fermion, are what the gauge condition and the half-integer frequencies cost; they are the `E₂` beside the `E₄` in `light_exact`. The spinor's count is the statement that Weyl's operator is a square root of the Laplacian.

**Triviality, and what it does not say.** The spaces are defined by the field equations and the ranks are theorems. The completeness is for polynomial fields on the sphere; that smooth fields are limits of them is not said. The counts are known physics. **Check.** Exact ranks modulo a prime for `l = 0, …, 4`: `0, 6, 16, 30, 48` and `2, 6, 12, 20, 30`. **Not here:** gravitons and the higher spins. That two circles of the lowest mode are linked once is section 218.

## 214. The photon condensing is the +1 of rank + 1: ord₁ ∏ρ_p(0) + ord₁ L(photon) = rank, the photon's pole at s = 1 having the order of one prime's charge +1 channel, 2026-12-28

Tom: "tie the photon condensing to the rank + 1". `Vendor/Whole/Dec28/DensityFabric/PhotonRank.lean`, `RH.DensityFabric`, 14 theorems with `#print axioms` (`AxiomsPhotonRank.lean`), standard, built under memguard.

**What was there.** `zetaShift`, `zetaShift_order`, `densityL`, `densityL_order`, `curve_density_product` (§198, `AllPrimes.lean`); `RH.CascadeBridge.photon_carries_zeta_vendored`, `hecke_photon_eigen`, `LSeries_sigmaAway_vendored` (`Vendor/Nov02/CascadeBridge.lean`: the photon eigenvector at level `q` has `L`-series `ζ(s)ζ(s − 1)(1 − q^{1−s})`, "THE PHOTON CARRIES ζ"); `RH.ChemicalPotential.photon_condenses`; §212 (`neutral_eq_zeta`); `isLFunction_curveL`, `order_curveL_eq_finrank`, `analyticOrderAt_curveL_ne_top` (`WeakBSDProof.lean`); Mathlib's `riemannZeta_residue_one`, `riemannZeta_zero`, `differentiableAt_riemannZeta`, `meromorphicOrderAt_mul`, `meromorphicOrderAt_inv`, `AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero`.

**In Lean.**
- `photonL s = ζ(s) ζ(s − 1)`; **`zeta_order_one`** (`ζ` has order `−1` at `1`, by the argument of `zetaShift_order`), `analyticAt_zeta_sub_one`, **`photonL_order`** (`−1 + 0`, `ζ(0) = −½`).
- **`photonL_order_eq_zetaShift`** (equal orders), **`photonL_div_zetaShift_tendsto`** (`ζ(s)ζ(s − 1)/ζ(2s − 1) → −1` on `𝓝[≠] 1`, from `(s − 1)ζ(s) → 1`, `ζ(s − 1) → −½`, `(s − 1)ζ(2s − 1) → ½`).
- `plusFactor q s = 1 − q^{1−s}`, `plusFactor_eq` (`1 − exp(log q · (1 − s))`), **`plusFactor_order`** (analytic, order `1` at `s = 1`, derivative `log q`), **`plusChannel_order`** (`(1 − q^{1−s})⁻¹` has order `−1`).
- `photonLevel q s = photonL s · plusFactor q s`; **`photonLevel_order`** (order `0` at `1`); **`photon_carries_zeta_order`** (the tree's level-`q` photon eigenvector has `L`-series `photonLevel q` for `Re s > 2`, with no pole at `1`).
- **`neutral_condensate_order`** (`1/ζ(2s − 1)` has order `1` at `1`); `curveL_order` (`ord₁ curveL E = rank`).
- **`rank_plus_one_photon`**: `∃ c G` (tempered, the product of the densities converging to `densityL (curveL E) G` for `σ > 1`) with `ord₁ densityL + ord₁ photonL = ord₁ curveL E = rank`.
- **`rank_plus_one_local`**: `∃ G`, `ord₁ densityL + ord₁ (1 − q^{1−s})⁻¹ = rank`, at every prime `q`.

**What it teaches.** The product of a curve's densities is `L(E, s)` times the neutral condensate `1/ζ(2s − 1)`, divided by `G`; the condensate vanishes at `s = 1` to the order of the photon's pole. Three poles at `s = 1` have the same order `−1`: the photon's `L`-function (from `ζ(s)`, all the primes' charge `−1` quanta), the neutral channel of all the primes (`ζ(2s − 1)`, with ratio `−1` to the photon's), and the charge `+1` channel at any single prime (the divergence of `photon_condenses`). Removing that one channel, the photon at level `q` of `photon_carries_zeta`, removes the pole. So `rank + 1 = rank − ord₁ L(photon)`: the extra zero of the product of the densities at the centre is one prime's worth of photon condensation, and the rank is what remains.

**Triviality, and what it does not say.** The orders copy `zetaShift_order` and use Mathlib's order-one criterion; the ratio `−1` is three limits; the rank statements are `curve_density_product` with these orders substituted, so `rank_plus_one_photon` is the identity `(r + 1) + (−1) = r` read with names. The content is that the `+1` has the photon's order and the photon's location, exactly, and that one prime's channel carries it. The photon's global product `ζ(s)ζ(s − 1)` has a second pole at `s = 2`, away from the centre.

## 215. Arkani-Hamed's sector k is a Morse index, his loops are events of a (2, 2) space-time, and half of time is Euler's factor, 2026-12-28

Tom: "should we dig in deep into Nima's work and do a through deep dive page on the viewer and start to link more stuff", "you need to read nima's important work in full", "lets get the important one and work we can come back to the other
ones later". Read whole: arXiv:1312.2007, 1704.05069, 1709.02813, 2611.41424, 2412.19881, 2512.23795, 2312.16282, 1912.11764, 1906.10100, hep-th/0601001; notes and the list of what is left: `literature/papers/arkanihamed_reading_notes.md`.
Lean: `Vendor/Whole/Dec28/ArkaniHamed/{ArkaniHamedJoin, LoopLight}.lean`, `RH.ArkaniHamedJoin`, standard axioms. Page: `dag/viewer/arkanihamed.html` (`scripts/arkanihamedview.py`).

- **`helicity_is_index`**: plane vectors `z_0, …, z_{K+1}` with `⟨i i+1⟩ > 0` and `⟨0 j⟩ ≠ 0`. After the scaling `scl` that makes `⟨i i+1⟩ = 1`, `z_{j+2} = c_j z_{j+1} − z_j` with `c_j = ⟨j j+2⟩`, so `⟨0 j⟩ = solR c j` (`height_eq`) and the number of sign flips
  is the number of negative squares of `chainOp c K`. In arXiv:1704.05069, (5.6), that number is the amplituhedron's `k` at `m = 2`.
- `oneLoop_line`, `oneLoop_poles`: §10 of arXiv:1312.2007 at `k = 0` is `amplituhedron 2 2 Z`. The viewer page had said that everything in the tree is for tree diagrams; corrected.
- **`loop_eq_interval`**, `loops_meet_iff`: the loop `[1 x 0 −w; 0 y 1 z]` is the point `(x, −w, y, −z)` and the bracket of two loops is the interval between them.
- `halfTime`, **`born`**, `half_split`, `full_odd`: `(1 − r e^{iθ})⁻¹` is the sum over half of time, `poissonK r θ = (1 − r²)|·|²`, and at `θ = 0` the full sum is odd in the energy. The one-mode analogue of arXiv:2512.23795, (33).
- `pentagon_u`, `frieze_rule`, `golden_u`: `u₁₃ + u₂₄u₂₅ = 1`; `ΔᵢⱼΔᵢ₊₁ⱼ₊₁ = Δᵢⱼ₊₁Δᵢ₊₁ⱼ + 1` on a triangulation, so `u` is rational there; `1/φ` at the regular pentagon.

**What it teaches.** The three counts the tree had for a bench of lenses, the times its light crosses the axis, its negative squares and its laps, are the amplituhedron's flips, its helicity sector and (halved) its winding.

**Triviality, and what it does not say.** `height_eq` is one Plücker relation used at each step and the count is `chain_index_heights`; `loop_eq_interval` is a determinant; `born` is the kernel's definition with its denominator read as a norm. The projection from `amplituhedron k 2 Z` to the plane, and that it has exactly `k`
flips, are in the paper and not in Lean. Nothing here is an amplitude. **Corrected:** the open item "the wavefunction read off the cosmohedron as its canonical form": the authors say it is not (arXiv:2611.41424, p. 6; the recipe is arXiv:2412.19881, (34)-(35)).
**Where the match stops:** in arXiv:1906.10100, (35), the rapidity doubles and the spin factor is unchanged. `RH.DoubleCopy` has the rapidity (`gravity_vacuum`); its doubled angle (`gravity_matter`) belongs to matter in a Hecke step and has not been shown to be a spin.

## 216. The deep Riemann hypothesis at the centre, wired to the product of the densities: ρ_p(0) = (1 − 1/p)/(N_p/p), and under the deep form and Mertens the truncated product falls like (log x)^{−(rank+1)}, 2026-12-28

Tom: "The RH is proved", "Wire it". `Vendor/Whole/Dec28/DensityFabric/DeepCentre.lean`, `RH.DensityFabric`, 8 theorems with `#print axioms` (`AxiomsDeepCentre.lean`), standard, built under memguard.

**What was there.** `RH.DensityFunctional.curveL_zero_re_eq_one` (the Riemann hypothesis for `L(E, s)`, OpenAI's `EllipticRank.arithmetic`, ported); `RH.DRHDoors.DeepRHZeta`, `DeepRHChar`, `primeSeriesRight_of_ne_zero_limit` (Conrad's step), `RH.ClockSum` (`Vendor/Whole/Nov21/DrhChallenge/`); `curve_density_product`, `exists_presentation`'s Frobenius clause (§198); `condFrac` (§210); Mathlib's `Real.eulerMascheroniConstant`, `Real.cos_arccos`. Not in the tree (searched by name in Vendor, Theorems, Definitions, Mathlib): Mertens' product theorem (only the Mertens function `M(x)`), and any deep form for `L(E, s)`.

**In Lean.**
- `eulerInvCentre c p = 1 − c/√p + 1/p` (`= N_p/p` when `√p c = a_p`); **`density_centre`**: `poissonK (p^{−½}) (arccos (c/2)) = (1 − 1/p)/eulerInvCentre c p` for `|c| ≤ 2`; **`density_centre_condFrac`**: `= condFrac p ½ / eulerInvCentre c p`.
- `centreProduct c x = ∏_{p ≤ x} eulerInvCentre`, `densityCentreProduct c x = ∏_{p ≤ x} ρ_p(0)|_{σ=½}`, `mertensProduct x = ∏_{p ≤ x}(1 − 1/p)`; **`mertensProduct_eq_condFrac`**; **`densityCentreProduct_eq`**: `densityCentreProduct = mertensProduct / centreProduct`, every `x`.
- Named hypotheses: `MertensProduct` (`mertensProduct x · log x → e^{−γ}`), `DeepRHCentre c r C` (`C > 0`, `centreProduct c x/(log x)^r → C`).
- **`density_centre_asymptotic`**: `densityCentreProduct c x · (log x)^{r+1} → e^{−γ}/C`; **`density_centre_exponent`**: `log densityCentreProduct / log log x → −(r + 1)`.
- **`curve_density_centre`**: for every elliptic curve over ℚ, `∃ c G` with `|c| ≤ 2`, the Frobenius clause, `ord₁ densityL = rank + 1`, and for every `C`, `DeepRHCentre (onNat c) rank C → MertensProduct →` both asymptotics with exponent `rank + 1`.

**What it teaches.** At the centre each density factors into the condensate fraction `1 − 1/p` (the neutral channel, the photon's) and the curve's `p/N_p`. Mertens' theorem gives the condensates their `(log x)^{−1}`, the `+1`; the deep form gives the curve its `(log x)^{−r}`; the truncated product therefore sees `rank + 1`, the order of the continuation. With RH for `L(E, s)` proved, the deep form is the one statement left for the truncated product, one log beyond RH's error term. For rank 2 the product falls like `(log x)^{−3}`; the page shows `∏ρ·(log x)³` for 389a between 0.08 and 0.10 up to `x = 5000`, and Mertens' `∏(1 − 1/p) log x = 0.56055` against `e^{−γ} = 0.56146`.

**Triviality, and what it does not say.** `density_centre` and `densityCentreProduct_eq` are identities; the asymptotics are limit algebra; the two named hypotheses are not proved. `DeepRHCentre` is open (the deep form at the centre). `MertensProduct` is a classical theorem to bring into the tree. The exponent is set to the rank; Goldfeld's theorem that it must be the analytic order is not in the tree, and the order is the rank by weakBSD.

## 217. Every point of the amplituhedron has exactly k sign flips, for m = 2 and m = 4, so its k is the Morse index of a chain of lenses, 2026-12-28

Tom: "Prove the projection", "Prove in Lean that our amplituhedron's points have exactly k flips; no new papers". It closes what §215 left out.
Lean: `Vendor/Whole/Dec28/ArkaniHamed/{FlipCount, HelicityIndex}.lean`, `RH.ArkaniHamedJoin`, standard axioms. On `RH.PositiveGeometry.{amplituhedron, TNN, FullRank, PosData, addRow, bracketTwo, bracketFour, det_mul_pos}` and `RH.GrassmannJoin.sum_mul_det_succAbove`.

- **`flips_two`**, **`flips_four`**: `Z` with positive ordered maximal minors, `C` totally nonnegative of rank `k`, `Y = C · Z`. Where no term is zero, `⟨Y 0 1⟩, …, ⟨Y 0 n−1⟩` (`m = 2`) and `⟨Y 0 1 2 3⟩, …, ⟨Y 0 1 2 n−1⟩` (`m = 4`) change sign exactly `k` times. `amplituhedron_flips_two`,
  `amplituhedron_flips_four`: for every `L` in the set.
- `flips_le`: a linear function `l` that vanishes on the first `m − 1` of the data has at most `k` flips on the rest. With `k + 1` flips take `k + 2` places of alternating sign and the first `m − 1`: `k + m + 1` vectors in dimension `k + m`, and in their one relation (`alternating_relation`) all terms have one sign.
- `le_flips`: for `C` with all ordered minors positive, the sequence `s = Z l` has `C s = 0`. With fewer than `k` flips it has constant sign on `k` consecutive blocks; the block sums of the columns of `C` have positive determinant (`block_tnn`, `det_mul_pos`), a contradiction (`no_sign_vector`).
- `mem_closure_posMinors`: a small multiple of a column added to its neighbour lowers no ordered minor (`minor_le_mv`) and makes one more positive; `all_of_step` finds the place.
- `plane_bracket`, `bracketTwo_plucker`: the projection through `Y`, `u ↦ (⟨Y u f⟩/⟨Y e f⟩, ⟨Y e u⟩)`, takes `⟨Y u v⟩` to the plane bracket.
- **`amplituhedron_index`**: off the walls `⟨Y i i+1⟩ = 0` as well, `chainOp (lens (nrm (planeData Y Z))) (n − 2)` has exactly `k` negative squares. `hypotheses_met`: the hypotheses hold at the middle of a triangle.

**What it teaches.** `k` is the number of rows of `C`, and it comes back as a count of negative directions of a form that is built from the plane data alone. The two halves of positivity do different work: the positivity of the data keeps the light from crossing the axis more than `k` times, and the positivity of `C` makes it
cross at least `k` times. The amplituhedron is where both bounds meet.

**Triviality, and what it does not say.** `flips_le` and `le_flips` are Gantmacher and Krein's theorem, classical and new to Mathlib and the tree; the statement is the paper's (§5.4), the proof is not. The converse is open in arXiv:1704.05069 (p. 40) and not proved here. Nothing is said where a term of the sequence is zero.

## 218. Any two circles of Hopf's fibration are linked exactly once, and the hand of light is that linking number, 2026-12-28

Tom: "Prove the Hopf circles are linked once". `Vendor/Whole/Dec28/HopfLink/` (`Linked`, `Deform`, `Stereo`, `Straight`, `GaussLink`, `LightLink`), `RH.HopfLink`, 14 theorems with `#print axioms` (`Axioms.lean`), standard, built under memguard. Drawn in picture 6 of the Turok page ("why they are linked").

**What was there.** `RH.RadiationEntropy.hopf_light`, `hopf_hand`, `hopf_circle` (213): the lines of the lowest light are circles, with a hand. No linking number, in the tree or in Mathlib.

**In Lean.**
- `gaussLink`, Gauss's integral of two closed curves in space; `flux_div` (the solid angle has no sources), **`deform`** (it is the same at both ends of a family of closed curves that never touch, by the divergence theorem on a box).
- `st`, the sphere laid out in space; `G_le`: the element of the integral is at most `1/|X − Y|²` on the sphere, so it stays bounded when a circle runs through infinity; `family` (the end of the family may be there, by dominated convergence); **`line_integral`** (`2 pf M` for each point of the other circle).
- **`hopf_gauss`** (`= pf M`), `pf_sq`, `hopf_linked_once`; **`hopf_linked`** (no circle can be shrunk to a point off another; by the logarithm, a covering), `disc_edge`, `hopf_disc_once`.
- **`light_hand_is_linking`**: `curl V = −2 L V`. `handM_link`: the two fields of the picture.

**What it teaches.** The Pfaffian does three jobs at once: it is the sign of the orientation `M` gives to four-space, the linking number of the circles, and minus half the eigenvalue of the curl on the lowest light. So the helicity of the lowest photon is a topological number of its lines.

**Whose it is.** The integral is Gauss's (1833), the fibration and its linking Hopf's (1931); that helicity measures linking is known (Moffatt 1969). The proofs are this project's.

**Triviality, and what it does not say.** `gaussLink` is defined for any two curves and is not told about circles. `hopf_gauss` leaves out circles through the point at infinity, which are lines in space; `hopf_linked` and `hopf_disc_once` have no such condition. **Check.** The integral summed for random `M` of both hands and random pairs of circles gives `±1.00000`. That Gauss's integral is a whole number for every pair of closed curves is section 220.

## 219. The binary word of a block of zeros: its k flips are the k free roots of the window's orthogonal polynomial, and k + 1 nodes make the same point of the amplituhedron, 2026-12-28

Tom: "haven't we done this", "Wire it", "didn't he have codes in it", "the literal title of the paper". The title is section 5's of arXiv:1704.05069, "The Amplituhedron As Binary Code". It joins §217 to the block of 2026-12-27 (`RH.SyntheticRR.BlockAmplituhedron`).
Lean: `Vendor/Whole/Dec28/ArkaniHamed/{RadauNodes, BlockFlips, BlockIndex}.lean`, `RH.ArkaniHamedJoin`, standard axioms. Uses `flips_two`, `flips_four`, `amplituhedron_index`, `momentRows_mul`, `posData_nodeCurve`, `tnn_momentRows`, `blockWeight_nonneg`, `det_mul_pos`.

- **`block_flips_two`**, **`block_flips_four`**: `t_0 < … < t_(n−1)` ordinates of zeros in a block, weights of a window that sees at least `k` of them, `Y_(aI) = ∑ w_j t_j^(a + I)`. Where no term is zero, `⟨Y Z_0 Z_j⟩` and `⟨Y Z_0 Z_1 Z_2 Z_j⟩` change sign exactly `k` times.
- `linePoly`, `linePoly_orth`: `x ↦ ⟨Y Z_0 Z(x)⟩` is a polynomial of degree at most `k + 1`, orthogonal to the powers below `k` for the weights. The reason is that a row of `Y` is a weighted sum of the `Z_j`, and a determinant with a row twice is zero.
- `no_nonneg_factor`: such a polynomial, with the root `t_0` taken out, is never `h · q` with `h ≥ 0` on the nodes and `q` of degree below `k`. With `h = 1`, `|x − z|²`, `(x − r)²`, `±(x − r)`, `(x − r)(x − r')`: the degree is `k`, the roots are real, simple, inside, and have a node between any two.
- **`block_roots`** (window that sees every zero of the piece; no condition on the sequence): `k + 1` real roots, `t_0` among them, with a zero strictly between any two. **`block_word`**: if no later zero is a root, letter `j` is a one exactly when a root lies between `t_(j+1)` and `t_(j+2)`. The count is used: `k` flips give `k` roots, and there are no more.
- **`block_same_point`**: the roots `r_0 = t_0 < … < r_k` with positive weights `v` have `point r v k 2 = point t w k 2`. The rule of `k + 1` nodes with one given is exact to degree `2k` (`quadrature`, `lam_pos`), and `(k − 1) + (k + 1) = 2k` is the highest moment in `Y`.
- `block_index`: the chain of lenses of the zeros seen from `Y` has exactly `k` negative squares; the walls are positive without a hypothesis (`bracket_two_pos`).

**Searched before and after building** (Tom: "I bet we have this already in the tree", "L functions"): the whole tree, Lean and notes, for `interlac`, `orthogonal polynomial`, `radau`, `quadrature`, `christoffel`, `jacobi matrix`, `hankel`, `momentRows`, `between … zeros/roots`. No statement that an orthogonal polynomial of a finite positive measure has its roots between the nodes, or that sign flips mark them. Nearest, opened and read: `Vendor/Whole/Dec24/MetricCodes/Part03.lean` (`Interlacing.lagrangeWeight_pos`, `sum_lagrangeWeight`: Lagrange weights are positive when two sets of nodes interlace, for spherical codes; the same mechanism as `lam_pos`, another setting); `Vendor/Nov01/CasimirMoments.lean` (`factorial_mul_det_finiteHankel_vendored`: the Hankel determinant of moments of ζ's zeros is a sum of squared Vandermondes, Andréief); `Vendor/Whole/Nov17/YmGapNewer/HankelGap.lean` (`gap_iff_hankelDiff_nonneg`: nodes above `1/r` are negative directions of a shifted Hankel form); `intake/raw/openai_bridge/lean/OAI/Bridge/JacobiTower.lean` (`jacobi_throat`, an open `sorry`: Gauss quadrature of the throat measure; its note says it needs orthogonal polynomials for the weight); `RHClose/Interlacing.lean` (Cauchy's eigenvalue interlacing). The `interlac` hits in `Ports/AlpogeRow0b` and `Ports/GrhCompact` are Gelfand–Tsetlin patterns of integers.

**What it teaches.** `C` has `n` columns, one for each zero, and the point keeps only what `k + 1` of them could have made. The word is the record of where: which gaps between neighbouring zeros those `k` free points fell into. The flips of the amplituhedron, the negative squares of the lenses and the roots of the orthogonal polynomial are one count.

**Triviality, and what it does not say.** The two counts are §217 at one `Y` and `Z`. The polynomial facts are classical (Radau 1880; Chebyshev, Markov, Stieltjes) and were in neither Mathlib nor the tree. The `t_j` enter only as real numbers with nonnegative weights; that is the critical line, taken as input, so nothing new is said about where zeros are. `word_met`: the hypotheses hold at the nodes
`0, 1, 2` with weights 1, where the free root is `5/3`; that a window sees every zero of a given piece is a hypothesis. Not here: whether a later zero is ever a root; the roots for `m = 4`. **Check.** Exact arithmetic, 1,927 cases, half on the first zeros of ζ: the word has `k` ones and marks the gaps with roots every time.

## 220. Gauss's integral is always a whole number, by Dirac's string, 2026-12-28

Tom: "Prove Gauss's integral is always a whole number". `Vendor/Whole/Dec28/HopfLink/Monopole.lean`, `WholeNumber.lean`, `RH.HopfLink`, 9 more theorems in `Axioms.lean`, standard, built under memguard. Drawn as picture 7 of the Turok page.

**What was there.** `gaussLink`, `W`, `flux_div`, `deform` (218). In ym_gap "monopole" is the lattice object of `SO3Lift.lean`, a sign on cubes; no pole in space, no Dirac string. Mathlib's `ContDiff.dimH_range_le` and `dense_compl_of_dimH_lt_finrank`.

**In Lean.**
- `Apot a r v = a·(r × v)/(|r|(|r| + a·r))`, **`curl_Apot`** (its curl is Gauss's element `W`); `Gs`, `normSq_Gs` (`|Gs|² = 2(1 + a·b)(|r| + a·r)(|r| + b·r)`), **`string_moves`**; `winding`; `exists_free` (the cone over a curve has dimension two); **`dirac_string`**.
- `circ`, **`circ_deriv`** (the circulation changes at the rate of Gauss's inner integral), `rate_cont`, `link_eq_rate`, **`gauss_whole`**, `gaussLink_symm`.

**What it teaches.** Linking is quantised for the reason magnetic charge is. The string is a choice; a quantity that cannot see it is a phase, and a phase that comes back has turned a whole number of times. In 218 the whole number was the Pfaffian; here it is the winding of a phase, and the two agree on Hopf's circles.

**Whose it is.** Gauss's (1833) and Dirac's (1931). The proof by a phase is the integrality of the first Chern number of the Hopf bundle pulled back to the torus, written without bundles.

**Triviality, and what it does not say.** The curves are any two of class `C¹` with period `2π`; nothing about their shape is used but that they do not touch. **Check.** Two bent loops on the page, 27 positions: the sum misses a whole number by at most `10⁻⁵`, and it is the count of signed crossings. The jump by one at a crossing is section 222. Curves with corners are section 228. **Not here:** that equal numbers mean the curves can be pulled into each other, which is false.

## 221. Mertens' second and third theorems, with the constant γ through ζ near 1; Mertens' product discharged at the centre, so the deep form alone gives the truncated density product's rank + 1, 2026-12-28

Tom: "Prove Mertens" (and, mid-turn, "deep rh for l function should be avaliabel as well"). `Vendor/Whole/Dec28/DensityFabric/MertensSecond.lean`, `MertensThird.lean` (namespace `RH.MertensProd`), `MertensCentre.lean` (`RH.DensityFabric`), 21 + 40 + 4 theorems with `#print axioms` (`AxiomsMertens*.lean`), standard, built under memguard.

**What was there.** `Mertens.E₁Λ`, `Mertens.E1Lambda.ge`/`le` (`−2 ≤ Σ_{d ≤ x} Λ(d)/d − log x ≤ log 4 + 4`, the PrimeNumberTheorem+ port, `Vendor/P2M/`; the upstream second and third theorems were `sorry`'d and not ported); `RH.Hammer.WeilCohnElkies.vonMangoldt_regroup_vendored`; OpenAI's prime number theorems (`OAI.NumberTheory.Beal.PrimeEstimate.pnt`, de la Vallée Poussin's error; `OAI.NumberTheory.RankCircuits.PNT.Effective`, `θ(x) = x + O(√x log² x)`, `pnt_effective`), not needed here; the tree's deep forms: `RH.DRHDoors.DeepRHZeta`, `DeepRHChar` (doors, Conrad's step proved), `RH.DeepEveryLevel.deepRH_every_level` (the local deep RH at every prime level, the clock sum of one Frobenius on its critical circle, unconditional through `FltInputs.Applied`; the photon's clock sum diverges, `level_photon_diverges`), the intake's `sharpEuler_iff_psiLittleO` (Conrad's equivalence for primitive characters). None is the global centre statement for `L(E, s)`, which stays `DeepRHCentre`. Mathlib: `sum_mul_eq_sub_sub_integral_mul`, `riemannZeta_eulerProduct_exp_log`, `riemannZeta_residue_one`, `Complex.hasDerivAt_GammaIntegral`, `Complex.Gamma_eq_integral`, `Complex.hasDerivAt_Gamma_one`, `integral_comp_mul_left_Ioi`, `integral_exp_mul_Ioi`, `tendsto_tsum_of_dominated_convergence`, `integral_tsum_of_summable_integral_norm`, `tsum_subtype_eq_of_support_subset`, `Nat.Primes.summable_rpow`. Not in Mathlib or the tree before: Mertens' second and third theorems.

**In Lean.**
- `MertensSecond`: `cLog`, `SN`, `S`, `T`; **`sum_vonMangoldt_eq`** (`Σ Λ(d)/d = SN + T`), `T_nonneg`, `T_le` (`T ≤ CT = Σ 4n^{−3/2}`, by `log p ≤ 2√p` and the geometric tail `geom_tail_le`), **`S_sub_log_le`** (`|S t − log t| ≤ C1`); `cInv`, `recipSum`, **`recipSum_eq`** (Abel with `1/log t` from `3/2`), `R`, `integrableOn_R`, `M2`, `integral_invLog`, **`mertens_second`** (`recipSum x − log log x → M2`); `cA`, `B`, `hD`, `neg_log_one_sub_bounds` (`y ≤ −log(1 − y) ≤ y + 2y²`, `y ≤ ½`), `summable_hD`, `H`, `K = M2 + H`, **`mertens_log`** (`B x − log log x → K`).
- `MertensThird`: **`integral_log_exp`** (`∫_{Ioi 0} log t e^{−t} = −γ`: the derivative of Euler's integral at `1` equals `Γ'(1) = −γ`), `integrableOn_log_exp` (the integral is nonzero, so the function is integrable), **`laplace_log`** (`ε ∫ e^{−εu} log u = −γ − log ε`); `zetaLog`, **`zetaLog_exp`** (`e^{zetaLog ε} = ζ(1 + ε)`), **`zetaLog_add_log_tendsto`**; `aP`, `weighted`, `aP_bounds`, `rpow_split`, `summable_weighted`, `zetaLog_term_bounds`, `summable_zetaLog`, **`zetaLog_sub_weighted_tendsto`** (dominated by `2p^{−2}`); `weighted_eq_nat`, `cA_nonneg`, `summable_weighted_nat`, `lapTerm`, `integral_lapTerm`, `integrable_lapTerm`, `tsum_lapTerm`, **`weighted_eq_laplace`**; `rem`, `rem_tendsto`, `measurable_B`, `measurable_rem`, `B_mono`, `B_nonneg`, `rem_bound` (`|r u| ≤ C + |log u|`), integrability lemmas, **`laplace_rem_tendsto`** (Abelian limit, split at `U`); `weighted_add_log_tendsto` (`→ K − γ`), **`K_eq_gamma`**, **`mertens_third`** (`B x − log log x → γ`), `prod_eq_exp_neg_B`, **`mertens_product`**, **`mertens_product_nat`**.
- `MertensCentre`: **`mertensProduct_holds`** (`MertensProduct`), `density_centre_asymptotic_deep`, `density_centre_exponent_deep`, **`curve_density_centre_deep`**.

**What it teaches.** Mertens' constant `e^{−γ}` is the Laplace transform of `log log` read at `ζ`'s pole: the primes' partial product at the edge of convergence differs from `1/ζ(1 + ε)` by exactly `e^{γ}`, which is `Γ'(1)`. At the centre of a curve's density product the condensate fractions are `1 − 1/p`, so Mertens' theorem is the photon's `+1` as a truncated product, now with no hypothesis; the `r` of the rank is the deep form at the centre, the one statement left once the Riemann hypothesis for `L(E, s)` is known.

**Triviality, and what it does not say.** Classical mathematics brought into the tree, in the standard route: Mertens' first theorem is the port's, the second is Abel's summation, the constant comes through `ζ(1 + ε)` and `Γ'(1)`. No hypothesis remains in `mertens_product`. The deep form `DeepRHCentre` is still open and is not touched.

## 222. The linking number changes by exactly one when two curves cross, 2026-12-28

Tom: "Prove the total jumps by one when they cross". `Vendor/Whole/Dec28/HopfLink/TwoWires.lean`, `NearCrossing.lean`, `Crossing.lean`, `Rings.lean`, `RH.HopfLink`, 11 more theorems in `Axioms.lean`, standard, built under memguard. Shown in picture 7 of the Turok page (green dots).

**What was there.** `gaussLink`, `deform` (218), `gauss_whole` (220).

**In Lean.**
- `corner`, `corner_x`, `edge_y`, **`wires_exact`** (Gauss's integral of two straight wires over a square, in closed form), **`two_wires`** (its limits `±2π`).
- `W_close`, `taylor_at`, **`near`** (the elements of the curves and of the straight wires differ by at most `C/ρ`).
- `link_const`; `Crossing`, `speed`; `Crossing.value`, `Crossing.rest_bound`, **`Crossing.rest_limit`**, **`Crossing.jump`**, `Crossing.jump_one`.
- `rings_cross`, `rings_apart` (far apart the number is whole and less than one), **`rings_linked`**.

**What it teaches.** The element is of the order `1/ρ²` and the correction for the bend `1/ρ`; over a surface the first is just not integrable and the second is. So all of the jump comes from the straight wires, and it is half the sky twice, `4π`. With 220 this gives the way to compute a linking number: pull the curves apart and count the crossings with their signs.

**Triviality, and what it does not say.** The jump is not put in: `Crossing` says only where the curves touch, and `speed ≠ 0` that they do so cleanly. `rings_cross` shows that the hypotheses can be met. **Check.** The closed form against its derivatives, and its limits, at random `a, b, c`; the integral of the two rings at `s = ±½`: `−1.000` and `0.000`. Curves of class `C¹`, and curves with corners, are section 228. **Not here:** a contact that only grazes; several contacts at one moment.

## 223. The Weil conjectures in every dimension discharge the tree's statement, 2026-12-28

Tom: "keep going, discharge WeilConjecturesStatement when it builds". `Ports/AxiomWeil`: AxiomMath/Weil's
`weil_conjectures` and its whole import cone (19,587 modules, AxiomMath/Stacks with it) compile on our pin
(`intake/raw/plans_2026-12-27/weil_port/NOTES.md`, rounds 19-25n). `Vendor/Whole/Dec28/WeilDischarge/WeilDischarge.lean`,
`RH.WeilDischarge`, 7 theorems; `Axioms/WeilDischarge.lean` prints `propext, Classical.choice, Quot.sound` for them and for
`LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`.

**What was there.** The statement `WeilConjecturesStatement` in four verbatim copies (`RHIntake.WeilDeligne`,
`RHIntake.PointCount`, `RHIntake.WeilKummer` in `Nov07`, root in `Nov07/WeilPositivity/WeilStatement`); its consumers
`test_ramanujan_of_weil`, `test_ramanujan_of_pointCount`, `test_ramanujan_of_weil_kummer` (Nov07), WireWeil's Eichler
doors (Nov10), `WeilRoots`, `HurwitzWeil`, `PotentialJoin` (Dec28); for projective curves, `Dec27/WeilCurves` from the
tree's own `weil_conjectures_curves`.

**In Lean.** `weilConjectures`, `weilConjectures_pointCount`, `weilConjectures_kummer`, `weilConjectures_positivity`:
each copy is AxiomMath's theorem at universe 0, for a smooth proper geometrically irreducible `X` of any dimension `d` over
a finite field: the multisets `A i` with `A 0 = {1}`, Poincaré duality `A (2d − i) = q^d / A i`, Galois stability, integrality,
`‖α‖ = q^{i/2}`, and the Lefschetz trace formula for every finite extension. `ramanujan_of_weil`,
`ramanujan_of_pointCount`, `ramanujan_of_weil_kummer`: Ramanujan's bound for `Fr + Ver` from a proper curve, unconditional.

**What it teaches.** The tree has carried the Weil conjectures as a hypothesis since November; every door that used it
(Ramanujan at every prime for curves, Eichler's correspondence, purity of Galois representations, Deligne's bound for the
level-2 forms) now rests on a theorem in every dimension, not only on curves. The Riemann hypothesis for varieties over
finite fields sits beside RH for `ζ` (OpenAI), GRH (grh-compact) and ERH (Alpöge) as a compiled theorem.

**Triviality, and what it does not say.** Not trivial: the proof is AxiomMath's full cone (Grothendieck's trace formula,
Poincaré duality, ℓ-independence, Deligne's weight bound through Laumon's Fourier transform), checked here by the kernel.
**The consumers moved instead of the port.** Tom: "what if we changed the consumer". The two clashing names reach the
consumers only through files they need for other theorems, so the `hW` theorems were moved, names unchanged, into files
that avoid them: `WireWeil/WireWeilDoors.lean` (the two Eichler doors, without the P2M curves chain that holds the
Prove2me `GeometricallyIrreducible.geometricallyConnected`) and `PotentialJoin/WeilPotentials.lean` (`weil_potentials`,
`forms_roots_potential`, without `PhaseJoin`'s path to grh-compact's root `reprMap`); `WireWeil.lean` and
`PotentialJoin.lean` import them, so nothing downstream changes (`WeilCurves`, `PotentialJoin`'s axioms rebuilt).
`eichlerCorrespondence_of_pointCount`, `eichlerCorrespondence_of_tate_lefschetz` are now in `WeilDischarge.lean`, standard
axioms. `WeilDischargeConsumers.lean` discharges `WeilRoots`, `HurwitzWeil` and the two potentials; it waits on
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Places`, which another session's OpenAI-port work (2,673 untracked files in
`Ports/OpenaiErh`, 2026-12-29) has left without an olean. `WeilDischarge` stays out of `Vendor.lean`: `Vendor.lean`'s own
closure holds both copies of each name.

## 224. The binary word of a block of zeros at m = 4: its k flips are the k free roots of ⟨Y Z_0 Z_1 Z_2 Z(x)⟩, 2026-12-28

Tom: "Do it for m = 4", "Prove that the four-dimensional flips also mark roots between zeros". The physical case of §219; the sequence is arXiv:1704.05069 (5.13), counted by `flips_four`.
Lean: `Vendor/Whole/Dec28/ArkaniHamed/BlockFlipsFour.lean`, `RH.ArkaniHamedJoin`, standard axioms. Uses `RadauNodes` (`orth_card_roots`, `orth_nodup`, `orth_below`, `orth_above`, `orth_between`), `nodes_flips_four`, `bracket_four_pos`, `posMinors_momentRows`, `root_of_flip`, `word`.

- `fourPoly`, `fourPoly_orth`: `x ↦ ⟨Y Z(a) Z(b) Z(c) Z(x)⟩` has degree at most `k + 3`, vanishes at `a, b, c`, and is orthogonal to the powers below `k` for the weights on the zeros.
- **`radau4_roots`**: at `t_0, t_1, t_2` it is `(x − t_0)(x − t_1)(x − t_2) Q(x)`, and `Q` is orthogonal on the zeros after the third for `w_j (t_j − t_0)(t_j − t_1)(t_j − t_2) > 0`. So the `k` free roots are real, different, strictly between `t_3` and the last zero, with a zero strictly between any two. `quartPoly_ne_zero`: `⟨Y Z_0 Z_1 Z_2 Z_3⟩ > 0`.
- **`word_reads4`**, **`block_word4`**: if no zero after the third is a root, the word of `⟨Y Z_0 Z_1 Z_2 Z_(j+3)⟩` has `k` ones, and letter `j` is a one exactly when a free root lies between `t_(j+3)` and `t_(j+4)`, and then exactly one does. `block_roots4` for the Artin zeros. `word_met4`: at five zeros and `k = 1` the condition always holds, since the free root lies strictly between the last two zeros.

**What it teaches.** In both cases the flips are the roots that the positivity of `C` forces into the gaps. Seen through one point the free roots are `k` of `k + 1`; seen through three, `k` of `k + 3`. The three fixed roots are where the projection sends the first three zeros, and the rest is the same orthogonal polynomial for a weight that the projection multiplies by `(t − t_0)(t − t_1)(t − t_2)`, positive on the zeros that are left.

**Triviality, and what it does not say.** The count is `flips_four` at the block's `Y`; the join is the reading of each flip. The zeros enter as real numbers with positive weights. Not here: whether a later zero is ever a root beyond five zeros. The `k + 3` roots reproduce `Y` with the weights of the rule, but those weights are not all positive: computed in exact arithmetic on 43,760 random cases, the weight at `t_1` was negative 11,712 times, the others never; so there is no `same_point` at `m = 4`. **Check.** Exact arithmetic on 61,605 random cases, about half on the first zeros of ζ: the word has `k` ones and marks the gaps with free roots every time; the page's figure checks itself at `m = 4` on 9,640 draws.

## 225. `jacobi_throat`: the Jacobi tower of the throat converges to the throat, by the su(1,1) coherent state, 2026-12-29

Tom: "Close jacobi_throat", "Try the new quadrature theorem on the open sorry in JacobiTower", "please search for something that will", "make sure to search the entire tree", "check the dag".
Lean: `Vendor/Whole/Dec29/JacobiThroat/{JacobiThroat, Spectral}.lean`, `RH.JacobiThroat`, standard axioms. The tower is the bridge's (`intake/raw/openai_bridge/lean/OAI/Bridge/JacobiTower.lean`, 2026-10-20), on `RH.HilbertPolya.Tower` (`Definitions/Def_RH_HilbertPolya_Tower.lean`); the limit is `RH.Thesis.Throat.throat_vendored` and `RH.BerryKeating.Plancherel.throat_spectral_gamma_vendored`.

**Searched first** (every folder, the DAG, notes, Sage, Python): `jacobi_throat`, `JacobiTower`, `jacobiTower`, Meixner, Pollaczek, `su(1,1)`, coherent state, disentangling, Gauss quadrature, Duhamel, `tanh^m`, `Tower.evolution`, `expUnitary`. Found: the throat identity and its spectral side, the tower's definition, and `prolate_gate127/{RESULTS.md, a_exact_jacobi.py, bcd_gate.py}` (the `b_n` exact in rationals to `n ≤ 59`; `e₀ᵀcos(uJ_N)e₀ → 1/√cosh u` numerically, `N ≈ 6e^u` to resolve `u`). No proof of the limit, no Meixner–Pollaczek orthogonality, no `su(1,1)`. `Ports/GrhCompact`'s Fock and discrete-series files are general `U(p, q)` machinery. `Vendor/Whole/Dec24/GravityLaw/Root/Propagator.lean` has the same mean-value step for a time-dependent evolution.

- `jacobi_apply`: `(J_N x)_j = [j < N] b_{j+1} x_{j+1} + [1 ≤ j ≤ N] b_j x_{j−1}`.
- **`hasDerivAt_F`**: `F_m(u) = c_m i^m tanh(u)^m/√(cosh u)`, `c_m = b₁⋯b_m/m!`, has `F_m' = i(b_m F_{m−1} + b_{m+1} F_{m+1})`, from `(tanh^m/√cosh)' = (m tanh^{m−1} − (m + ½) tanh^{m+1})/√cosh`, `b_m c_{m−1} = m c_m`, `b_{m+1} c_{m+1} = (m + ½) c_m`. It is the coherent state of the discrete series of `su(1,1)` with Bargmann index `¼`, `J = K₊ + K₋`.
- **`hasDerivAt_FN`**: cut at `N`, `F^N' = iJ_N F^N + i b_{N+1} F_{N+1} e_N`.
- **`norm_evolution_sub_le`**: `e^{−isJ_N}` is unitary, so `s ↦ e^{−isJ_N} F^N(s)` moves at speed `b_{N+1}|F_{N+1}(s)| ≤ (N + 1) tanh(|u|)^{N+1}` on `[0, u]`, and `‖e^{iuJ_N} e₀ − F^N(u)‖ ≤ |u|(N + 1) tanh(|u|)^{N+1}`.
- **`jacobi_throat_closed`**, **`jacobi_throat`**, **`jacobi_throat_gamma`**: `⟨e₀, e^{iuJ_N}e₀⟩ → 1/√cosh u = ⟨ξ|U_u|ξ⟩ = (√2/(4π√π)) ∫ ‖Γ(¼ + it/2)‖² cos(ut) dt`.

**What it teaches.** The tower is not an approximation to be pushed to its limit by moments: its infinite version has an exact evolution in closed form, and the throat is that evolution's `0`-th coordinate. Cutting at `N` costs only what leaks through the last coupling, `tanh(|u|)^{N+1}`, which is why the bridge's numerics needed `N` of order `e^u`: the leak is small once `(N + 1) tanh(|u|)^{N+1}` is, and `1 − tanh|u| ≈ 2e^{−2|u|}`.

**Triviality, and what it does not say.** `J_N` is defined from `b_n` alone; `1/√cosh` enters only as the `0`-th coordinate of a vector whose derivative is checked against `J_N`. **The quadrature theorem was tried and does not reach it**: `RadauNodes.quadrature` makes a finite rule exact once its nodal polynomial is orthogonal, which here would need the moments of the tower identified with those of the throat measure, and the limit would still need Markov's theorem for a determinate measure; the coherent state gives both at once. Not here: that the `b_n` are the Jacobi matrix of `|Γ(¼ + it/2)|²` as a statement about orthogonal polynomials (it follows from `jacobi_throat_gamma` with determinacy, not proved); anything about the zeros: the throat is the archimedean factor alone. **Check.** `e^{iuJ_N}e₀` against the coherent state numerically for `N = 5 … 80`, `u = −1.7 … 2.5`: within the bound every time; the evolution equation to `6·10⁻¹¹` by finite differences.

## 226. Strong BSD on the product of the densities: the leading coefficient at the centre is `2 · Ω R |Ш| ∏ c_p / (|T|² G(1))`, 2026-12-29

Tom: "we should have strong BSD now", "wire the strong BSD statement to the density product".
Lean: `Vendor/Whole/Dec29/StrongBSD/{Statement, DensityLeading}.lean`, `RH.StrongBSD`, 6 theorems, standard axioms (`Axioms.lean`).

**Searched first.** Strong BSD in the tree by `strong_bsd`, `StrongBSD`, `LocallyTrivialClasses`, `omegaIntegral`, `HasTamagawaNumbers`, `IsNeronTatePairing`, Tamagawa, Tate–Shafarevich, over every folder, `.lake/`, the other checkouts, branches and stashes: not there. The family-387 ports of 12-27 (`intake/raw/plans_2026-12-27/{sac_port, pole_port}`) are the front of OpenAI's strong-BSD proof, 3,442 modules; `strong_bsd` (`OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation`, comparator `lean/ComparatorChallenges/StrongBSD.lean:153–174`, openai/math `0364b3e0`) needs 12,081 more, not built. Our Mathlib (`0df444a`) has every piece of the statement but `Point.naiveHeight`.

- `Statement.lean`: OpenAI's comparator statement word for word, `StrongBSD E` (finite `E(ℚ)`, torsion and Ш; a basis; a unique Néron–Tate pairing; a global minimal model; unique Tamagawa numbers, almost all `1`; a unique entire continuation with order `rank` and `L^{(r)}(1)/r! = Ω R |Ш| ∏ c_p/|T|²` for every choice), `bsdQuotient`, and `naiveHeight P = logHeight P.xRep` (their Mathlib `d13f23b7`, Stoll).
- **`curveL_continues`**: `RH.DensityFunctional.curveL E` is an entire continuation in their sense.
- **`tendsto_div_pow_of_order`**: analytic `f` of order `r` at `1` has `f(s)/(s − 1)^r → f^{(r)}(1)/r!` (Mathlib's `AnalyticAt.exists_eventuallyEq_sum_add_pow_mul`, `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`).
- **`leading_curveL`**, **`curveL_div_pow_tendsto`**: under `StrongBSD E`, `L(E, s)/(s − 1)^rank → Ω R |Ш| ∏ c_p/|T|²`.
- **`zetaShift_residue`**: `(u − 1) ζ(2u − 1) → ½` (Mathlib's `riemannZeta_residue_one`).
- **`density_leading`**: tempered `c` with `√p c_p = a_p` almost everywhere and `G` analytic, nonzero at `1`; the product of the densities converges to `densityL (curveL E) G` for `σ > 1`; under `StrongBSD E`, `densityL (curveL E) G (u)/(u − 1)^{rank+1} → 2 · Ω R |Ш| ∏ c_p/(|T|² G(1))`.

**What it teaches.** The order `rank + 1` at the centre splits as curve plus photon (join 214), and so does the leading coefficient: the curve gives the BSD quotient, the photon `1/ζ(2u − 1)` gives `2`, the inverse of its residue. `G(1)` is the bounded Euler factor at the finitely many primes where the densities' coefficients are not `a_p/√p`.

**Triviality, and what it does not say.** `leading_curveL` is the hypothesis read on `curveL`; its content is that `curveL` is the continuation the statement quantifies over. `density_leading` adds Taylor and the residue of `ζ`. `StrongBSD E` is a named hypothesis: OpenAI's theorem, not compiled here. Not here: positivity of the quotient (OpenAI's `AV.B_pos` is in the proof cone); Goldfeld's constant `C = √2 e^{rγ}/L*(E, 1)` for the truncated product.

## 227. The throat tower up the ladder of number systems: integers, Gaussian integers, Hurwitz quaternions, octavians, 2026-12-29

Tom: "intergrater, gausian, quaterions, octonaians". The ladder of rank `1, 2, 4, 8` is `docs/record/the-step.md` ("One Hecke operator up the ladder of number systems": units `2, 4, 24, 240`, norm-`p` counts, zeta functions `ζ`, `4ζ(s)L(χ₄, s)`, `8(1 − 4^{1−s})ζ(s)ζ(s − 1)`, `240 · 2^{−s} ζ(s)ζ(s − 3)`); the throat of rank `n` is `RH.Thesis.Throat.throatN_vendored` (`⟨ξ_n|U_u|ξ_n⟩ = (1/√cosh u)^n`, the product state of `n` one-dimensional Gaussians). Join 225 did rank 1.
Lean: `Vendor/Whole/Dec29/JacobiThroat/ThroatN.lean`, `RH.JacobiThroat`, standard axioms.

- `bR n m = √(m(m − 1 + n/2))`, `jacobiR n N`, `towerR n`: the discrete series of `su(1,1)` of Bargmann index `n/4`. **`jacobiR_one`**: rank 1 is the bridge's tower (`bR_one`).
- **`hasDerivAt_FR`**: `F_m = c_m i^m tanh(u)^m (1/√cosh u)^n` solves `F' = iJF`; `(tanh^m S^n)' = (m tanh^{m−1} − (m + n/2) tanh^{m+1}) S^n`.
- `cR_sq_le`: `c_m² ≤ (m + 1)^n`, by Bernoulli; so the edge term grows polynomially, `b_{N+1} c_{N+1} ≤ (n + 1) 2^n (N + 1)^{n+1}`.
- **`norm_evolutionR_sub_le`**: `‖e^{iuJ_N}e₀ − F^N(u)‖ ≤ |u|(n + 1)2^n(N + 1)^{n+1} tanh(|u|)^{N+1}`; **`jacobi_throatR`**: the ground coefficient tends to `⟨ξ_n|U_u|ξ_n⟩` at every rank.
- **The four rungs**: `throat_integers` (`b_m = √(m(m − ½))`, `sech(u)^{1/2}`), **`throat_gaussian`** (`b_m = m`, `sech u`), **`throat_hurwitz`** (`b_m = √(m(m + 1))`, `sech² u`), **`throat_octavian`** (`b_m = √(m(m + 3))`, `sech⁴ u`).

**What it teaches.** The rank of the number system is the dimension of the Gaussian whose dilation the tower carries, and four times the Bargmann index; the weight `n/2 = ½, 1, 2, 4` of the coherent state is the weight of the rung's theta series (`θ`, `θ²`, `θ⁴`, and `E₄` for `E₈`, `thetaE8MF_eq_E4_vendored`). Both are the oscillator representation: the `n`-dimensional Gaussian is its lowest vector, the throat is that vector's dilation coefficient, and the theta series is the same vector summed over the lattice. The spectral weights are `|Γ(n/4 + it/2)|²`: at rank 1 the archimedean factor of `ζ` on its line (in Lean, `jacobi_throat_gamma`), at ranks 2, 4, 8 the Gamma factors `Γ(s)` of the rung's zeta at its centre `s = n/4 + it`. That reading of the Gamma factors is not a Lean statement here.

**Triviality, and what it does not say.** `jacobiR n N` is defined from `bR n` alone; `(1/√cosh)^n` enters only as the `0`-th coordinate of a vector whose derivative is checked against `J_N`. The Lean is the four towers and their limits; the weights, the oscillator representation and the Gamma factors at ranks 2, 4, 8 are stated in words. **Check.** Numerically for `n = 1, 2, 4, 8`, `N = 10, 40, 120`, four values of `u`: within the bound every time, and `c_m² ≤ (m + 1)^n` throughout.

## 228. Curves with sharp corners: the whole number, the jump by one, and a half for each arm of a corner, 2026-12-29

Tom: "Prove it for curves with sharp corners". `Vendor/Whole/Dec28/HopfLink/Average.lean`, `Homotopy.lean`, `Corners.lean`, `CornerPass.lean`, `Frames.lean`, `RH.HopfLink`, 19 more theorems in `Axioms.lean`, standard, built under memguard. Shown in picture 7 of the Turok page ("sharp corners", and the panel for the corner itself).

**What was there.** `gauss_whole` (220) for curves of class `C¹`; `link_const`, `Crossing.jump` (222) for `C²`; `rings_apart`, `rings_linked`.

**In Lean.**
- `avg`, `avg_smooth`, `avg_smooth₂`, `avg_lip`, `avg_close`, `avg_deriv_limit`; `LPair`; **`LPair.link_avg`**, **`LPair.gauss_whole_corners`**.
- `close_two`, `close_step`, **`link_close`**; `near_all`, **`link_homotopy`** (the motion is only continuous).
- `cut`, `slow`, `rounded`, `rounded_smooth`, `rounded_near`; `far`; `CornerCrossing`, **`CornerCrossing.corner_jump`**, `corner_jump_one`.
- `arm`, `CornerPass.side`, **`CornerPass.jump_agree`**, **`CornerPass.jump_differ`**, **`CornerPass.corner_half`**.
- `Shape`, `square`, `diamond`, **`shapes_linked`**, `shapes_apart`; `squares_cross`, `squares_jump`; `tip_through`, `tip_jump`; `tip_brush`, `brush_jump`.

**What it teaches.** The linking number does not see how smooth a curve is. A whole number that depends continuously on the curve cannot change under a small one, so every curve may be exchanged for a round one next to it; the smoothness in 220 and 222 was a means and not a condition. What is left to a corner is its two directions, and they enter by halves: slide the other curve a little along one arm, and it meets the curve once beside the corner or not at all.

**Triviality, and what it does not say.** `squares_cross`, `tip_through` and `tip_brush` show that the hypotheses can be met by curves with corners. The number of the frames is found twice, by drawing them out of the rings (`shapes_linked`) and by the jump (`squares_jump`, `tip_jump`), and it is the same. **Check.** For polygons with 6 and 8 sides, in closed form, at 200 positions: within `2·10⁻¹⁴` of a whole number and equal to the count of the signed crossings at each. **Not here:** a corner that meets a corner; a contact that only grazes; several contacts at one moment.

## 229. The linking number is half the signed crossings of a flat drawing, 2026-12-29

Tom: "Prove the crossing count. The total is half the signed crossings in a flat drawing; the page uses this unproved". `Vendor/Whole/Dec28/HopfLink/Flat.lean`, `Count.lean`, `CountRings.lean`, `RH.HopfLink`, 10 more theorems in `Axioms.lean`, standard, built under memguard. Shown in picture 7 of the Turok page ("press the wires flat", and the drawing from above).

**What was there.** `two_wires`, `near`, `root_int`, `inv_norm_le` (222); `link_homotopy`, `W_bound`, `W_tendsto`, `LPair.gauss_whole_corners` (228).

**In Lean.**
- `press`, `det3_press`, **`link_press`**; `flatR`, `flatR_linear`, **`crossing_half`**.
- `link_G`, **`count_in`** (one period that starts at no crossing); `Drawing`, `crossSign`, `base`, **`Drawing.crossing_count`**.
- `link_small`, `lifted`, **`Drawing.signs_cancel`**, **`Drawing.over_count`**, **`Drawing.even_crossings`**.
- `rings_drawing`, `rings_count`; `squares_drawing`, `squares_count`.

**What it teaches.** The pressing `l` stands where the time `s` stood in 222: a crossing of the drawing is a crossing in space at `l = 0`, with the height as its speed, and `near` and `two_wires` apply word for word. Pressed through to the mirror image the number would change sign, and each crossing would jump by one; at `l = 0+` one is half way, so each is a half. All the crossings come at the same moment `l = 0`, and the integral does not mind, because it is a sum over the places.

**Triviality, and what it does not say.** The half is not put in: `Drawing` says only where the curves cross in the drawing, and `clean` that they point different ways there. `rings_drawing` and `squares_drawing` show that the hypotheses can be met, the second with corners, and the count agrees with `rings_linked` and `shapes_linked`, which come from the jump. **Check.** The page's loops, round and with corners, at 153 positions: half the signed crossings, the crossings with the first on top, and the integral in closed form, pressed and not, all the same; the number of crossings even at each. **Not here:** a crossing in a corner; curves that run along each other in the drawing; the drawing from another direction than the third axis, which is a rotation away.

## 230. Ш from the densities: Hohenberg–Kohn and strong BSD fix |Ш|; the residual entropy; Ш as the ground states of arithmetic BF theory, 2026-12-29

Tom: "prove Ш from the densities", "build all 3 please", "strong bsd is already proved what is the goal here unifed number theory and physics".
Lean: `Vendor/Whole/Dec29/StrongBSD/{ShaDensities, ResidualEntropy, TopologicalOrder}.lean`, `RH.StrongBSD`, 18 theorems, standard axioms (`Axioms.lean`, 24 lines with join 226).

**Searched first.** Hohenberg–Kohn: `RH.DensityFunctional.hohenberg_kohn`, `poissonK_cos_inj` (`Dec24/DensityFunctional/HohenbergKohn.lean`, for Hecke waves); the curve's densities: `exists_presentation`; local factors: OpenAI's `HW.localFactor`, `HW.den` (`RankCircuits/Arithmetic.lean`, `Analytic/HW/Local.lean`); uniqueness `eq_curveL`; Mathlib's `analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero`, `AddChar.sum_eq_ite`. Cassels–Tate, BF theory, Carlson–Kim: not in the tree (read from arXiv:1911.02236; arXiv:2602.19621 abstract and §4).

- **`leading_ne_zero`**: the order of `L(E, s)` at `1` is exactly the rank (weakBSD), so `L*(E, 1) ≠ 0`.
- **`bsdQuotient_ne_zero`**, **`bsdQuotient_factors_ne_zero`**, `omega_ne_zero`, **`regulator_ne_zero`**, `sha_card_ne_zero`: so Ω, R, |Ш|, ∏c_p, |T| are nonzero; the Néron–Tate pairing is nondegenerate on every basis.
- **`sha_eq`**, `sha_eq_quotient`: `|Ш| = L*(E, 1) · |T|²/(Ω R ∏ c_p)`.
- **`coeff_eq_of_density`**: Hohenberg–Kohn at one prime: where `√p c = a`, `|c| ≤ 2`, one value of the density at the angle `0` at one time fixes `a`.
- **`curveL_eq_of_den`**: same local factors at every prime ⇒ same `curveL` (the Euler product is unique).
- **`sha_from_densities`**: same densities outside `S`, same local factors on `S` ⇒ same `L`, same rank, equal BSD quotients, and `|Ш(E')|` from `E`'s quotient. `exists_densities`: every curve has densities with `S` finite.
- **`bsdQuotient_eq_of_den`**: Cassels' invariance, in the form "the `L`-function determines `Ω R |Ш| ∏ c_p / |T|²`".
- **`residual_entropy`**, `log_norm_two_bsd`: `log ‖Z(u)‖ − (rank + 1) log ‖u − 1‖ → log 2 + log |Ω| + log |R| + log |Ш| + log ∏ c_p − 2 log |T| − log ‖G(1)‖`.
- **`bf_partition`**: for a perfect pairing `R → AddChar P ℂ` and `δ : Q → R`, `Σ_{a, b} ⟨a, δb⟩ = #{δb = 0} · |P|`: the BF path integral counts flat fields (Carlson–Kim's Props 1.1–1.2 mechanism).
- `BFTheory`, `BFTheory.partition_eq`, **`sha_topological`**: a BF theory with Carlson and Kim's counts (`|P| = |E(ℚ)/n| |Ш|`, `|E(ℚ)/n|` flat fields, `n` killing Ш) has partition function `|E(ℚ)/n|² |Ш| = |E(ℚ)/n|² L*(E, 1) |T|²/(Ω R ∏ c_p)`.

**What it teaches.** Ш is the part of the arithmetic that no local probe sees, and its size is still a functional of the local densities. This is the density-functional principle in its strongest form. In physics language it is a ground-state degeneracy: the BF path integral counts flat fields, Carlson and Kim's arithmetic BF theory counts `Ш[n]`, and Park and Park read its functional as the Cassels–Tate pairing. The critical free energy of the prime gas splits into the universal `(rank + 1) log |u − 1|` and a residual entropy assembled from the BSD factors.

**Triviality, and what it does not say.** `sha_eq` is algebra once `bsdQuotient_ne_zero` is known; the nonvanishing comes from the exact order. `curveL_eq_of_den` is uniqueness. `bf_partition` is character orthogonality. `BFTheory` is a hypothesis: Carlson and Kim prove its counts over totally imaginary fields, and over ℚ the real place has to enter. Not here: the Cassels–Tate pairing (|Ш| a square), isogeny ⇒ same local factors.

## 231. Cassels–Tate and the toric code: an alternating perfect pairing makes |Ш| a square, `|e| · |m|`, 2026-12-29

Tom: "Cassels–Tate pairing. Prove |Ш| is a square from an alternating perfect pairing, the toric code's |e|·|m|".
Lean: `Vendor/Whole/Dec29/StrongBSD/CasselsTate.lean`, `RH.StrongBSD.CasselsTate` and `RH.StrongBSD`, 10 theorems, standard axioms (`Axioms.lean`, 34 lines).

**Searched first.** The tree: `Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Uniqueness/Rigidity/Classify/IsotropicBound.lean` (the sphere-packing port's `FinitePairing`: `circleChar`, `circleChar_injective_of_nondegenerate_left`, `card_chars_trivial_on`, `card_isotropic_sq_le`: `|H|² ≤ |G|` for isotropic `H`). OpenAI: `BSD/Common/Parity.lean` (`Double G := G ≃+ M × M`, `Double.card_square`, `Double.alternating`: an alternating perfect pairing into `ℚ/ℤ` gives `Double G`, by splitting off `⟨x, y⟩ ≅ ℤ/n × ℤ/n`), `BSD/Common/AV/CasselsElliptic.lean` (`square_sha_of_dim_one`: `IsSquare (Nat.card A.Sha)` for every elliptic curve, the Cassels–Tate form alternating through the origin line bundle's principal polarization); both in the strong-BSD cone copied on 12-29, not compiled.

- `orth`, `mem_orth`, **`skew`**, **`le_orth_comm`**: the left orthogonal; an alternating pairing is skew, so `M ≤ N^⊥ ↔ N ≤ M^⊥`.
- **`card_orth`**: `|H^⊥| = |G/H|`. The circle characters are injective (the port's lemma) and number `|G|` (`AddCharCircle.card_eq`), so every character trivial on `H` is `circleChar a` for one `a ∈ H^⊥` (`card_chars_trivial_on`).
- **`exists_lagrangian`**: a maximal isotropic `L` (maximal `|L|`) has `L^⊥ = L`: for `z ∈ L^⊥ \ L`, `L + ℤz` is isotropic and larger (`AddSubgroup.eq_of_le_of_card_ge`).
- **`card_eq_sq`**, `isSquare_card`: `|G/L| = |L|`, `|G| = |L|²`. It sharpens the port's `|H|² ≤ |G|` to equality at a Lagrangian.
- `CasselsTatePairing`, **`sha_card_eq_sq`**, **`sha_isSquare`**: `|Ш| = |L|²`.
- **`analytic_sha_square`**: under strong BSD, `L*(E, 1) · |T|²/(Ω R ∏ c_p) = |L|²`.
- **`bf_partition_square`**: the BF partition function of join 230 is `(|E(ℚ)/n| · |L|)²`.

**What it teaches.** The toric code's degeneracy `n² = |e| · |m|` and the squareness of Ш are one statement: a perfect alternating pairing has a Lagrangian, half of the group, and the whole is that half times its dual. In the arithmetic reading, `L` is an electric sector of Ш, and `Ш/L ≅ L^∨` is the magnetic one. Read through strong BSD, the leading coefficient `L*(E, 1)`, divided by the local and geometric factors, is a perfect square.

**Triviality, and what it does not say.** `card_orth` and `exists_lagrangian` are the content. `sha_isSquare` needs the pairing, which is `CasselsTatePairing` here and OpenAI's theorem in their Lean. Not here: `Ш ≅ M × M` (OpenAI's `Double`), the construction of the Cassels–Tate pairing.

## 232. Boost and twist as one phase; the flip along its ray; the touch and the temperature exchanged by an involution, 2026-12-29

Tom: "isn't the light cone twist needed and the inovlaution", then "Prove it in Lean".
Lean: `Vendor/Whole/Dec29/KerrPhase/KerrPhase.lean`, `RH.KerrPhase`, 23 theorems, standard axioms (each printed with `#print axioms`).

**Searched before building.** `rg` over the tree for `tanh`, `sech`, `gudermann`, `light cone`, `frame dragging` in the Kerr files. Found and used
by name: `RH.KerrComplexTime.complex_surface_gravity` (`(κ + iΩ)·2r = (√(M² − a²) + ia)/M` at both horizons), `ergo_touch`
(`a cosh y = M`), `foldKerr_touch`, `foldKerr_horizons`; `ErgoHecke.inner_phase` (`κ₋ = cos θ`, `Ω₋ = sin θ`, `θ = π/2 − gd(½ log q)`, on
`ErgoHecke`'s own hole of the step at `q`); `RH.HawkingPage.yRung_eq_tanh_touch`, `sech_betaRung` (`κ₋ = sech(β/2)`), `tanh_betaRung`
(`Ω₋ = tanh(β/2)`); `WickAngle.gd`; `RH.QueensKerr.partner_omega`, `partner_cold`. `θ_D = gd(β_D/2)` was only in `hawking_page/NOTES.md` §2.

- **The hole.** `spin_div_mass` `a/M = sech y`; `gap_div_mass` `√(M² − a²)/M = tanh y`; **`complex_surface_gravity_rap`**:
  `(κ± + iΩ±)·2r± = tanh y + i sech y`, `y = ½ log(r₊/r₋)`. **`flip_dilation`**: `κ₊ + iΩ₊ = e^{−2y}(κ₋ + iΩ₋)`.
- **The rung.** **`foldKerr_kappa_tanh`** `κ₋ = tanh(½ log(D − 1))`; **`foldKerr_omega_sech`** `Ω₋ = sech(½ log(D − 1))`;
  `foldKerr_eq_ergoHecke`, `foldKerr_inner_phase`.
- **The involution** `x* = −log tanh(x/2)`: `sinh_conjRap`, `cosh_conjRap`, `tanh_conjRap`, `sech_conjRap`, **`conjRap_conjRap`**,
  `gd_conjRap` (`gd x* = π/2 − gd x`). **`betaRung_half_eq_conjRap`**: `β_D/2 = (½ log(D − 1))*`; `touch_eq_conjRap_beta`;
  `foldKerr_touch_temperature`: `κ₋ = tanh y = sech(β/2)`, `Ω₋ = sech y = tanh(β/2)`. **`innerPhase_eq_gd_beta`**: `θ_D = gd(β_D/2)`.
- **The partner.** **`partner_phase`**: `κ = 0`, `Ω = sech y` for the partner of `D = 2k + 2`; the rung's `κ₋ = tanh y`.
  `rung_boost_share`: `κ₋ = k/(k + 1)`.

**What it teaches.** At a horizon the boost and the twist are the real and imaginary parts of one unit number, and its angle is
the rapidity turned into an angle: `cos θ = tanh y`, `sin θ = sech y`. Two involutions act on it. The flip `r ↦ 2M − r` keeps the
angle and slides the scale along the ray by `e^{∓2y}`; its fixed points are the extremal holes, and the partners are extremal, so
they keep `Ω₋ = sech y` and lose the boost. The conjugation `y ↦ −log tanh(y/2)` reflects the angle `θ ↦ π/2 − θ`, swapping `tanh` and
`sech`: it carries the rung's touching rapidity to half its inverse temperature. So the Hawking–Page reading (`κ₋ = sech(β/2)`) and the
touching reading (`κ₋ = tanh y`) of the same horizon are one statement seen through the involution.

**Triviality, and what it does not say.** `foldKerr_eq_ergoHecke` holds by `rfl` after unfolding: the two files define the same hole.
The rest are identities between different expressions (checked at `D = 8`: `κ₋ = 0.75 = tanh(½ log 7)`). `rung_boost_share` is
algebra; no reading of `k/(k + 1)` as a share of spin planes is claimed. No higher-dimensional flip is stated: for `k ≥ 1` the tree has
no map `r ↦ 2M − r`.

## 233. A closed cycle of the billiard turns the discriminant round zero, first era minus second plus third, 2026-12-29

Tom: "yeah dude the whole point is the physics=number theory", "so serach for it", "use use the lean mcp to serach properly". `Vendor/Whole/Dec29/EraKnot/LogDelta.lean`, `Words.lean`, `EraKnot.lean`, `RH.EraKnot`, 16 theorems in `Axioms.lean`, standard, built under memguard. Shown in the billiard section of the Hartnoll page.

**What was there**, found with `lean_local_search` and `lean_tree_search`. `orbitClasses` (the closed orbits of the era map are the primitive hyperbolic classes of `SL₂(ℤ)`), `Am`, `Pm`, `cq`, `mob_orbit`, `dn_orbit`, `PerT` (`RH.GravityLaw.ClassicalLimit`); `epochs` and `epochs_eq` (`GaussErgodic`); the cycle `x² = ax + a` (`bkl_cycle`); in Mathlib `eta_comp_eq_csqrt_I_inv`, `discriminant_eq_q_prod`, `discriminant_eq_E₄_cube_sub_E₆_sq`. No Rademacher function, no Dedekind sum, no logarithm of `Δ`.

**In Lean.**
- `logD`, `exp_logD`, `logD_cont`; `logD_T`, **`logD_S`** (the constant from `τ = i`), **`logD_R`**.
- `Pos`, `Turns`, **`Turns.mul`**, `turns_T`, `turns_R`, `turns_pair`, **`turns_Pm`**, `Turns.unique`.
- `Winds`, `Winds.unique`, `Winds.closed`; `Axis`, `Axis.cycle_closed`, **`Axis.cycle_winds`**; `Axis.trefoil`, `Axis.off_trefoil`.
- `eraLen`, `axis_of_cycle`, **`era_knot`**, `odd_cycle`, `two_eras`.

**What it teaches.** An epoch near the bang is a shear of the lattice, and a shear is one turn of `log Δ`. The two shears turn it opposite ways, and the eras alternate between them; so the history of a cycle is read by the modular form as an alternating sum. The dynamics needs all the digits; `Δ` keeps one number of them, and that number belongs to the class in the modular group.

**Triviality, and what it does not say.** The alternating sum is not put in: `Winds` speaks of a continuous logarithm along the path of lattices and determines the number (`Winds.unique`), and the path is the geodesic of the cycle's matrix (`axis_of_cycle`). `two_eras` shows that every whole number from `0` up occurs. **Check.** For twelve cycles of two to six eras: the turns of `g₄³ − g₆²` counted along the path, and Gauss's integral of the path with a trefoil, both equal to the alternating sum. (With the path as it is, four of the integrals came out wrong at first: in a long era it runs within `10⁻³` and less of the knot, nearer than the polygons were exact. Drawn out of the cusp, or with finer polygons, they agree.) That the turns are the linking number with the trefoil (Ghys 2007) is section 235.

## 234. Ш ≅ M × M: OpenAI's `Double.alternating` in the tree; two copies, `e` and `m`, 2026-12-29

Tom: "Ш ≅ M × M. Prove the strong form, two copies e and m, as OpenAI's Double does".
Lean: `Vendor/Whole/Dec29/StrongBSD/OAIDouble.lean` (`RH.StrongBSD.OAIDouble`, OpenAI's code), `Vendor/Whole/Dec29/StrongBSD/CasselsDouble.lean` (`RH.StrongBSD`), standard axioms (`Axioms.lean`, 44 lines).

**Searched first.** OpenAI's `BSD/Common/Parity.lean` (`Double`, `Double.alternating`, its private `pair` and `orth`), `CohomCharacter.lean` (`QModZ`, `torsion`, `generator`, `order_generator`, `torsion_eq`, `card_torsion`, `dual`), `Admissible.lean` (`KilledBy`, `KilledBy.card`), in the strong-BSD cone copied on 12-29 and not compiled. These declarations need only Mathlib; the files they sit in import Selmer and Sha machinery they do not use.

- `OAIDouble.lean`: those declarations, unchanged, under `RH.StrongBSD.OAIDouble` (1,518 Mathlib jobs, 2 s). **`Double.alternating`**: a finite abelian group with an alternating pairing into `ℚ/ℤ`, nondegenerate on the right, is `M × M`. By strong induction on `|G|`: `y` of maximal order `n`, `x` with `⟨x, y⟩ = 1/n` (`pair`), `G = ⟨x⟩ ⊕ ⟨y⟩ ⊕ K` with `K` the joint kernel (`orth`), and the pairing on `K` again alternating and perfect.
- **`qToR`**, **`qToR_injective`**: `ℚ/ℤ ↪ ℝ/ℤ`.
- `CasselsTatePairingQ`, `toReal`: the Cassels–Tate pairing in `ℚ/ℤ` (OpenAI's hypotheses), and the same pairing in `ℝ/ℤ` as a `CasselsTatePairing` (join 231).
- **`sha_double`**: `Ш ≃ M × M`, `|Ш| = |M|²`.
- **`sector_sizes`**: each copy has the size of a Lagrangian, `|M| = |L|`.
- **`analytic_sha_double`**: under strong BSD, `L*(E, 1) · |T|²/(Ω R ∏ c_p) = |M|²`.

**What it teaches.** The toric code's anyons are `e × m` with `e ≅ m`, and Ш is the same: two copies of `M = ⊕ ℤ/n_i`, built from the successive pairs `⟨x_i, y_i⟩ = 1/n_i`. A Lagrangian is half of Ш as a subgroup; `M` is one factor of a splitting. Their sizes agree.

**Triviality, and what it does not say.** The content is OpenAI's induction. `sector_sizes` compares two square roots of `|Ш|`. Not here: the construction of the Cassels–Tate pairing and its alternation for elliptic curves (OpenAI's `square_sha_of_dim_one`, uncompiled), which is the input `CasselsTatePairingQ`; a choice of `L` that is one of the two copies.

## 235. Ghys's theorem for the billiard's cycles: the turns of `Δ` are Gauss's linking number with the trefoil, 2026-12-29

Tom: "Prove Ghys's step. Show the turns of Δ equal Gauss's linking integral with the trefoil; checked, not proved". `Vendor/Whole/Dec29/GhysLink/Sphere.lean`, `View.lean`, `Lattice.lean`, `Paths.lean`, `ShearLoop.lean`, `Ghys.lean`, `RH.GhysLink`, 27 theorems in `Axioms.lean`, standard, built under memguard. Shown in the billiard section of the Hartnoll page ("show one epoch").

**What was there.** `st`, `dst`, `nsq_st_sub`, `dst_pole` and the bound `G_le` of `HopfLink.Stereo` (218); `gauss_whole` (220); `Crossing.jump` (222); `logD_S`, `Turns.mul`, `turns_Pm`, `Axis.cycle_closed`, `era_knot` (233); in Mathlib `E₄_qExpansion_coeff_one = 240`, `E₆_qExpansion_coeff_one = −504`, `dense_compl_of_dimH_lt_finrank`.

**In Lean.**
- `E`, `E_le`, `E_tendsto`, `ae_level`, **`I_contAt`**; `spin`, `free_dense`, **`I_int`**, **`I_view`**, **`I_const`**.
- `pt`, `knot`, **`pt_off_knot`**; `Om`, `Om_off`, `Om_T`, `Om_S`, `Om_smooth`.
- `om`, `Jp`, **`square`**; `F_add`, **`F_path`**, **`F_deck`**, `I_path`.
- `Dq`, `disc_off`, `ring_cross`, **`ring_speed`** (`155520 r²`), **`ring_link`**, **`F_shear`**.
- `mv`, `Links`, `links_R₁`, **`links_Pm`**, `cycle_link`, **`ghys`**, `ghys_views`, **`turns_eq_linking`**.

**What it teaches.** The logarithm of `Δ` and the magnetic field of a current in the knot are the same potential on the space of lattices. Both add up along paths, both do not see the choice of basis, and so both are fixed by one number, that of one shear; and there both are one turn. The matrix `S` alone decides the sign of the other shear. Nothing about the knot is used but the ring round it: the 240 and −504 of the Eisenstein series, `240 · 3 + 504 · 2 = 1728`, say that the disc of `q` crosses the knot cleanly.

**Triviality, and what it does not say.** `ghys` speaks of `gaussLink`, the double integral of two explicit closed curves in space, and `Winds` of a logarithm along the path of lattices; neither is defined by the other. The viewpoints exist and are dense (`ghys_views`), and the cycles exist (`two_eras`). **Check.** Section 233: twelve cycles, the integral with a trefoil in closed form, with the same sign. **Not here:** the class of the linking number for words that are not products of the two shears with positive exponents (every hyperbolic class has such a word up to sign, `orbitClasses`, but the theorem is stated for the cycles); cycles linked with each other.

## 236. Dedekind sums: the linking number of a cycle from its matrix alone, 2026-12-29

Tom: "Add Dedekind sums. Get the linking number from a cycle's matrix alone, by Dedekind's formula". `Vendor/Whole/Dec29/DedekindSum/Reciprocity.lean`, `Formula.lean`, `RH.DedekindSum`, 16 theorems in `Axioms.lean`, standard, built under memguard. Shown in the billiard section of the Hartnoll page ("The same number from the matrix alone").

**What was there.** `Turns.mul`, `turns_T`, `turns_R₁`, `Turns.unique`, `Axis.trace_eq` (233); `Links.mul`, `links_T₁`, `links_R₁`, `ghys` (235). No Dedekind sum and no reciprocity law, in the tree or in Mathlib.

**In Lean.**
- `saw`, `ded`, `perm_sum`, `ded_mod` (`s(h, k) = Σ r (hr mod k)/k² − (k − 1)/4`), `count_twice`, **`reciprocity`**, `ded_period`, **`ded_shift`**.
- `turnsOf`, `turnsOf_T`, `turnsOf_R`, **`pos_word`**, `turnsOf_whole`, **`rademacher`**, **`dedekind_log`**.
- `era_dedekind`, **`ghys_dedekind`**, `ghys_length`, `two_three` (eras 2 and 3: `(7 2; 3 1)`, `s(1, 3) = 1/18`, the number `−1`).

**What it teaches.** The alternating sum of the eras and Dedekind's sum are the same bookkeeping, once along the word and once from its product. The reciprocity law is what the second shear does to the sum; it is the crossover `S` again, `τ ↦ −1/τ`, which 233 used for `log η` and 235 for the ring round the knot. And the formula splits the linking number into the size of the cycle, `(λ + 1/λ)/c`, and an arithmetic part, `12 s(d, c)`.

**Triviality, and what it does not say.** `ded` is defined by the saw tooth and knows nothing of `log η` or of words; the join is the induction in `pos_word` with `ded_shift`. **Check.** 1,437 cycles of two, four and six eras: the formula and the alternating sum agree at each, `c` up to 1,003. **Not here:** matrices with negative entries, where the formula has the signs of `c` and `a + d` in it; `s(h, k)` for `h` and `k` with a common factor.

## 237. What the Weil conjectures give: the Riemann hypothesis for every variety, Lang–Weil, and three routes to Deligne's bound for `τ`, 2026-12-29

Tom: "okay what else does weil give us?", "go do all of it", "fix the two cheap budgets and wire TauSheaf". On the compiled
port (223): `Vendor/Whole/Dec29/WeilRH/WeilRH.lean` (`RH.WeilRH`), `Vendor/Whole/Dec28/WeilDischarge/TauWeil.lean`
(`RH.WeilDischarge`), `Vendor/Whole/Dec29/TauWeilII/{TauWeilII, TauTrace}.lean` (`RH.TauWeilII`); each with an `Axioms`
file, all standard, built under memguard (`weilrh_axioms.log`, `tauweilii_axioms.log`, `tautrace_axioms.log`). All import
the port, so none is in `Vendor.lean`.

**What was there.** `RH.TauSheaf` (Dec28): Deligne's bound `|τ(p)| ≤ 2p^{11/2}` from two inputs at each `p ≥ 5`,
`Sym10Sheaf p` (a multiset `H` of size `≤ p^{11/2}` with the tower trace formula `towerSum p n = −(pⁿ − 1) Σ_{z∈H} zⁿ`)
and the tower identity `TowerLefschetz p`. In the port: `weil_conjectures` (223), `LAdicSheaf.weightBound` (Tag 03VH,
Weil II), `LAdicSheaf.traceFormula` (Tag 03V2), the vanishing of `H⁰_c` off proper curves (Tag 03VL) and
`curveCoinvariantsInput` (Tag 03VN). For curves, `Dec27/WeilCurves` (131).

**In Lean.**
- `riemannHypothesis`: for every smooth proper geometrically irreducible `X` of dimension `d` over `𝔽_q`, every zero of every
  factor `1 − α q^{−s}`, `α ∈ A i`, is on `Re s = i/2`; `riemannHypothesis_curve`: `Re s = ½` for `H¹` of a curve.
- `top_eq` (`A (2d) = {q^d}`, from duality and `A 0 = {1}`), **`langWeil`**:
  `‖#X(𝔽_{qⁿ}) − 1 − q^{dn}‖ ≤ (Σ_{0<i<2d} #A i) · q^{(2d−1)n/2}`.
- `Sym10Occurs p`, `sym10SheafW_of_occurs`, `ramanujan_of_occurs`, `deligneBound_of_occurs`: with `H` inside the
  weight-11 multiset of a smooth proper variety over `𝔽_p` (Deligne's Kuga–Sato occurrence), `‖z‖ = p^{11/2}` exactly.
- `h1cRoots`, **`h1cRoots_weight`** (Weil II in degree 1, from `weightBound`), `sym10SheafW_iff_twist`,
  `sym10SheafW_of_weightBound`, `ramanujan_of_weightBound`, `WeilIIData`, `deligneBound_of_weightBound`.
- `WeilDischargeConsumers` (`RH.WeilDischarge`, 10 theorems, `discharge_consumers_build.log`): the rest of 223's consumers
  with `hW` gone, `weil_roots`, `isPure_of_inCohomology`, `isPure_of_eqCohomology` (WeilRoots), `formsRamanujan`,
  `hurwitzRamanujan`, `hurwitz_satoTate` (HurwitzWeil), `weil_potentials`, `forms_roots_potential`. Every consumer of
  `WeilConjecturesStatement` in the tree is now discharged; what each still takes is the occurrence of its roots in cohomology.
- `pointSum`, `pointSum_eq_alternating` (the trace formula at `𝔽_{p^N}`), **`pointSum_eq_neg_trace_h1c`** (on a smooth
  non-proper curve with `H²_c = 0`; `H⁰_c = 0` is the port's theorem), `subsingleton_h2c_of_coinvariants`,
  `TowerPointSide`, `towerPointSide_iff_htr`, `TraceData`, `deligneBound_of_traceData`.

**What it teaches.** The Weil conjectures settle the analytic half of every one of the three routes to `τ`, and what is left
on all three is one geometric object: the universal elliptic curve over the surface `{4A³ + 27B² ≠ 0}`, written as a scheme
in the port's language. Its tenfold fibre power is the Kuga–Sato variety of `Sym10Occurs`; `Sym¹⁰` of its `R¹π_*ℚ_ℓ` is the
`ρ` of `WeilIIData`, whose pointwise purity is the tree's Hasse bound at each closed point; and its point count over
`𝔽_{p^N}`, with the `𝔾_m` factor `p^N − 1`, is `TowerPointSide`. The sizes are no longer assumed anywhere.
Lang–Weil is the counting form of the same multisets: a variety over `𝔽_q` has `q^{dn}` points up to the middle weights.

**Triviality, and what it does not say.** `riemannHypothesis` and `langWeil` are short corollaries; their content is
`weil_conjectures`. `towerPointSide_iff_htr` is an equivalence, so `TauTrace` adds no strength to `htr`; what it proves
is that the trace formula, `H⁰_c = 0` and the coinvariants reduce `htr` to a statement about stalks and points only.
**Open:** `Sym10Occurs`; `hD` for `ρ`; `TowerPointSide` (no map yet from the closed points of a port scheme to the tree's
pairs `(A, B)` in `GaloisField p N`); the coinvariants of `Sym¹⁰`; `TowerLefschetz p`. The constant in `langWeil` is the sum
of the middle Betti numbers, not Lang–Weil's bound by degree.

## 238. The shtuka on the Weil-side inputs, prime by prime; Eichler for every half-step family; Weil's bound for cubic sums, 2026-12-29

Tom: "go do all of it". `Vendor/Whole/Dec29/WeilShtuka/{SheafTower, WeilShtuka, EichlerHalfStep}.lean` and
`Vendor/Whole/Dec29/WeilSums/CubicSums.lean`, in `Vendor.lean`; `WeilShtuka/WeilShtukaPort.lean` imports the port and is
not. `RH.WeilShtuka`, `RH.WeilSums`; 44 declarations, standard (`weilshtuka_axioms.log`). Commit b91d03a01.

**What was there.** `DeligneBound` as the hypothesis of the shtuka picture (`RH.PhaseIndependence.Shtuka`,
`RH.ProofStitch.shtuka_picture_proved`, `RH.SpectralShtuka.shtuka_picture_genus`), of `RH.Rank16Holonomy.massGap_rank16` and
of `Δ`'s phases. `HalfStepFamily.Ramanujan` as the hypothesis of `RH.ShtukaRungs.cusp_on_spin_circle` and
`HalfStepFamily.contracts`; `RH.EsTower`'s Eichler correspondence; `RH.TwistHasse.kloosterman_hasse`.

**In Lean.**
- `SheafTowerAt p` (`Sym10Sheaf p ∧ TowerLefschetz p` at `p ≥ 5`), `deligneAt_of_sheafTowerAt`, `deligneBound_of_sheafTower`.
- At one prime, from the inputs at that prime only: `localRH_of_sheafTowerAt`, `gap16_of_sheafTowerAt`,
  `delta_touch_of_sheafTowerAt`, `delta_on_spin_circle_of_sheafTowerAt`, `rapidity_of_sheafTowerAt`. At every prime:
  `massGap_rank16_of_sheafTower`, `delta_phases_of_sheafTower`, `shtuka_picture_of_sheafTower`,
  `shtuka_picture_proved_of_sheafTower`, `shtuka_picture_genus_of_sheafTower`.
- **`familyEichler_iff_ramanujan`** (`q > 0`), `ramanujan_of_familyEichler`, `cusp_on_spin_circle_of_familyEichler`,
  `contracts_of_familyEichler`.
- Port side: `sheafTowerAt_of_occursTowerAt` (Deligne's occurrence gives `SheafTowerAt p` through the discharged Weil
  conjectures), **`ramanujan_of_familyPointCount`**, `ramanujan_of_familyTateLefschetz`.
- `asCurve_isElliptic` (`y² + sy = x³ + A₂x² + A₄x + A₆`, `Δ = s⁴`), `card_point`, `traceOfFrobenius_asCurve`,
  **`cubic_sum_sq_le`**: `(Σ_{x∈𝔽_{2ⁿ}} χ(cx³ + b₂x² + b₁x + b₀))² ≤ 4q` for `c ≠ 0`; `cubic_sum_char_sq_le` for every
  nontrivial character; `cubic_sum_spin_circle`: the sum is `−(α + ᾱ)` with `|α| = √q`.

**What it teaches.** The shtuka's dependence on `τ` is local: at each prime the gap, the spin circle, local RH and the
rapidity need only the two inputs at that prime, and the global statements are the conjunction. The Eichler door is exactly
Ramanujan for the family (`familyEichler_iff_ramanujan`), so the Weil conjectures reach every half-step family through one
object, the curve whose Jacobian carries the family's Hecke module (`FamilyPointCount`). The cubic sums are the third
complete exponential sum on the spin circle beside Kloosterman's and the curves' traces: an Artin–Schreier curve turns the
sum into a trace of Frobenius, and Hasse gives square-root cancellation.

**Triviality, and what it does not say.** The shtuka theorems are the old consumers with `DeligneBound` replaced; the
content is the localisation and the port-side producer of `SheafTowerAt`. **Open:** `FamilyPointCount` for any family but
the level-1 genus (which `RH.FltInputs.ramanujan_every_level` already gives); exponential sums for odd `p` (the
Artin–Schreier curve of degree `p` as a port scheme, `H²_c = 0` and `dim H¹_c = deg f − 1`).

## 239. The Gaussian throat carries the horizon's phase; the cut tower's eigenvalues are the throat's Gauss nodes, and the throat is a point of the amplituhedron, 2026-12-29

Tom: "so we totally blew the whole nima stuff .. yeah I mean you could prove those two joins it will work".
Lean: `Vendor/Whole/Dec29/KerrPhase/GaussianPhase.lean` (`RH.KerrPhase`, 6 theorems) and `Vendor/Whole/Dec29/ThroatNodes/ThroatNodes.lean`
(`RH.ThroatNodes`), standard axioms (each printed with `#print axioms`).

**Searched before building.** Meixner–Pollaczek is recorded in the tree (`OAI/Bridge/JacobiTower.lean`, `JacobiThroat.lean`, the prolate gate
notes, which checked the bridge's moments numerically to `n ≤ 59`). Used by name: `RH.JacobiThroat.hasDerivAt_FR`, `bR_zero`, `bR_two`, `FR`,
`throat_gaussian`; `RH.KerrPhase.foldKerr_omega_sech`, `foldKerr_kappa_tanh`; Mathlib's `IsHermitian.spectral_theorem`,
`det_vandermonde_ne_zero_iff`, `Tuple.monotone_sort`; `RH.SyntheticRR.BlockAmplituhedron.momentRows_mul`; `RH.ArkaniHamedJoin.nodes_flips_two`.
`RadauNodes.quadrature` works with finitely many weighted points, so it could not take the throat measure directly; the join goes through
the tower's moments.

- **Gaussian phase.** **`omega_gaussian_throat`**: the rank-2 tower run for `y = ½ log(D − 1)` has bottom-level limit `Ω₋`.
  **`rung_phase_gaussian_state`**: at `y` the coherent state keeps amplitude `Ω₋` and has moved weight `κ₋²` (`hasSum_FR_two_succ`).
- **Moments.** **`iteratedDeriv_throat`**: `dʲ/duʲ (1/√cosh u)ⁿ |₀ = iʲ ⟨e₀, Jʲ e₀⟩` (`Φ`, `iteratedDeriv_Φ`, `Φ_at_zero`).
- **Cut tower.** `mvN_eq_mv` (finite propagation to `2N + 1`), `towerMat_pow_apply`, `towerMat_pow_entry` (`(Aʲ)ₘ₀ = ∑ᵢ Uₘᵢ U₀ᵢ λᵢʲ`),
  `krylov_eq` (`K = U · diag(U₀·) · V(λ)`), `krylov_det` (triangular, diagonal `∏ b_l > 0`, `mv_diag`), **`eig_injective`**,
  **`weight_ne_zero`**.
- **Gauss.** **`cut_tower_gauss`**: `∑ᵢ (U₀ᵢ)² λᵢʲ = ⟨e₀, Jʲ e₀⟩` for `j ≤ 2N + 1`, distinct `λ`, positive weights; **`throat_gauss`**,
  `throat_gauss_deriv` (sorted, and read on the derivatives).
- **Amplituhedron.** **`throat_point`**: `momentRows x w k · nodeCurve x d = (⟨e₀, J^{a+I} e₀⟩)` when `k + d ≤ 2N + 3`; **`throat_flips`**:
  for `k ≤ K` the throat's point in `G(k, k + 2)` reads exactly `k` flips, given no bracket vanishes.

**What it teaches.** The throat is a positive point of the amplituhedron. Its Hankel matrix of moments is what Arkani-Hamed's binary code
reads, and the nodes that carry it are the eigenvalues of the cut tower: the same Jacobi matrix whose evolution converges to the throat
(`jacobi_throatR`). The Nima half of the day and the throat half meet in one matrix. Checked at stdout: rank 2 gives the Euler numbers
`1, 1, 5, 61`, rank 4 `1, 2, 16, 272` (the Taylor coefficients of `sech² u`). The Gaussian phase says the horizon's unit number is a
state of the rank-2 tower: twist the amplitude that stayed, boost squared the weight that left.

**Triviality, and what it does not say.** `throat_gauss` is existential; `cut_tower_gauss` names the nodes (the eigenvalues of `towerMat n N`)
and weights. The moments are those of the functional `(−i)ʲ dʲ/duʲ|₀` of `(1/√cosh u)ⁿ`; that it is the moment functional of `|Γ(n/4 + it/2)|²`
needs differentiation under `throat_spectral_gammaR`'s integral and is not proved. `throat_flips` keeps `nodes_flips_two`'s hypothesis that no
bracket vanishes. In `GaussianPhase` both sides are `sech` and `tanh` of the same number; why the hole's rapidity is the tower's time is open.

## 240. The strong-BSD joins in two layers; OpenAI's Cassels–Tate pairing named for every curve, 2026-12-29

Tom: "can we just bring what we need in a a hypothesis", "Name it", "we're here to prove the physics and I'll leverae the outside proofs.. and I can COMPILE them laster", "make the joins light, statements in Mathlib-only files".
Lean: `Vendor/Whole/Dec29/StrongBSD/`, standard axioms: `Axioms.lean` (light, 47 lines), `AxiomsCurve.lean` (heavy, 16 lines).

- **`CasselsTateAlternating`** (`CasselsTateAlternating.lean`): every elliptic curve over ℚ has a `CasselsTatePairingQ`, OpenAI's theorem (`AV.double_sha_of_dim_one`, through `EC.origin_class`, `EC.exists_cross_pairing`, `Biext.ct_alternating`; its cone 718 modules, 361 built here). **`sha_double_all`**, **`sha_isSquare_all`**, `analytic_sha_double_all_of`, `bf_partition_square_all`.
- **The light layer** speaks of any continuation `L` of `L(E, s)` (`Continues E L`): `exists_continues`, `order_of_continues`, `leading_of_continues`, `div_pow_tendsto_of_continues`, `densityL_leading` (for `G` analytic and nonzero at `1`), `leading_ne_zero_of_continues`, `sha_eq_of_continues`, **`continuation_eq_of_lseries`**, **`sha_from_lseries`**, `bsdQuotient_eq_of_lseries`, `residual_entropy_of`, `sha_topological_of`, `analytic_sha_square_of`, `analytic_sha_double_of`. `zetaShift` and `densityL` are restated with the density fabric's definitions (`densityL_eq` is `rfl`). It imports Mathlib, `Statement.lean`, `IsotropicBound` and `OAIDouble`: 3,850 jobs, 21 s, 3.3 GB.
- **`Curve.lean`** keeps the earlier names for the specializations to `curveL`: `curveL_continues`, `leading_curveL`, `curveL_div_pow_tendsto`, `density_leading`, `residual_entropy`, `leading_ne_zero` (unconditional, weakBSD), `sha_eq`, `sha_topological`, `analytic_sha_square`, `analytic_sha_double`, `analytic_sha_double_all`, and the densities' side: `curveL_eq_of_den`, `coeff_eq_of_density` (Hohenberg–Kohn at one prime), `sha_from_densities`, `bsdQuotient_eq_of_den`, `exists_densities`. 41,607 jobs, 232 s, 15 GB.

**What it teaches.** The joins never needed `curveL`: strong BSD supplies its own continuation, with its order and leading coefficient. The tree's analytic machinery is needed only to say that the density product is that continuation over `ζ(2u − 1)`. So the physics can be built on statements and compiled in seconds; the heavy specialization is one module, compiled when the result is worth it.

**Triviality, and what it does not say.** The light theorems are the earlier ones with `curveL` replaced by a hypothesis `Continues E L`; the heavy ones restate the earlier names through them. `CasselsTateAlternating` and `StrongBSD` are named statements of OpenAI's theorems, not compiled here.

## 241. `H¹` of an elliptic curve in the port is the tree's `x² − a x + q`: the Weil conjectures meet the Hodge model, 2026-12-29

Tom: "we have hodge", "read the DAG", "soo wire it up". `Vendor/Whole/Dec29/WeilHodge/{PowerSums, HodgeShape, GluedFinite,
WeilHodge}.lean`, `RH.WeilHodge`, 31 declarations, standard (`weilhodge_axioms.log`); the first three in `Vendor.lean`,
`WeilHodge.lean` imports the port and is not.

**What was there.** `RH.CMTorus.HodgeRing.frob` (Frobenius on the model `H¹(Eⁿ)` with `F² − aF + q = 0`), `holeShape`,
`tate_ordinary` and `TateCl` (`Dec27/CMTorus`, Tate's theorem for the powers of an ordinary curve, STATE 751–757);
`RH.FrobeniusCount.frobenius_charPoly_ap`, `frobR_eR`, `frobeniusTrace_eq_traceOfFrobenius` (Dec28); `RH.CurveZeta.powerSum`
(Dec25); `RH.FreyStitch.spin_circle` (Hasse); FLT's glued curve model; in the port, `weil_conjectures` (223).

**In Lean.**
- `multiset_eq_of_powerSum_eq`: multisets of nonzero complex numbers with the same power sums are equal (Artin's
  independence of characters); `frobRoots a q`, the roots of `x² − a x + q`, with power sums `RH.CurveZeta.powerSum`;
  `curveRoots W`, `curveRoots_count`: `#W(𝔽_{qᵐ}) = qᵐ + 1 − Σ zᵐ`.
- `curve_count`: `#V(E) = 1 − Σ_{α∈A 1} α^m + q^m` for every curve `V`; **`weilH1_unique`**: the port's `A 1` is an invariant
  of the curve; **`weil_H1_eq_curveRoots`**: every smooth proper geometrically irreducible curve with the point counts of
  `W` (`IsWeierstrassModel`) has `A 1 = curveRoots W`; **`weil_H1_frobenius`**: over `𝔽_p`, `∏_{A 1}(x − α) = x² − a_p x + p`,
  the polynomial that kills Frobenius on `W(K̄)`; `hasse_of_model`.
- **`hasEigenvalue_frob_iff`**: the eigenvalues of `HodgeRing.frob n a q` are exactly `frobRoots a q`;
  `curveRoots_eq_holeShape`: `{π, π̄}`; `tate_on_curveRoots`.
- `glued_isProper_smooth_places`, `glued_finite`: FLT's glued curve over every perfect field, so every finite field, is
  proper and smooth of relative dimension 1, closed points the places.

**What it teaches.** Three Frobenii of one elliptic curve are one multiset: the eigenvalues on the port's étale `H¹`
(Grothendieck–Deligne), the eigenvalues of the tree's Hodge model `frob` on `H¹(Eⁿ)` (where Tate's theorem is proved), and
the roots of the point-count polynomial `x² − a x + q`. They meet in `frobRoots`, since the Hodge model's closure reaches
grh-compact and cannot sit beside the port; the power sums are the point counts, and power sums fix a multiset. So Tate's
theorem in the model is Tate's theorem for the real `H¹`, once the curve is a scheme.

**Triviality, and what it does not say.** `weil_H1_eq_curveRoots`, `weil_H1_frobenius` and `hasse_of_model` assume a model
`V` of `W`; mathematically one exists (the projective closure), in Lean none is built yet, so they are not yet shown to
apply to a curve. **Open, and shared with 237:** the scheme. For `W`: `L/𝔽_q(x)` finite separable as `IntermediateField`
data, `GeometricallyIrreducible` of the glued model, and its point count (the port's `natCard_fieldValuedPoints` with
P2M's place count). For `τ`: the same in the family over `{4A³ + 27B² ≠ 0}`. One construction serves both.

## 242. At rank 2 the tower's moments are the moments of `|Γ(½ + it/2)|²`; the cut tower is the Gauss rule of the measure, 2026-12-29

Tom: "Prove it at rank 2. Use |Γ(½ + it/2)|² = π/cosh(πt/2), then differentiate the Fourier integral".
Lean: `Vendor/Whole/Dec29/ThroatNodes/GaussianMoments.lean`, `RH.ThroatNodes`, 13 theorems, standard axioms (`sech_fourier` too).

**Searched before building.** The tree's Plancherel identity (`throat_spectral_gamma`, `throat_spectral_gammaR`) is stated at rank 1 only. The
Fourier transform of `sech` is in the tree: `sech_fourier` (`Theorems/Thm_sech_fourier.lean`, from `EllipticLimit`): for `|Re ω| < π`,
`∫ e^{ωr}/cosh(πr) dr = 1/cos(ω/2)`, with integrability; also `RH.ZQSwitch.MagicMap.integral_sech_half_cos`. Used by name with Mathlib's
`Complex.Gamma_mul_Gamma_one_sub`, `Complex.Gamma_conj`, `Real.iteratedDeriv_fourier`, `iteratedDeriv_comp_const_smul`,
`Measure.integral_comp_div`, `integral_neg_eq_self`, and join 239's `iteratedDeriv_throat`, `cut_tower_gauss`, `throat_point`.

- **`norm_Gamma_half_sq`**: `|Γ(½ + it/2)|² = π/cosh(πt/2)` (on `Re s = ½`, `1 − s = s̄`).
- **`fourier_sechC`**: `𝓕(1/cosh(π·))(w) = 1/cosh(πw)`; `integrable_pow_sechC`: every moment is finite (`|x|ⁿ ≤ (2/π)ⁿ n! (e^{πx/2} + e^{−πx/2})`,
  `sech_fourier` at `ω = ±π/2`).
- `moment_two_fourier`: `(iπ)ʲ ⟨e₀, Jʲ e₀⟩ = (−2πi)ʲ ∫ xʲ/cosh(πx) dx`, by differentiating the Fourier integral `j` times.
- **`gaussian_moments`**: `⟨e₀, Jʲ e₀⟩ = (1/2π) ∫ tʲ |Γ(½ + it/2)|² dt` (evenness, then `t = 2x`).
- **`gaussian_cut_gauss`**: the rank-2 tower cut at `N` integrates `tʲ`, `j ≤ 2N + 1`, exactly against `(1/2π)|Γ(½ + it/2)|² dt`, with distinct
  nodes and positive weights. **`gaussian_point`**: its amplituhedron point is the Hankel matrix of the measure's moments.

**What it teaches.** At rank 2 the chain is closed from end to end: the Gaussian-integer tower's coherent state, the Kerr factor's modulus
`|Γ(½ + it/2)|²`, its Gauss nodes, and Arkani-Hamed's positive point are one object. The moments are the Euler numbers `1, 1, 5, 61, 1385`
(the integral checked at stdout).

**Triviality, and what it does not say.** The two sides are defined apart: the tower's recursion in `b_m = m`, and the integral of `|Γ|²`.
For ranks other than 2 the Fourier transform of `|Γ(n/4 + it/2)|²` is in the tree only at rank 1 (`throat_spectral_gamma`), and the
moments there would need the same differentiation with a decay bound for `Γ`; not done here.

## 243. The light YM layer: existence with a mass gap at SU(3) from one inequality on Alpöge and Sussman's constant, 2026-12-29

Tom: "now prove the physics ym", "Light YM layer. Outside YM theorems as named statements; prove the gap target from the one open input, fast compiles".
Lean: `Vendor/Whole/Dec29/YMLight/{Outside, Gap}.lean`, `RH.YMLight`, 5 theorems with `#print axioms`, standard (`Axioms.lean`); 8,948 jobs, 23 s, 5.8 GB.

**The outside theorems, read first.** OpenAI's `JointExistence` (existence, 10-28) and running to `bar` (`History`); Alpöge and Sussman's `continuum_limit` (`ethanwsussman/QFT@d4fb857`, `YM4_general_v1/Challenge.lean:258`: Osterwalder–Schrader axioms with `cluster`, a limit with no rate, so no gap) and `CubeBound` (`UVCube.lean`); Tom's door `jointExistenceWithGapAt_of_periodRateAt` (ym_gap). None gives the gap.

- `TomDoor₃` (= `Door₃`), `PassageAlong N K q n₀ n₁ ℓphys T`: Alpöge and Sussman's cube bound at the passage, read along a family whose spacing follows their running (their `passage_slope` makes the passage block a fixed physical length; that reading is the statement's content).
- **`physicalBox_of_passageAlong`**: with `K n⁴ < 1/1280`, one box of side `ℓ n`, physical size at most `ℓphys`, defect at most `16 K n⁴ < 1/80` on the family: `boxDefect ≤ cubeDefect` (`RH.DefectClimb.boxDefect_le_cubeDefect`) and `cubeDefect(ℓn) ≤ 16 K n⁴` (`RH.CubeExcess.cubeDefect_le_of_cubeBoundAt`).
- **`chainOpen₃_of_passage`**: so `ChainOpen₃` (`chainOpen₃_of_physicalBox`).
- **`ym_mass_gap_su3`**: `JointExistenceWithGapAt gauge₃` from Tom's door, their bound along the families and `K n⁴ < 1/1280`; `ym_mass_gap_su3_of_input` is `target_su3`.
- **`physical_gap_of_passage`**: for every `SU(N)`, no door: a ratio `e^{−Δ a}` of the transfer spectra along the family, `Δ > 0` (`far_of_physicalBox`, `gap_of_far`).

**What it teaches.** The short-distance half is Alpöge and Sussman's renormalisation group, the passage to the continuum is Tom's door, and the tree's chain joins them: what is left of the Yang–Mills mass gap is one number, their constant at the passage, below `1/1280`. On the tree's side it is one box of bounded physical size with defect below `1/80`, the whole of link 5, now in a layer that compiles in 23 seconds.

**Triviality, and what it does not say.** `physicalBox_of_passageAlong` assembles two proved inequalities and arithmetic; the rest is the chain. `PassageAlong` is their theorem read along a family (the reading of their flow is not Lean); `TomDoor₃` is ym_gap's theorem, not built at our pin. The inequality is open: their bound grows like `n⁴`, and nothing shows the constant below the threshold.

## 244. The SU(2) gap at weak coupling on a fixed twisted torus, 2026-12-29

Tom: "how do we prove yang mills now given the recent developments", then "Twisted torus gap. Prove the weak-coupling SU(2) gap on a fixed twisted torus; no continuum claim".
Lean: `Vendor/Whole/Dec29/TwistedTorus/` (18 files, 5,300 lines), `RH.TwistedTorus`, `#print axioms` in each file, standard, no `sorry`; built under memguard; not checked by a second reader.

**What was there.** `RH.TwinObjects.flat_iff`, `hard_floor` (when a twisted field can be flat, on cubes `L⁴`); `RH.OneBox` (the doubling criterion for four equal directions, `exists_top`, `Twist`, the kernel of a slice); `RH.ToricCode.sigZ`,
`sigZ_congr` (signs on the faces); `RH.DefectClimb.sec_contract` (the flux against the area). Not there: a kernel whose slice carries a twist, Laplace's method, any gap at weak coupling in four dimensions.

**In Lean.** Wilson's `SU(2)` theory on `(ℤ/l)² × ℤ/a × time`, one unit of 't Hooft flux through `(ℤ/l)²`.
- **`twisted_torus_gap`**: for every `l ≥ 1` there are `L₀`, `β₀` such that at every `β ≥ β₀` and every long side `a ≥ 2L₀` the transfer operator has, in each of the two electric flux sectors along `a`, the ratio `e^{−(log 2)/L₀}`, whatever `a`
  **and whatever `β`**; on all states the ratio is `max (e^{−(log 2)/L₀}) (tanh (β l²))`. **`twisted_torus_uniform`**: one `δ(β) > 0` for all long sides.
- `laplace`, `moving_zero`: Laplace's method at finitely many minima that move with a parameter, from first derivatives. `orbit_limit`: an integral of a gauge-invariant weight from one with the gauge fixed, by one exact average over the gauge
  group (`fix_eq`), with no slice and no Jacobian. `integral_links`: Haar measure on `SU(2)` as an integral over the quaternions.
- `act_eq_sq`: round a flat twisted field the action is `½ ∑ |u_μ · T_μ u_ν − u_ν · T_ν u_μ|²`. `hodge`: with the gauge function its second order is one Laplacian for each direction. `weak_limit`: the limit for any flat twisted field with a gap.
- `bg_zeros`: the zeros of the action of the twisted box are four gauge orbits; `no_flat`: with a second unit of flux there are none; `bg_rigid`: the gauge symmetries are `±1`; `bg_gapped`: the covariant Laplacian is at least `4/l²`.
- **`box_limit`**: the box tends to `2 ((2π)⁶)^{sites} / ∏ det (lap t (Am c))`, `c` over the three colours; `lap_purity`: its purity at the time `t` is at least `1 − O(l² a (1 + 2/l)^{−t})`.

**What it teaches.** The flux makes each colour come back from the small torus turned by `i` or by `j`, so no colour can stand still: that is the whole gap at weak coupling, about `2/l` in lattice units, and it needs two holonomies that do not
commute. Light has no such pair, so nothing here applies to it. The two electric fluxes along the long side have the same limit, so their splitting is the only thing left that closes as `β → ∞`: the gap of the full operator is a string of flux, and
its cost is what falls with the coupling.

**What it is not.** `l` is a number of sites, fixed while `β → ∞`: no gap on `ℝ⁴`, nothing on the continuum, and `β₀(l)` is not computed. **Open:** the step from `l` to `2l` with the coupling falling. Doubling both sides of the small torus puts
four units of flux through it, and four are none, so the twist has to be put back at each size.

**Beside it.** T. Misumi, arXiv:2612.00849 (1 December 2026), claims this gap in infinite volume, with the glueball below two torelons, on paper; only its abstract was read and nothing of it is used. The plan of the Lean proof (a sector-wise
box test, Laplace's method, the determinants) follows a paper proof in `github.com/arhancanli/yang-mills-mass-gap`, `core/CORE.md` §5 (22 December 2026, read on 29 December), which credits Misumi.

**A reading of §186 and §243, not a theorem.** Both ask that the constant of Alpöge and Sussman's cube bound at their passage be below `1/1280`. There the coupling is still weak and the box is a fixed number of blocks, and `fixed_box_fails` says that in
Wilson's own theory such a box fails the test. I expect the inequality to be false at their passage for that reason; the box has to be taken further, by the number of doublings left to strong coupling. Neither is proved.

**Triviality.** `HasRatio` is asked on every long side at once, with a rate that does not see `β`; `untwisted`: without the signs `s3W` the kernel is `RH.OneBox.siteKernel`, so the flux is the only thing added to Wilson's theory.

## 245. Every elliptic curve over a finite field as a scheme with its points; `τ`'s tower sum on the universal curve's base, 2026-12-29

Tom: "keep going", "build the universal curve for tau too". `Vendor/Whole/Dec29/WeilModel/` (`RH.WeilModel`, 8 modules, 78
declarations, `weilmodel_axioms.log`) and `Vendor/Whole/Dec29/WeilFamily/{UniversalCurve, JLine}.lean` (`RH.WeilFamily`,
48 declarations, `weilfamily_l1_axioms.log`); all within `propext, Classical.choice, Quot.sound`. In `Vendor.lean` but
`WeilModel/{GeomIrred, WeilModel}.lean`, which import the port.

**What was there.** 241's `IsWeierstrassModel`, `weil_H1_eq_curveRoots` and `glued_finite`; FLT's glued curve model and
`ιInf_mem_range_ι₀_iff`; P2M's function field and separability of `W` (private, from its Hasse solution) and Riemann–Roch's
`coordinateRingEquivIntegers` and `infinityZ`; the port's Stacks 054Q `geometricallyIrreducible_tfae_functionField`;
`RH.TowerCancellation.towerSum`, `TowerLefschetz`, `RH.RankinPower.isElliptic_shortW`, `RH.CongruentNumber.card_shortCurve`.

**In Lean.**
- `model W` (FLT's glued curve of `Frac k[W]` at `x`), proper, smooth of relative dimension 1, and
  `geometricallyIrreducible_model` (`separableClosure_eq_bot`: an element algebraic over `k` lies in `k[W]`, and the degree of its
  norm forces it into `k`).
- **`natCard_points`**: `#Hom_k(Spec E, model W) = #W(E)` for every finite `E ⊇ k`, in every characteristic. The affine chart is
  `k[W]`; at infinity `z(z + a₁s + a₃s²) = s(1 + a₂s + a₄s² + a₆s³)` gives `e ≥ 2`, so `Σ e f = 2` leaves one point.
- **`weil_H1_curveRoots`**: for every elliptic `W` over every finite field, the port's `H¹` Frobenius multiset of `model W` is
  `{π, π̄}`, the roots of `x² − a x + q`. No hypothesis. `hasse` (Hasse from Deligne), `weil_H1_frobenius`,
  `weil_H1_shortW`, `weil_H1_shortW_five` (`y² = x³ + x + 1` over `𝔽₅`).
- `U = Spec k[A, B][1/(4A³ + 27B²)]`, `univCurve`, `overHomEquiv`/`pointEquiv` (the points of `U` are the nonsingular pairs),
  `fibre_eq`, `cuspEquiv` (`t ↦ (−3t², 2t³)`), **`natCard_U`**: `#U(𝔽_q) = q² − q`; `traceOfFrobenius_scale`
  (`(u⁴a, u⁶b)`: unchanged), `traceOfFrobenius_twist` (`(u²a, u³b)`: times `χ(u)`).
- `towerSum_eq_sum_schemePoints`, `towerSum_eq_sum_roots`; `sum_generic` (`(λ, c) ↦ (λ²c, λ³c)` is a bijection
  `𝔽^× × {c ≠ 0, 4c + 27 ≠ 0} → {ab ≠ 0} ∩ U`); **`towerSum_decomp`**: `towerSum p n = (pⁿ − 1) Σ_c h₁₀(c, c) + Σ_{b≠0} h₁₀(0, b)
  + Σ_{a≠0} h₁₀(a, 0)`; `towerSum_jZero`, `towerSum_j1728` (each `(pⁿ − 1)(−p^{5n})` where the curve is supersingular);
  **`towerSum_eq_of_mod_twelve`**: for `pⁿ ≡ 11 mod 12`, `towerSum = (pⁿ − 1)(J − 2p^{5n})`; `jLine_of_towerLefschetz`;
  `decomp_check` (kernel, `p = 5, 7, 11`, on the tree's `lefschetzSum`).

**What it teaches.** 241's three Frobenii now meet on an actual curve: every elliptic curve over a finite field is a scheme,
its étale `H¹` is `{π, π̄}`, and Tate's theorem in the Hodge model is Tate's theorem for it. For `τ` the factor `pⁿ − 1` of
`TowerLefschetz` is the free action `λ·(a, b) = (λ²a, λ³b)` of `𝔾_m` on the surface away from `j = 0, 1728`; its orbits
are the fibres of `a³/b²`, the `j`-invariant in other coordinates. So the surface sum is `pⁿ − 1` times a `j`-line sum plus
the two CM points, and where both CM curves are supersingular (`pⁿ ≡ 11 mod 12`) the whole sum is `(pⁿ − 1)(J − 2p^{5n})`.

**Triviality, and what it does not say.** `natCard_points` compares two different counts through the charts;
`weil_H1_shortW_five` meets every hypothesis on a real curve. `towerSum_decomp` is a reindexing, but through a bijection
that is proved, and its special terms are closed only in the supersingular residue classes; elsewhere they are
`(pⁿ − 1)/3` and `(pⁿ − 1)/2` times sums over cube and square classes, not yet shown to be `(pⁿ − 1)` times an integer.
**Open:** the fibres joined to the port's `H¹` (`FibreH1`, with `model` per fibre), `E → U` as a scheme, `R¹π_*` (locally
constant by the port's Tag 0GKD, a `π₁`-module at each level `ℤ/ℓⁿ` by its Tag 0DV5) and the passage to one `ℚ_ℓ`-representation.

## 246. `τ`'s tower sum is a sum of `Sym¹⁰` traces on the port's `H¹` of the fibres; the universal curve `E → U`, proper, 2026-12-29

Tom: "build the universal curve for tau too". `Vendor/Whole/Dec29/WeilFamily/{FibreH1, TowerModel, UniversalScheme,
UniversalFibres, TowerPointSideJLine}.lean` (import the port) and `{JLineSums, LAdicPassage}.lean` (in `Vendor.lean`);
25 declarations, standard (`weilfamily_axioms.log`).

**In Lean.**
- **`towerSum_eq_sum_sym10_H1_model`**: for `p ≥ 5`, `n ≥ 1`, at every `𝔽_{pⁿ}`-point `φ` of `U` the fibre's curve
  `model (shortW a b)` (245) has Weil multisets, and for every choice `A φ 1 = {π_φ, π̄_φ}`, `‖π_φ‖ = √pⁿ`, and
  `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`; the same over the scheme points `Spec 𝔽_{pⁿ} ⟶ U`. No hypothesis.
- `E = Proj(R[X, Y, Z]/(Y²Z − X³ − AXZ² − BZ³))` over `R = k[A, B][1/Δ]` (the port's `projQuotient`), `E_closedImmersion`,
  **`isProper_toU`**: `E → U` is proper. `isProper_fibre`, `fibrePointsEquiv`, `fibre_baseChange`.
- `towerSum_eq_jLine`, `towerPointSide_iff_jLine`: TauTrace's `TowerPointSide` is a statement on the `j`-line,
  `(pᴺ − 1)·jGeneric + jZero + j1728 = (pᴺ − 1) p^{5N} · pointSum`; at `pᴺ ≡ 11 mod 12`, `jGeneric − 2p^{5N} = p^{5N} · pointSum`.

**What it teaches.** Every term of `τ`'s tower sum is now a trace of Frobenius on `Sym¹⁰` of an actual étale `H¹`, the port's,
of an actual curve: the Lefschetz side of Deligne's argument holds point by point with nothing assumed. What separates it
from `TowerLefschetz` is the global step, the same sum as one alternating trace on `H^*_c(U, Sym¹⁰ R¹π_*)`, and that needs
`R¹π_*` as one `ℓ`-adic sheaf on `U`.

**Triviality, and what it does not say.** `TowerModel` is FibreH1 with 245's models plugged in; its content is 245 and the
port. `towerPointSide_iff_jLine` is `towerSum_eq_jLine` substituted. **Named, not proved:** `UnivSmooth` (`E → U` smooth of
relative dimension 1; on the affine chart `(18Ax − 27B)g + (−6Ax² + 9Bx − 4A²)g′ = −(4A³ + 27B²)`, `g = x³ + Ax + B`, puts `Δ` in
the Jacobian ideal), `UnivFibreCount`, `UnivFibreGeomIrred` (`E`'s own fibres; `TowerModel` does without them through 245's
models), and `LAdicPassage` (compatible mod-`ℓⁿ` representations with open kernels are the reductions of one continuous
`ρ : G → GL_r(ℚ_ℓ)`). **Correction, same day:** `LAdicPassage` as named (any group with any topology) is false,
`not_lAdicPassage_sierpinski` (`ℤ/2` with open sets `∅, {1}, univ` and the sign system); with left translations continuous
it is proved, `lAdicPassage`, `lAdicPassage_of_isTopologicalGroup` (the form the étale `π₁` uses), `lAdicPassage_unique`
(`LAdicPassageProof.lean`, 23 declarations, standard). And `UnivSmooth` as named (any field) is false in characteristic 2,
where the fibres are singular; it is being proved with `2, 3` invertible. With `UnivSmooth`, the port's Tag 0GKD makes `R¹π_*` locally constant and Tag 0DV5 a `π₁`-module at
each level; `LAdicPassage` then gives `ρ`.

## 247. The universal curve is smooth and proper; its fibres have the points of `y² = x³ + ax + b`, 2026-12-29

`Vendor/Whole/Dec29/WeilFamily/{HypersurfaceSmooth, QuotientChart, UniversalSmooth, UniversalTower, UniversalCount}.lean`,
51 declarations, standard (`univsmooth_axioms.log`); `HypersurfaceSmooth` (Mathlib only) in `Vendor.lean`, the rest import
the port. `LAdicPassageProof.lean` (246's correction) the same day.

**In Lean.**
- `locally_isStandardSmoothOfRelativeDimension_of_span_pderiv`: a hypersurface `R[X]/(f)` whose partials generate the unit
  ideal is locally standard smooth of relative dimension `#vars − 1` (Mathlib's `localizationAway` composed with `naive`).
- `chartQuotEquiv`: each standard chart of `Proj(R[T]/(F))` is the dehomogenised hypersurface, for any ring and any
  homogeneous `F` (the port's `chartEquiv`, `awayMk_mem_ker_awayMap_iff`, `surjective_awayMap_of_eventually_surjective`).
- **`smoothOfRelativeDimension_toU`** (`2 ≠ 0`): `E → U` is smooth of relative dimension 1. `D₊(Y) ∪ D₊(Z) = E`; on `Z = 1`,
  `2Δ = 2(−6Ax² + 9Bx − 4A²)(−3x² − A) − (18Ax − 27B)y·2y + 2(18Ax − 27B)f`, on `Y = 1` a second certificate, both by
  `linear_combination`; characteristic 3 included. `smooth_isProper_toU`: the instance hypotheses of the port's Tag 0GKD.
  `singular_fibre_char_two`: in characteristic 2 the fibre over `(0, 1) ∈ U` is singular at `(0, 1)`.
- **`card_EPoints`**: the `F`-points of `E` over a point `φ` of `U` are the points of `y² = x³ + ax + b`, the affine ones on
  `D₊(Z)` and `(0 : 1 : 0)`; `univFibreCount`. `towerSum_eq_sum_sym10_H1_univ_count`: 246's tower theorem on `E`'s own fibres,
  from `UnivFibreGeomIrred` alone.

**What it teaches.** The universal curve is a smooth proper family over `U` whose fibre at each point is that point's curve,
points and all. That is exactly what the port's Tag 0GKD takes, and the port's 0GKD and 0DV5 modules are compiled (round
25k), so `R¹π_*` locally constant and its `π₁`-modules at each level are joins on compiled theorems, and 246's
`lAdicPassage_of_isTopologicalGroup` turns the levels into one `ρ`. The discriminant is the Jacobian's certificate: the
curve is smooth exactly where `Δ` is a unit, which is why `U` is the base.

**Open.** `UnivFibreGeomIrred`; the application of Tag 0GKD and 0DV5 to `E → U` (or to its restriction to the slice
`{(c, c)}`, the curve carrying `jGeneric`), compatibility of the levels, and the Frobenius at a closed point acting on the
stalk as on the fibre's `H¹`.

## 248. The universal curve is geometrically irreducible; its monodromy is one `ℓ`-adic representation, given `H¹` free of rank 2, 2026-12-29

`Vendor/Whole/Dec29/WeilFamily/{UniversalIrred, Monodromy}.lean` (import the port), 29 + 23 declarations, standard
(`univirred_axioms.log`, `monodromy_axioms.log`; no port module recompiled).

**In Lean.**
- **`geometricallyIrreducible_toU`**: `E → U` is geometrically irreducible over every field, characteristic 2 included. The
  affine chart of each fibre is `K[x, y]/(y² − x³ − ax − b)`, a domain because it sits in Mathlib's coordinate ring; `z` is a
  non-zero-divisor on the chart at infinity, so the point at infinity is in the closure of the affine chart.
  `univFibreGeomIrred`; **`towerSum_eq_sum_sym10_H1_univ_irred`**: for `p ≥ 5`, `n ≥ 1`, `towerSum p n` is the sum over the
  `𝔽_{pⁿ}`-points of `U` of the `Sym¹⁰` traces on the port's `H¹` of the fibres of `E → U` itself. No hypothesis.
- The port's Tag 0GKV(a) at every `ℓᵐ` (`isFiniteTypeLocallyConstant_rightDerivedConstantUnit_zmodPow`: the torsion lemma was
  the one place it needed `ℓ` prime); **`isFiniteTypeLocallyConstant_R_toU`**: `R^q π_*(ℤ/ℓⁿ⁺¹)` locally constant of finite type
  on `U`; `connectedSpace_UBase` (every field: `4A³ + 27B²` takes the values 4 and 27); **`monodromyModule`** (Tag 0DV5(3)),
  `stalkIsoFibreCohomology` (the stalk is `H^q` of the geometric fibre, Tag 0DDF), `isOpen_ker_levelRep`;
  **`exists_monodromy_rep`**: given `R1FreeRankTwo`, one continuous `ρ : π₁(U, x̄) → GL₂(ℚ_ℓ)` reducing to the action on
  `R¹π_*(ℤ/ℓⁿ⁺¹)` at every `n`; `monodromy_rep_unique`.

**What it teaches.** Irreducibility of the fibres does not come from smoothness: it holds where smoothness fails, because
the Weierstrass ring is a domain over every field. The monodromy is assembled from the port's compiled theorems at finite
level and 246's `lAdicPassage` above them; the port's own `lisseRepresentation` would have returned the trivial
representation here, since its `higherDirectImageShriek` is zero off a side condition.

**Named.** `R1FreeRankTwo` (`H¹` of an elliptic curve over an algebraically closed field is `(ℤ/ℓⁿ⁺¹)²` compatibly; it forces
`ℓ^{2(n+1)}` elements, so it is not a formality); `MonodromyFrobeniusTrace` (`Tr ρ(Frob_y) = a_{E_y}` at closed points).
After them: `det ρ(Frob_y) = #κ(y)`, `Sym¹⁰ ρ` into `TowerPointSide`, and for `TowerLefschetz` the identification of
`H¹_c` of the `j`-line with `Sym¹⁰` coefficients with `τ`'s pair (Eichler–Shimura–Deligne).

## 249. `τ`'s monodromy is free of rank two exactly when the geometric fibre has genus one, 2026-12-29

`Vendor/Whole/Dec29/WeilFamily/{R1Tower, R1Fibre, R1Rank}.lean` (import the port), 39 declarations, standard
(`r1rank_axioms.log`; no port module rebuilt).

**In Lean.**
- `levelTrivialization_of_tower`, `surjective_of_tower`: equivariant transitions `T`, additive `ι` with `ι ∘ T = ℓ`, and abstract
  `Mₙ ≃ (ℤ/ℓⁿ⁺¹)ʳ` give the compatible bases; `T` is onto by counting.
- `isCurve_geomFibre`; `nonempty_H1_geomFibre_addEquiv`: `H¹(E_x̄, ℤ/N) ≃ (ℤ/N)^{2g}` (the port's `μ_N ≅ ℤ/N`, Kummer, and
  `exists_torsionBy_addEquiv_pi_zmod` with the rank named `2·genus` through `exists_jacobian_dim_eq_genus`).
- `monoH1AddEquiv` (the 0DV5 module's group is `H¹` of the geometric fibre: the chosen and canonical 0DV5(2) equivalences are
  the same definition), **`natCard_monodromyModule`**: `#Mₙ = ℓ^{2g(n+1)}`, no hypothesis; `towerT` (`R¹` of reduction,
  equivariant), `towerI` (`R¹` of `·ℓ`), `towerI_towerT`.
- **`r1FreeRankTwo_iff_genusOne`**: `R1FreeRankTwo ↔ GeomFibreGenusOne`; **`exists_monodromy_rep_of_genusOne`**: the
  trivialization constructed and `ρ : π₁(U, x̄) → GL₂(ℚ_ℓ)` from it.

**What it teaches.** The `ℓ`-adic tower of `H¹` needed no long exact sequence and no compatibility of Kummer in `n`:
functoriality, `ι ∘ T = ℓ`, and the size of each level force the transitions onto. So the rank of `τ`'s monodromy is one
number, the genus of the geometric fibre, and the iff shows the hypothesis is exactly that number (genus 0 or 2 makes
`R1FreeRankTwo` false).

**Open.** `GeomFibreGenusOne`: the base change `E ×_U Spec Ω ≅ Proj Ω[X, Y, Z]/(Y²Z − X³ − aXZ² − bZ³)` (in neither the port nor
Mathlib), then the port's `genus_planeCurve` (Tag 0BYD) at `d = 3`. The port's Weil multisets carry no genus clause, so the
finite-field count does not give it.

## 250. Every fibre of `τ`'s universal curve is the plane cubic, of genus one; `τ`'s `ℓ`-adic monodromy, unconditional, 2026-12-29

`Vendor/Whole/Dec29/WeilFamily/{FibreGenus, FibreGenusOne}.lean` (import the port), 44 declarations, standard
(`fibregenus_axioms.log`; one `maxHeartbeats 800000`, on `compareK_isIso`).

**In Lean.**
- `idealOfClosedSubscheme_spanIdeal`: the ideal of `Proj K[X, Y, Z]/(F)` is `(F)` for every homogeneous `F` (the port's
  plane-cubic proof, which never used irreducibility); `genus_projQuotient_span`: genus `(d − 1)(d − 2)/2` (Tag 0BYD) for it.
- **`isPullback_projMapK`**: `E ×_U Spec K ≅ Proj K[X, Y, Z]/(Y²Z − X³ − aXZ² − bZ³)` over every field `K` over `U`, the Proj base
  change that neither Mathlib nor the port had; an isomorphism chart by chart over `D₊(X), D₊(Y), D₊(Z)`.
- **`genus_fibre`**: every fibre of `E → U` over every field has genus 1, with no hypothesis (the characteristic-2 fibres are
  singular cubics, still of arithmetic genus 1).
- `geomFibreGenusOne`, `r1FreeRankTwo`, `H1_geomFibre_addEquiv` (`H¹(E_x̄, ℤ/N) ≃ (ℤ/N)²`), `natCard_monodromyModule_eq`
  (`#Mₙ = ℓ^{2(n+1)}`), **`exists_monodromy_rep_univ`**: a continuous `ρ : π₁(U, x̄) → GL₂(ℚ_ℓ)` with `ℤ_ℓ` entries reducing to
  the action on `R¹π_*(ℤ/ℓⁿ⁺¹)` at every `n`, from `2 ≠ 0` and `ℓ ≠ 0` in `k` alone.

**What it teaches.** `τ`'s sheaf is now an actual object of the tree: the universal curve over `{4A³ + 27B² ≠ 0}` is a
smooth proper family of genus-one plane cubics, its `R¹` is a rank-2 local system, and its monodromy is one continuous
two-dimensional `ℓ`-adic representation, built from compiled theorems (proper base change, 0GKD, 0GJ7, 0DV5, Kummer, the
Jacobian, Tag 0BYD) and the tree's joins (245–249). `Sym¹⁰ ρ` is the sheaf whose `H¹_c` Deligne's argument is about, and
246's `towerSum_eq_sum_sym10_H1_univ_irred` already writes `τ`'s tower sum as its traces fibre by fibre.

**Open.** `MonodromyFrobeniusTrace` (`Tr ρ(Frob_y) = a_{E_y}`, and `det ρ(Frob_y) = #κ(y)`), the global Lefschetz step
`towerSum = Σ (−1)^i Tr(Frob | H^i_c(U, Sym¹⁰ ρ))` through the port's `pointSum_eq_alternating`, and `TowerLefschetz` itself: the
identification of `H¹_c` of the `j`-line with `Sym¹⁰` coefficients with `τ`'s pair (Eichler–Shimura–Deligne).

## 251. Frobenius on `τ`'s monodromy is Frobenius on the stalk; the fibre's `H¹` has trace `a_E`, determinant `#κ`, 2026-12-29

`Vendor/Whole/Dec29/WeilFamily/{FrobeniusTrace, FibreFrobeniusTrace, Sym10PointSide}.lean` (import the port), 36
declarations, standard (`frobtrace_axioms.log`; no heartbeat budget).

**In Lean.**
- `trace_eq_of_levels`, `det_eq_of_levels`: a trace or determinant that is `a` mod every `ℓⁿ⁺¹` is `a` in `ℚ_ℓ`.
- **`frobStalkIso_frobenius`**: `ρ(Frob_y)` on the level-`n` monodromy module is the port's stalk map of the Frobenius at `y`
  on `R¹π_*(ℤ/ℓⁿ⁺¹)` (the port's `geometricPointStalkMap_finiteLocallyConstantAbelianStalkIso`); `monodromyFrobeniusTrace_of_stalk`.
- **`fibreFrobenius_trace_det`**: the port's Frobenius on `H¹(E_y, ℚ_ℓ)` of the fibre at every closed point `y` has trace
  `a_{E_y}` and determinant `#κ(y)` (through `weilMultisets_rationalFrobenius`, the construction inside `weil_conjectures`,
  and 245's `weil_H1_eq_curveRoots`).
- `trace_pow_fin_two` (`Tr Mᵐ = s_m(Tr M, det M)`), `sym10Char`, `pointSum_eq_sym10PointSum`, `towerSum_eq_pointSum_sym10`:
  with the traces, `τ`'s tower sum is TauTrace's `pointSum` for any `ρ` with character `h₁₀(Tr σ, det σ)`.

**What it teaches.** On both sides the arithmetic is proved: Frobenius on the monodromy is Frobenius on the stalk, and
Frobenius on the fibre's `H¹` has trace `a_E` and determinant `q`. What separates them is one fact, proper base change at
`y` commuting with Frobenius: the stalk of `R¹π_*` at `ȳ` is `H¹` of the fibre as a Frobenius module.

**Named.** `StalkFibreH1` and `StalkFibreH1Det` (that one fact, with the comparison of level traces and the `ℓ`-adic trace);
`TowerPointOrbits` (regrouping `(A, B) ∈ 𝔽_{p^N}²` by closed points of `U`, a point count; the port's
`finsum_fieldValuedPoints_eq_sum`); a `Sym¹⁰` representation as a monoid hom (none in the tree).

**Same day, `TowerOrbits.lean`** (10 declarations, standard, `towerorbits_axioms.log`): **`towerPointOrbits`** proves the
regrouping for `p ≥ 5`, `N ≥ 1`, its one arithmetic input new here, `traceOfFrobenius_map_of_card` (after a degree-`m` base
change the trace is `s_m(a, q)`); `towerSum_eq_pointSum_sym10_orbits` drops it from the hypotheses. Kernel check at `p = 5`:
the `N = 2` sum `1,783,856,376 = 256,725,916 + 1,527,130,460`, degree-1 points with `s₂` and 290 degree-2 orbits with weight 2.

## 252. The trace route for `τ`, down to one compatibility: proper base change with Frobenius, degree one, 2026-12-29

`Vendor/Whole/Dec29/WeilFamily/{TowerOrbits, StalkBaseChange}.lean` (import the port), 10 + 29 declarations, standard
(`towerorbits_axioms.log`, `stalkbasechange_axioms.log`).

**In Lean.**
- **`picardTorsionTrace_geometricFrobeniusBaseChange`**: for every smooth proper geometrically irreducible curve over `𝔽_q`,
  `Tr(π̄^* | Pic(X_k̄)[ℓⁿ]) = 1 + q − #X(𝔽_q)` in `ℤ/ℓⁿ`, and `1 + q² − #X(𝔽_{q²})` for its square (the port's `weilTraceInput`, with
  `natCard_fixedSections_geometricFrobeniusBaseChange`: fixed points of `π̄` are the rational points).
- `zmodTrace_eq_of_ext`, `zmodTrace_sq_eq_of_ext`: on `H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)` the Frobenius has trace `a_{E_y}` and its square
  `a² − 2q` at every level.
- **`exists_monodromy_rep_frobenius_of_stalkLevelExt`**: given `StalkLevelExt`, `τ`'s `ρ` has `Tr ρ(Frob_y) = a_{E_y}` and
  `det ρ(Frob_y) = #κ(y)` at every closed point (`2 det = Tr² − Tr(F²)`, solved in `ℚ_ℓ`, so `ℓ = 2` is included).
- `towerPointOrbits` (251 addendum) and `towerSum_eq_pointSum_sym10_orbits`: with those traces, `τ`'s tower sum is the point
  side of the port's trace formula for `Sym¹⁰ ρ`.

**What it teaches.** Every arithmetic input of the trace route is now a theorem: the point counts, Weil's formula at
finite level, `H⁰` and `H²`, the regrouping by closed points, the determinant. What is left is one compatibility of the étale
formalism: the stalk of `R¹π_*` at `ȳ` is `H¹` of the fibre as a Frobenius module. The port proves the Galois-equivariance
of its stalk comparison in degree 0 only and records that degree `j > 0` needs a composition law it does not have.

**Named.** `StalkLevelExt` (one point, one level, degree one: Tag 0DDF natural in the geometric point). After it, for
`TowerLefschetz`: the alternating trace on `H^*_c(U, Sym¹⁰ ρ)` identified with `τ`'s pair (Eichler–Shimura–Deligne).

**Same day, degree one from degree zero** (`DimensionShift`, `DegreeOne`, `StalkLevelWiring`, `StalkLevelExtProof`, 44
declarations, standard, `stalklevelext_axioms.log`): for any `f`, geometric point and Frobenius-type endomorphism, a natural,
bijective, equivariant degree-zero comparison `(f_*G)_s̄ → H⁰(fibre, G)` gives the degree-one one (`exists_stalk_r1_injective`:
embed `ℤ/N` in an injective, `R¹f_*I = 0`, the port's δ-functor and restriction-commutes-with-`δ`, then counting both sides at
`ℓ^{2(n+1)}`). **`stalkLevelExt_of_degreeZeroFrobenius`**, `exists_monodromy_rep_frobenius_of_degreeZero`,
`towerSum_eq_pointSum_sym10_of_degreeZero`. Named: `DegreeZeroFrobenius` (Tags 0A3T and 03ST in degree zero for `toU_*` at
`ȳ`; the port has them for sheaves of sets and germwise).

## 253. Alpöge and Sussman's cube constant, read: an extensive slack of at least `log 2 + 2` per coarse block, so `K n⁴ < 1/1280` is out of reach of their proof, 2026-12-29

Tom: "Read their constant. Read Alpöge–Sussman's pressure_at_mirrors for C and its n⁴ growth, no Lean yet". No Lean. Read at `ethanwsussman/QFT@d4fb857`, `YM4_general_v1/Solution`: `Ultraviolet/RectangularTori/UVCube.lean` (`CubeBound`, `cube_of_gain`, `pressure_at_mirrors`), `Renormalization/ScaleBounds/PhysicalRatio.lean` (`ratio_of_gain`, `price_at_radius`), `Response/ResponseStop.lean` (`mass_upper`, `power`, `partition_power`, `vacuumGain`, `compare_trivial`), `Response/Flux/Anchor.lean` (`stage_upper_of_jump`, `stage_upper`), `Polymers/Contours/LabelDataOfAStep.lean` (`E_ge : 1 ≤ p.E`).

**The constant.** `cube_of_gain` proves `CubeBound` with `C = E + H`, `E = 2B + (log 2 + 2 p.E)`, `B = 2 · 5!/(rt/2¹⁰)⁵`, `H` from `stage_upper`; the bound is `log Z(nℓ)·m⁴/n⁴ − log Z(mℓ) ≤ (E + H(log x + 1))·m⁴ ≤ C(1 + log x)·m⁴`, `x` the running inverse coupling at the level. Its three parts, per coarse block:
- `2B/n⁵`: the physical comparison. `vacuumGain` (the log-ratio per site of a blocked density to the finer one, at the trivial connection) differs between the periods `n` and `m` by at most `B/n⁵` per level (`vacuumGain_le`, from `ThermalComparison`: thermal densities differ by `e^(−rt·n/2¹⁰)`), and the levels add to `2B/n⁵` (`compare_trivial`). `cube_of_gain` then throws the decay away (`div_le_self`, `B/n⁵ ≤ B`).
- `log 2 + 2 p.E`, with `p.E ≥ 1`: `mass_upper`, the integral of the last stage's density over the fields at most its value at the trivial connection times `e^((log 2 + 2E) n⁴)`.
- `H(log x + 1)`: `stage_upper`, the value at the trivial connection at most `e^(K(log x + 1) n⁴)` times the integral (`kernel_power_bound`, `wilson_partition_lower`).

**Why it grows like `n⁴`.** `partition_power` puts these together: one side of the comparison is bounded above by `mass_upper`, the other below by `stage_upper`. The fluctuation integral of the last stage is replaced by its value at the trivial connection with a fixed loss per block on each side, so the losses do not cancel between the two tori and come out extensive, `(log 2 + 2E + H(log x + 1))·m⁴`. Only the trivial-connection part, `vacuumGain`, is compared on the two tori, and it decays.

**Against the threshold.** For the two-cube defect, `cubeDefect(ℓn) ≤ 16 (2B/n⁵ + log 2 + 2E + H(log x + 1)) n⁴`. With `E ≥ 1` and `n ≥ 2` the fluctuation part alone is at least `16 · (log 2 + 2) · 16 ≈ 690`, against `1/80`; their `K n⁴` is at least `(log 2 + 2) n⁴ ≥ 43` against `1/1280`, four to five orders of magnitude above. So **`K n⁴ < 1/1280` cannot come from their constant as proved**, at any coupling. The decaying part alone would do: `16 · 2B/n = 32B/n < 1/80` once `n > 2560 B` (`B ≈ 2.7·10¹⁷/rt⁵`), a fixed `n`, independent of `β`, so a box of fixed physical size.

**What is needed instead, located.** The same comparison for the fluctuation integral of the last stage. That is the per-block fluctuation free energy of the blocked theory on the coarse torus of side `n`, at the passage coupling, equal on the two tori up to `o(n⁻⁴)` per block. At the passage the running inverse coupling is still above their floor, weak coupling, so this is the finite-size correction of the blocked theory at that coupling: its own gap, the tree's "theory at `bar`" (`RH.OwnTorus.gap_from_bottom`, `ε₀ ≤ C e^(−ΔP)`, LIVE_PROOF link 5). Their renormalisation group carries the short-distance half; it moves the open input to the blocked theory and leaves it there.

**For the light layer.** `RH.YMLight.ym_mass_gap_su3` stays as stated, but its `hsmall` is not met by their proof's constant. The input to aim at is the fluctuation comparison at the passage, with `vacuumGain`'s decay kept.

## 254. The YM input restated: the last stage's fluctuation part settling faster than `n⁻⁴`, with the vacuum part's `n⁻⁵` kept, 2026-12-29

Tom: "Fluctuation input. Restate hsmall as the last-stage fluctuation comparison, keeping vacuumGain's n⁻⁵ decay".
Lean: `Vendor/Whole/Dec29/YMLight/Fluctuation.lean`, `RH.YMLight`, 6 theorems with `#print axioms`, standard (`Axioms.lean`, 11 lines); 7 s.

From join 253: their constant's only decaying part is `2B/n⁵` (`vacuumGain`, `compare_trivial`); the fluctuation integral of the last stage is bounded from both sides with fixed losses per block.

- `CoarseSide q n₀ n₁ n` (their block-torus sides), **`Split N β ℓ vac fluct`** (`log Z(nℓ) = vac n + fluct n`; in their proof `vac` is `log` of the last stage's density at the trivial connection, `fluct` the log of its integral over that), **`VacuumDecay B vac`** (theirs, `compare_trivial` with the decay kept: `vac n/n⁴ − vac m/m⁴ ≤ 2B/n⁵`), **`FluctuationDecay ε fluct`** (open: `fluct n/n⁴ − fluct m/m⁴ ≤ ε n`), **`PassageSplit`** (along the family: a block of physical length `≤ λ` with both).
- **`cubeDefect_le_of_split`**: `cubeDefect(ℓn) ≤ 32B/n + 16 n⁴ ε n`.
- **`exists_coarse_side`**: if `n⁴ ε n → 0`, one coarse side `n ≥ 2`, depending on `B` and `ε` only, has `32B/n + 16 n⁴ ε n ≤ 1/160`.
- **`physicalBox_of_split`**: a box of side `ℓn`, physical size `≤ λn`, defect `≤ 1/160` on the family (with `boxDefect_le_cubeDefect`).
- **`chainOpen₃_of_fluctuation`**, **`ym_mass_gap_su3_of_fluctuation`** (with Tom's door), **`physical_gap_of_fluctuation`** (every `SU(N)`).

**What it teaches.** With the vacuum decay kept, nothing about the size of a constant is asked. A decay is asked: the fluctuation free energy per block settling faster than `n⁻⁴` between two tori. `e^{−cn}`, the finite-size correction of a theory with a gap, is far inside that. At the passage the running coupling is still weak, so the input is the blocked theory's own gap there, the tree's theory at `bar`.

**Triviality.** `cubeDefect_le_of_split` is algebra on the split, `exists_coarse_side` a limit along the multiples of `q`, the rest the chain. `Split` and `VacuumDecay` are their construction read on our `boxZ` (named, not built); `FluctuationDecay` is open.

## 255. The descent chain from the passage: at most `4P + 8 log P + 118` Migdal–Kadanoff steps to the flat end, for SU(2), 2026-12-29

Tom: "Descent chain. Reduce it to ≤ 4P+8 log P+36 Migdal–Kadanoff steps from P to the proved strong-coupling gap".
Lean: `Vendor/Whole/Dec29/YMLight/Descent.lean`, `RH.YMLight`, 7 theorems with `#print axioms`, standard (`AxiomsDescent.lean`); 11,463 jobs, 10 s.

**Used by name.** `RH.CurvatureBite.peak_step_sharp` (any weight: `Peak K → Peak (fall K)` under `mkStep`), `fall_drop` (the clock `4K + 8 log K` falls by one), `fall_pos`, `clock_mono`; `RH.SameTable.chain` (any weight: `Purer` at `n` steps gives `defB ω (2ⁿ·2) ≤ defB (mkIter n ω) 2`), `defB_le_of_near` (the flat end); `RH.WeakCoupling.peak_osc`, `mkIter_succ`.

- **`near_of_peak`**: `Peak K ω → Near (Kπ²) ω`.
- **`descentSteps_le`**: `descentSteps P = ⌈clock P + 117⌉ ≤ 4P + 8 log P + 118`; **`clock_flat`**: `clock 2⁻²¹ > −117`.
- **`descent_flat`**: from any weight with `Peak P`, `P ≥ 1`, after `descentSteps P` steps, `defB ≤ 1536 · 2⁻²¹ π² ≤ 1/100` on the box `2`.
- `PassageDescent P λ T`: a block `ℓ` of physical length `≤ λ`, a weight `ω` with `Peak P`, the junction `boxDefect 2 β (ℓs) ≤ defB ω s` at `s = 2^{descentSteps P}·2`, and `Purer` at each step.
- **`boxDefect_le_of_descent`**, **`physicalBox_of_descent`** (a box of side `ℓ·2^{n+1}`, physical size `≤ λ·2^{n+1}`, defect `≤ 1/100`), **`physical_gap_of_descent`** (SU(2), a gap in physical units).

**Why 118 and not 36.** CurvatureBite's `steps_sharp` counts to `K ≤ 1/75`, where the weight's own theory has its gap (`Entered`). SameTable's box test needs the weight within `e₀`-type distance of constant, `K ≲ 2⁻²¹`; below `K = 1/75` each step keeps `7/8` of `K`, so the tail costs about 82 more steps.

**What it teaches.** From the passage the descent is finite with a length set by `P` alone, so the box is a fixed number of passage blocks: a physical statement. From the bare coupling the same count grows like `4β`, and `4 log 2 = 2.77` exceeds asymptotic freedom's `2.69` per unit of `β`, so the box grows in physical units (ym_gap's `MixCount`, `44 log 2/(3π²) = 1.030`). The passage, Alpöge and Sussman's renormalisation group, is what removes the 3% loss.

**Triviality, and what is open.** The count and the flat end are proved; the rest is SameTable's chain. Open: the junction (their blocked theory at the passage against a plaquette weight with curvature `P`) and `Purer` at each of the `descentSteps P` steps (ym_gap's `CompressionAt` for these weights; `BondMoving.D_sandwich_sharp`: two-sided bond moving cannot give it). SU(3) has no Migdal–Kadanoff machinery in the tree.

## 256. The junction: the blocked theory at the passage against a plaquette weight of curvature `P`. With Wilson's own weight at `P` it is a compression, and the confinement sits at one coupling, 2026-12-29

Tom: "The junction. Compare their blocked theory at the passage with a plaquette weight of curvature P".
Lean: `Vendor/Whole/Dec29/YMLight/Junction.lean`, `RH.YMLight`, 13 theorems with `#print axioms`, standard (`AxiomsJunction.lean`); 11,464 jobs, 11 s.

**Used by name.** `RH.SameTable.ratio_identity`, `one_sub_defB_pos`, `boxW_pos`, `boxW_wilson`, `defB_wilson`, `Purer`; `RH.WeakCoupling.peak_wilson` (Wilson's weight at `P` has curvature bound `P`); `RH.OneBox.box_boxZ` (reflection positivity, so `P_β ≥ 0`), `siteZ_pos`, `uniformGap_of_smallBox`; `RH.YMLight.descent_flat`, `boxDefect_le_of_descent` (join 255); `far_of_physicalBox`, `gap_of_far`.

- `relF β ℓ ω T S`: the free energy of Wilson's theory at bare `β` on `ℓT × (ℓS)³` minus that of the weight `ω` on `T × S³`, the lattice blocked by `ℓ`.
- **`junction_identity`**: `1 − P_β(ℓs) = e^{F(2s) − 2F(s)} (1 − defB ω s)`, `F(T) = relF β ℓ ω T (2s)`. **`junction_iff`**: the junction of `PassageDescent` holds exactly when `2F(s) ≤ F(2s)`, the free energy of the true theory over `ω` superadditive in the period.
- **`junction_of_perSite`**: if `F` is `c` times the volume on both boxes, `P_β(ℓs) = defB ω s`. A free energy per site cancels.
- **`boxDefect_le_of_slack`**: `F(2s) − 2F(s) ≥ −η` and `defB ω s ≤ D` give `P_β(ℓs) ≤ D + η`.
- **`slack_of_sandwich`**: `F(s) ≤ c₊·vol` and `c₋·vol ≤ F(2s)` give only `F(2s) − 2F(s) ≥ −16(c₊ − c₋)s⁴`, the big box's volume times the gap between the per-site constants. ym_gap's `BondMoving.D_sandwich_sharp` shows the bound is sharp.
- **`relF_wilson`**, **`junction_wilson_iff`**, **`compression_of_slack`**: with `ω` Wilson's weight at `P`, `F(T) = log Z_β(ℓT, (2ℓs)³) − log Z_P(T, (2s)³)` and the junction is the compression `P_β(ℓs) ≤ P_P(s) + η`. ym_gap's `CompressionDoor.CompressionAt` is this with `ℓ = 2`.
- `WilsonDescent P`: SameTable's `Purer` at the `descentSteps P` steps from Wilson's weight at `P`. **`box_at_passage`**: `P_P(2^{descentSteps P}·2) ≤ 1/100`. **`uniformGap_at_passage`**: `UniformGap 2 P`, the 4D lattice's uniform gap at that one coupling.
- `PassageCompression P λ η T`: along the family, a block `ℓ` with `a ℓ ≤ λ` and `P_β(ℓs) ≤ P_P(s) + η`. **`physicalBox_of_compression`**, **`physical_gap_of_compression`**: with `η ≤ 1/500`, a box of physical size `≤ λ 2^{descentSteps P + 1}` and defect `≤ 1/100 + η < 1/80`, and for SU(2) a gap in physical units.

**Their blocked theory in `F`.** Their blocking is exact (`cube_level`), so `log Z_β` on the blocked box is `log ∫` of their density at the passage. `ColdExpansion.form` writes that density on cold fields as `D(1)·exp(−x S_t + Σ_y f̃_y)`, with `x ≈ P` the running coupling and `S_t` the minimal action. Against Wilson's theory at `P` this makes `F` the vacuum part `log D(1)` plus `log ⟨e^R⟩_P`, where `R = −P(S_t − S_0) + Σ_y f̃_y` is local with derivatives `≤ E/weight(diam)`. Hot fields are bounded by `ActionBound`. `ColdExpansion.no_curvature_term` says `R` has no `F²` term at second order: the coupling is all in `x`, and `R` is irrelevant operators. Both pieces have a per-site part, which cancels (`junction_of_perSite`). The junction asks about their own-period part. Their bounds on `D` are pointwise, and pointwise bounds integrate to per-site sandwiches, which leave `16(c₊ − c₋)s⁴` (`slack_of_sandwich`) on a box with `s ≥ 2^{120}`. This is join 253's extensive slack, now at the junction.

**Why the weight has to be matched.** `Peak P` is an upper bound on curvature, so the constant weight qualifies, and its `defB` is `0`; the junction with it would ask `P_β(ℓs) ≤ 0`. Migdal–Kadanoff's own weight `mkIter k (wilson β)` satisfies the junction at `ℓ = 2^k` through `chain`. But it reaches curvature `P` only after `k ≈ 4(β − P)` steps, and `a 2^k` grows (`MixCount`). Wilson's weight at the passage coupling is the one whose block `ℓ` is the passage scale.

**What it teaches.** With the matched weight the hypothesis splits cleanly. Everything that depends on `β` is one compression from bare `β` to the passage coupling `P` by the passage block. Everything after is at the single coupling `P`: finitely many `Purer` inequalities, at most `4P + 8 log P + 118`, between explicit integrals, with no family and no limit. They give the 4D lattice's gap at `P` (`uniformGap_at_passage`). The compression is matching between two scales and is blind to the group, while the confinement is the one-coupling statement. The tests:
1. `U(1)` lives in `WilsonDescent`: two free photon theories share the coupling-free Casimir term, but at weak coupling there is no gap, so some step fails.
2. The compression improves along `L = e^{cβ}`, since `ℓ` is the passage scale.
3. Many flavours give no passage.
4. A first-order line between bare `β` and `P` puts two vacua in `F`, whose own-period part is then `≈ log 2`, and the compression fails.

**Triviality, and what is open.** `junction_identity`, `junction_iff`, `junction_of_perSite`, `boxDefect_le_of_slack` and `slack_of_sandwich` are algebra on `log Z`. They say what the junction is, and that a per-site bound cannot reach it. `box_at_passage` and `uniformGap_at_passage` are join 255's descent read at Wilson's weight. This is SameTable's `uniformGap_of_purer` with the entry explicit, `descent_flat` in place of `exists_entry`. Open: `WilsonDescent P` (one coupling) and `PassageCompression` (the matching, along the family). SU(3) has no Migdal–Kadanoff machinery in the tree.

## 257. From `l` to `2l` at one length: the doubling of the twisted torus stated, with the flux put back and light tested first, 2026-12-29

Tom: "Step from l to 2l. State the doubling with the flux put back, and test it against light first", and on the gap of §244: "but I don't think that is the correct picture for the glueballs".
Lean: `Vendor/Whole/Dec29/TwistedTorus/{Waves, Doubling}.lean`, `RH.TwistedTorus`, `#print axioms` on the main theorems, standard, no `sorry`; `lake build` of both, 28,010 jobs. Not checked by a second reader.

**Used by name.** §244's `sector_limit`, `det_purity`, `sector_top`, `Box2.scales`; `RH.OneBox.box_boxZ`, `uniformGap_of_box`; `RH.ToricCode.sigZ_congr`; `RH.YmChainJoins.PhysicalBox`, `gap_of_physicalBox`.

**The step.** `Pass β l a`: the box of the slice `a × l × l`, one unit of flux through `l × l`, passes the criterion at the periods `a` and `2a`, on the states with no electric flux along `a`. `Step β a l`: `Pass β l a → Pass β (2l) a`. The length `a` stays while `l` doubles: at one coupling the lattice unit is one length, so this is a mass fixed in physical units. Each side has one unit of flux; four boxes `l` side by side have four, which are none (`four_units`), so the unit is put back by hand. The sector with flux along `a` is not asked: its lowest state is a line of length `a`, not the vacuum.

**The test against light, first.**
- `Am_wave`: at `β = ∞` the slowest coloured wave makes half a turn round the small torus, `2 − 2cos(π/l)`, so §244's gap closes like `π/l`.
- **`one_wave`**, `wave_flip`: every colour changes sign under a flip of the centre round one side of the small torus. So one wave carries flux round it: it is a line that winds, not a glueball. `two_waves`: two waves carry none exactly when the colours are equal. Tom's objection is right: the lightest state behind §244 is not a glueball.
- **`coloured_light`**: the purity of the free coloured waves is at most `tanh(πa/2l)²`; on `l ≥ 2a` at most `5/8`. **`light_fails`**: so `SU(2)` fails on `l ≥ 2a` at large `β`, for each fixed `a`. **`step_breaks`**: for each fixed `a = 2ʲ` some step fails at large `β`. **`length_grows`**: a length `a(β)` that serves tends to infinity.
- `light_zero`: light the flux does not turn has a constant wave of energy zero. **`light_price`**: for light a unit of flux costs the factor `e^{−π²β}` on the box `m × (2m)³`, the same at every size `m`.

**What the step gives.** `start` (proved): from one `β₀` on, the torus of one link passes at every `a = 2ʲ`, `j ≥ 4`. **`gap_of_doubling`**: with the steps from `l = 1` to `l = 2a`, every slice `b × 2ⁱ × 2ⁱ`, `b ≥ 2a`, has the ratio `e^{−(log 2)/a}`, one mass for every `l`; and if the unit of flux costs at most `1/400` on the last box (`price`), then `boxDefect 2 β a ≤ 23/2000` and `UniformGap 2 β`. **`gap_of_doublingStep`**: with `ε(β) a(β)` bounded, a gap in the units of the continuum, through `PhysicalBox`.

**What is open.** `DoublingStep ε`: at every large `β` a length `a = 2ʲ`, bounded in physical units, at which the `j + 1` steps hold and the last unit costs at most `1/400`. **`first_steps`** (proved): any fixed number of steps, from `l = 1` to `l = 2ⁿ`, holds from one `β₀(n)` on, at every long enough length, also at one that grows. So the open steps are those near the end, where `l` is of the size of `a(β)` and grows with `β`.

**Triviality.** `Step` is not vacuous (`start`) and is false at a fixed length (`step_breaks`). If the length may change with `l` there is nothing to prove (`box_passes`). `DoublingStep` is not weaker than `PhysicalBox`: the way out uses only the last box; the steps are a way to it from a box that is proved. `coloured_light` is a bound on a product of `tanh²`; `light_flux` is a sum by parts.

**What it teaches.** Two numbers tell the theory from light. The length: light, coloured or not, needs `a` to double with `l`. The price of the flux: for light it is the same at every size. Any proof of the step has to read how `a(β)` grows with `β`; an argument that works at a fixed `a` proves something false.

## 258. `τ`'s tower identity in weights 4 and 6 at every prime power; `TowerLefschetz` reduced to the classical theorems, 2026-12-29

Tom: "one on weight-12 Eichler–Shimura from FLT's weight-2 version". `Vendor/Whole/Dec29/WeilES/{EisensteinWeights,
FourthMoment, TowerOne, EichlerShimura12, DeuringSelberg}.lean` (`RH.WeilES`, 93 declarations, standard, `weiles_axioms.log`;
no port import, in `Vendor.lean`).

**What was there.** FLT's `eichlerShimura_special_fibre_geom_level_unconditional` (weight 2). Read whole, it holds by
construction: `heckeFibreGeomLevelUnconditional` is defined as `F + V` with `V` ℓ times a left inverse of `F`, so `F∘F − T∘F + ℓ =
0` is `rw` and `abel`. Its content is elsewhere and is proved: Kronecker's congruence
(`RH.KroneckerVanishing.modularCurve_kroneckerCongruence`, §2, discharged in `KroneckerDoors` and `KroneckerFill`) and
Eichler–Shimura on `J₀` (FLT's `ModularCurve_frobeniusQuadratic_JZero`, proved in `Vendor/FLT/P2M/Sol`), with Deuring's
correspondence both ways and Čerednik–Drinfeld (§1). What the tree lacks is weight 12 and Deuring's count by trace. `RH.LefschetzTau`'s
`lefschetz_tau`, `deuring_count`, `eichler_selberg_tau` and `RH.RankinPower.exact_balance`: kernel checks at `p ≤ 19` only.

**In Lean.**
- `towerSumK p n k` (the `Sym^k` Lefschetz sum; `k = 10` is `towerSum`); **`towerSumK_odd`** (0), **`towerSumK_two`** and
  **`towerSumK_four`** (`−(pⁿ − 1)`), at every prime power with `p ≥ 5`: monic cubics and the shift `x ↦ x + s`, three distinct points
  uniform, four distinct points `−q` by Lagrange interpolation and the tree's `jacobsthal`, so `Σ S⁴ = q(q − 1)(2q² − 3)`
  (`sum_charSum_four`). `exact_balance` for `k = 1, …, 5, 7, 9, 11` now holds at every prime.
- `towerSumK_one_eq_lefschetzSum` (Euler's criterion), **`towerSum_one_small`**: `TowerLefschetz` at `n = 1` for `5 ≤ p ≤ 19`.
- `congruence_relation_formal`; `EichlerShimura12` (on a 2×2 Frobenius module: `T = F + V`, `VF = p¹¹`, `T = τ(p)`, `det F = p¹¹`),
  `LefschetzH1`, **`towerLefschetz_of_eichlerShimura12`**, `eichlerShimura12_companion` (the module statement holds with no
  point count, so it is not `TowerLefschetz` restated), `towerLefschetz_iff_eichlerShimura12`; `TowerShape`,
  `towerLefschetz_iff_shape_and_one`, `towerLefschetz_of_shape_small`.
- `DeuringCount`, `EichlerSelberg12` (standard form), **`towerOne_of_deuring_eichlerSelberg`** (every prime), both inputs
  discharged at `p ≤ 19` from the kernel checks.

**What it teaches.** The `−1` in `TowerLefschetz` is the Eisenstein class, and in weights 4 and 6, where there are no cusp
forms, it is the whole answer at every `q`: it comes out of counting points on fibre products, and in weight 6 the one term
that does not factor, four distinct points, is exactly `−q`. `τ` enters where the counting stops factoring (`k = 6, 8` need
five and six points, which do not factor; `k = 10` carries `Δ`).

**Open.** For every `p ≥ 5`: `EichlerShimura12 ∧ LefschetzH1` (route A; `LefschetzH1` is the port side, 252's trace route) or
`TowerShape ∧ DeuringCount ∧ EichlerSelberg12` (route B). `k = 6, 8` at every `q`.

## 259. Drums and walls: of the 144 pair patterns, 36 are pinned at the walls, and 7 of those are standing waves, 2026-12-29

**Speculative, exploratory** (Tom 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"): the theorems are proved; their reading as α, light, a share of the coupling or a force is a guess, not a result.

Tom: "or windows drums walls to transmit"; "Prove the 36". `Vendor/Whole/Dec29/DrumWalls/DrumWalls.lean`, `RH.DrumWalls`, 39 theorems in `Axioms.lean`, standard, built under memguard. Shown on the jitterbug page (unfold.html), panel 7, computed in the browser from the same definitions.

**What was there.** `contacts`, `Move`, `move`, `sgn`, `ring48`, `ringing_seven` (`144 − 7 = 137` by the character formula, not proved to count patterns), `signed_never_straight` (`RH.TwelveRound`); `norm_eleven_ncard`, `vertex_contact` (`RH.SeedShell`); the harmonic count in `RH.OneUnit` noting that the two- and three-fold types `E_u`, `T₁g` vanish at the contacts too (35, outside Lean).

**In Lean.**
- The moves' own product `mul`, `inv`, `act_mul`, `reindex`; the ten characters `chi` (fast sign `psign`, `ps_eq` to the tree's `sgn`); the finite checks `conv` (`χ * χ = (48/d) χ`), `traces`, `columns`, `pinned_fibres`, `reach_fibres`, `signs`, by `decide`.
- `P_sq`: the part of a kind is a projection up to `48/d`; `trace_R`, `fixed_pairs`, `trace_P`; **`finrank_kind`**, **`finrank_kinds`** (`5, 3, 2, 2, 16, 8, 27, 21, 30, 30`); **`parts_sum`**.
- **`pinned`**, **`pinned_kinds`**, **`thirty_six`**; `reach`, **`reach_kinds`**.
- **`standing_iff`**, **`seven_standing`** (7 standing, 29 carried by the moves, 5 standing without a sign that reach the wall); **`not_standing`**: no pattern of a kind of two or three directions is a standing wave of any sign (`cross`: `ε * χ = 0`, `P_cross`); `wired` (the one-fold dimensions are `ring48 / 48`, from `ringing_seven`); `frobenius_pairs`.

**What it teaches.** On the pairs, as for the harmonics, a node at every wall does not pick out seven: it holds for 36 dimensions. Seven is what is pinned and standing: patterns that every move of the cell sends to plus or minus themselves and that are zero going back and going straight through. The other 29 pinned dimensions are moved into each other by the cell's moves, so their nodes do not stay put. This sharpens the input left in `RH.OneUnit`: the claim needed is that a standing wave with nodes at the walls carries no share, not that every pinned pattern does.

**Triviality, and what it does not say.** The finite checks are kernel `decide` over 48 moves and 144 pairs; the content proved by hand is that they mean what is said (projections, ranks by trace, completeness, vanishing at the walls for every pattern of a kind, standing waves). That the ten characters are the irreducible ones is not used. **Not here:** why a standing wave with nodes at the walls carries no share of the coupling; the measured 137.036.

## 260. Why nodes block: a pattern pinned at the walls hands nothing to the neighbours, and that blocks 36, not 7, 2026-12-29

**Speculative, exploratory** (Tom 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"): the theorems are proved; their reading as α, light, a share of the coupling or a force is a guess, not a result.

Tom: "Why nodes block. Prove from the tree that a standing wave pinned at the walls carries no share of the coupling". `Vendor/Whole/Dec29/DrumWalls/NodesBlock.lean`, `RH.DrumWalls`, 11 theorems (50 with 259's in `Axioms.lean`), standard, built under memguard. On unfold.html, panel 7.

**What was there.** 259 (`pinned_fibres`, `seven_standing`, `reach_kinds`, `standing_iff`); Tom's rule that the coupling is the exchange between neighbours (`RH.ExchangeCoupling`, 2026-12-13); the note `intake/raw/thesis_rh/KISSING_PAIR_ROTATION_PROJECTION_2026-09-12.md` (averaging over the 24 rotations has rank 7, complement 137; outside Lean). The tree had no definition of a pattern's share.

**In Lean.**
- `Symmetric ℓ`: a linear rule from patterns to the twelve windows with `ℓ (R g F) c = ℓ F (g c)`; `wall`, `wall_symmetric`.
- **`nodes_block`**: every symmetric rule reads zero on the pinned kinds. **`standing_blocked`**: the seven standing waves pinned at the walls carry no share. **`nodes_count`**: only the pinned kinds are blocked; 36 against 108.
- `centre`, `det_total`, `one_or_neg`; **`turns_fix_seven`**: fixed by every rotation ⟺ in the trivial kind plus the handed kind; **`turns_fix_dim`**: 7; `turns_fix_reach`: 5 of them reach the wall.

**What it teaches.** The order is proved, and it proves too much: nodes block every pinned pattern, standing or not, so nodes give 108 windows, not 137. The 137 of `144 − 7` cannot be "the patterns not blocked by nodes". The symmetry seven that gives 137 is the patterns the cube's turns leave in place, which, if light is the turning (the shear), take no part in it; five of them reach the walls. So `ringing_seven`'s seven (the signs) and the 2026-09-12 seven (the rotation-fixed) are different subspaces with the same count, and a derivation of 137 has to choose one.

**Triviality, and what it does not say.** `nodes_block` is the general fact that an equivariant map from a kind into the windows vanishes when the kind does not occur among the windows; the finite input is `pinned_fibres`. That the share is what the windows hand on, and that light is the turning, are readings. **Not here:** which seven is physical; the measured 137.036.

## 260. The steps at the passage coupling: below `a = 1/16` Migdal–Kadanoff outruns the true theory and `Purer` fails, so the descent stops at the crossover, 2026-12-29

Tom: "Steps at P. Attack WilsonDescent at one coupling through purer_iff: the heat of each step at most additive in time".
Lean: `Vendor/Whole/Dec29/YMLight/Steps.lean`, `RH.YMLight`, 11 theorems with `#print axioms`, standard (`AxiomsSteps.lean`); 11,465 jobs, 21 s. Corrections in the docstrings of `Descent.lean` and `Junction.lean`.

**Used by name.** `RH.SameTable.chain` (generalised), `Purer`, `purer_iff`, `defB_wilson`; `RH.BoxPurity.PurityStep`, `defW`, `defW_le_of_infl` (ym_gap's purity step and the tree's strong-coupling box bound, influence `τ < 1/14`); `RH.YMLight.WilsonDescent`, `descent_flat`, `PassageCompression` (joins 255, 256); ym_gap's laboratory `scratch_mkflow/RESULTS.md` (near Haar one step is `a ↦ 256a⁴`; `MixCount`'s `4β` against `3.88β`); `ModelRate`'s reading that an unstopped flow outruns the defect after three strong-coupling steps.

**The step at strong coupling.** By `purer_iff`, `Purer ω L₀` is the heat of bond moving at most additive in the period. Equivalently, the true theory of `ω` on the big table is no more impure than the true theory of `mkStep ω` on the small one. For a weight with fundamental coefficient `a`, the true defect to leading order is `6(2L₀)³ a^{4L₀}`: tubes of four plaquettes per unit of time winding once round the period. Under one step `a ↦ 256a⁴`, so the big table falls like `(a⁴)^{2L₀}` and the small one like `((256a⁴)⁴)^{L₀}`.
- **`mk_outruns_iff`**: `(256a⁴)⁴ < (a⁴)²` ⟺ `a < 1/16`, since `(256a⁴)⁴ = (16a)⁸ (a⁴)²`.
- **`not_purer_of_rates`**: if the big table's defect is at least `A (r²)^L` and the small table's at most `B L³ ρ^L`, with `ρ < r²`, then `Purer ω L` fails at every large `L`. **`not_purer_strong`**: the same with the leading tubes, below `a = 1/16`.
- **`not_purityStep_of_rates`**: under the same rates no constant `C` gives ym_gap's `PurityStep ω ω' C n₀`. This is the docstring's `m_c ≤ 2m_f`, made a theorem: below the line Migdal–Kadanoff's coarse mass `4m − log 256` exceeds the true `2m`.
- At the box `L₀ = 2` the leading terms put the threshold at `a ≥ 8^{1/16}/16 = 0.071`.

**The negative.** The flat end `K ≤ 2⁻²¹` of `descent_flat` has `a ≲ 2⁻²³` (Wilson's weight at curvature `K` has `a = I₂(K)/I₁(K) ≈ K/4`), and from `a = 1/16` the flow reaches `10⁻⁶` in two steps. So the last steps of `WilsonDescent P` are below the line, and as stated it is false for every `P`. The same holds for the `Purer` steps of `PassageDescent` (join 255) and of SameTable's `condenses_at_entry` (end `Near e₀`). At leading order it also holds for `MKPurity` (end `Entered`, `a < 1/56`) at about 62% of couplings, those whose flow lands in `[1/56, 1/16)`. This rests on the leading strong-coupling tubes, which the convergent strong-coupling expansion makes dominant at small `a`; it is physics, and Lean has the rates form.

**Above the line the step is consistent.** At weak coupling Migdal–Kadanoff lowers `β` by `1/4` per doubling against asymptotic freedom's `0.2575`. So its blocked weight is the weaker-coupled one, with the smaller mass and the larger defect: `Purer` has the right sign, with a 3% margin. For `1/16 ≤ a ≤ 256^{−1/3}`, `256a⁴ ≥ a²` and the exponents agree with `Purer`.

**The repair.**
- **`chain_to`**: SameTable's chain with any end box `L`.
- **`WilsonStop P j L`**: `Purer` at the first `j` steps, at the boxes `2^{j−1−i} L`, and the stopped weight's box `defB (mkIter j ω) L ≤ 1/100`. **`box_of_stop`** (`P_P(2^j L) ≤ 1/100`), **`uniformGap_of_stop`**, **`stop_of_wilsonDescent`** (the old form is `j = descentSteps P`, `L = 2`).
- **`PassageCompressionAt`**, **`passageCompression_iff`**, **`physicalBox_of_stop`**, **`physical_gap_of_stop`**: with the compression to the box `2^j L`, a gap in physical units for SU(2).

Stop at the first `j` with `a_j < 1/16`. Every step before it starts at `a ≥ 1/16`, and the stopped weight has `1/256 ≤ a_j < 1/16`, influence about `4a_j < 1/4`. The end input is a strong-coupling statement about one fixed weight: its box at a large side is pure. The tree has it for `τ < 1/14` (`defW_le_of_infl`, defect `κ(n + 1)³/s^{n+1}`, a large box beating any prefactor); this asks it up to `1/4`. For Wilson's weight the gap, not the box, is proved up to `β = 2/5`, `a ≈ 0.1` (`uniformGap_two_fifths`).

**What it teaches.** The Migdal–Kadanoff comparison has a window. Above `a = 1/16` the flow is slower than the true theory and the step has the right sign. Below, it collapses doubly exponentially, while a 4D blocking only doubles the mass, so the big table is the more impure. The chain from the passage has to hand over to a strong-coupling bound at the crossover. The flat end, where the tree's crude bound `1536 ε` works, lies past the line. For `U(1)` the weak-coupling flow is marginal, so it never reaches the line and there is no stop.

**Triviality, and what is open.** `chain_to` is SameTable's induction. The rates theorems are a limit, an exponential beating a constant, and `mk_outruns_iff` is arithmetic. The rate hypotheses are the leading tubes, named, not proved. Open: `Purer` above the line, the stopped weight's box at influence up to `1/4`, and the compression.

## 261. The billiard's shears turn the cell: each carries the stage `t` to `1/t`, and at the cuboctahedron they are the cube's 24 turns, fixing seven, 2026-12-29

**Speculative, exploratory** (Tom 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"): the theorems are proved; their reading as α, light, a share of the coupling or a force is a guess, not a result.

Tom: "Prove the shear. Lean: the billiard's two shears turn the contacts as the cube's 24 turns, fixing that seven"; then, while it ran, "you do realize the geometry changes with every cycle it goes up", "no I'm just saying it changes". `Vendor/Whole/Dec29/DrumWalls/ShearTurns.lean`, `RH.DrumWalls`, 45 theorems (95 in the folder's `Axioms.lean`), standard, built under memguard. On unfold.html, panel 7.

**What was there.** `shT`, `shR`, `Am`, `Pm`, `cq` (`RH.DedekindSum`, `RH.GravityLaw.ClassicalLimit`); `cq_floor`, `turns_Pm`, `era_dedekind`, `ghys_dedekind` (233, 235, 236); `stretch`, `moveR`, `stretch_move`, `stretch_stage`, `jitterbug_half_turn` (the jitterbug's mirror is a half-turn, `t · P(1/t)`); 259 and 260. My earlier "the twist is the shear" was a Python run (Tom: "that was a bullshit simulation"); this replaces it.

**In Lean.**
- `red`, `det4`, `Det1`, `face` (the six points of `P¹(ℤ/4)` as the six faces), `img`, `lin`; finite checks `turn_exists`, `turn_mul`, `faithful`; **`turnOf`**, `turnOf_rot`, **`turnOf_mul`**, `turnOf_pow`, `turnOf_one`.
- `qT`, `qR`; **`shears_turn`** (quarter turns about `x` and `y`); `words`; **`onto_turns`**.
- `zero_swap`, **`stretch_flip`** (every move reversing the order of the axes carries `stretch t c` to `t · stretch (1/t)` of the moved contact); **`shear_flips`** (on `Jitterbug.P` too).
- `par`, `era_pair` (`Am a · Am b = shT^a · shR^b`), **`cycle_parity`** (the sign of a cycle's turn is `(−1)^k`, `k` the alternating era sum), **`cycle_stage`**.
- `R_comp`, `fix_pow`, **`shears_fix_seven`**, `shears_fix_dim`, **`cycle_fixes`**.

**What it teaches.** The billiard and the jitterbug are one motion read twice: a shear is a quarter turn of the cube, and a quarter turn is the jitterbug run through its middle, stage `t` to stage `1/t`. Every shear changes the geometry; a cycle returns to its stage exactly when its knotting with the trefoil is even, the parity of the number Dedekind's formula reads off the matrix (Rademacher's function mod 2). Only the cuboctahedron is its own reciprocal, and only there are the shears symmetries of one cell, the 24 turns with their seven fixed patterns.

**Triviality, and what it does not say.** The finite checks are kernel `decide` over the 256 matrices mod 4 and the 48 moves; multiplicativity, the flip and the parity are proved from them. `SL₂(ℤ) → PSL₂(ℤ/4) ≅ S₄` is classical; the face labelling is chosen so that `shT`, `shR` are rotations. **Not here:** "going up" a ladder (the next shell, or `8 → 16 → 24`); which seven is physical; the measured 137.036.

## 262. From `l` to `2l` with a rate: `β₀(l) = K l⁶⁶` with one `K` for every `l`, so the steps hold up to a power of `β`, 2026-12-29

Tom: "Let l grow. Make β₀(l) explicit, so the steps reach an l that grows with β".
Lean: `Vendor/Whole/Dec29/TwistedTorus/{Rate, OneSite, Tree, NearFlat, Expand, Explicit, BoxRate, Growing}.lean`, `RH.TwistedTorus`, 2,529 lines, `#print axioms` on the main theorems, standard, no `sorry`; `lake build` of `Growing`. Not checked by a second reader.

**Used by name.** §244's `laplace`'s pieces (`QForm.integral_univ`, `local_of_deriv`), `integral_sites`, `flip_limit`, `fix_eq`, `bg_zeros`, `no_flat`, `det_purity`, `Z0_limit`; §257's `Pass`, `Step`, `pass_later`, `box_of_pass`, `DoublingStep`.

**Where compactness was, and what replaces it.**
- `laplace_rate`: Laplace's method with two written conditions in place of a limit.
- **`integral_cut`**, `card_free`: a tree of links set to `1` does not change the integral of a gauge invariant function; `3|X| + 1` links are left. This takes out the gauge group exactly, so §244's average over `4|X|` dimensions with moving minima is not needed.
- `holLow`, `holAve`, `holFar`: the only compactness left is on the lattice of one site, the four holonomies. Its constants know nothing of `l`.
- **`near_hub`**, `coercive`, `twice_far`: if every face is open by at most `δ`, a link is within `28m²δ` of its holonomy, by walking to the tree. So `act + gauge ≥ c m⁻⁴ |u − 1|²`, and a second unit of flux costs at least `κ m⁻⁴` on every field, `m` the largest side.
- `FF_expand`: the action to first order with the remainder `34|w − 1|²` and a derivative of norm at most `8`, whatever the box.

**What it gives.** `box_explicit`: for sides at most `m` and `β ≥ K m³³` the twisted box is its limit up to `11ε`. **`pass_growing`**: for `β ≥ K l⁶⁶` the torus `l` passes at every length `2ʲ ≥ 64 l²`; `pass_up_to`: every `l ≤ c β^{1/66}`. **`steps_growing`**: the steps from `l` to `2l` hold that far. **`gap_of_late_steps`**, `doublingStep_of_late`: what is left are the steps with `2l > (β/K)^{1/66}`, and the price of the last unit of flux.

**Triviality.** `first_steps` (§257) already gives some `l(β) → ∞` with no rate, by waiting for each `β₀(n)`. New is the rate and that one `K` serves every `l`. The tree gauge, walking to the tree and Laplace with a rate are textbook; the join is that nothing but one site needs compactness.

**What it is not.** `K` is not evaluated. `66` is what the proof gives. The length at which the last box can pass is expected to grow like `e^{cβ}`, so a power of `β` is far below it: about `(log₂ β)/66` of some `cβ/log 2` steps are proved.

**What it teaches.** Weak coupling at a fixed box is a power of `β` deep and no more: every estimate here is polynomial in `m`, and the expected length is exponential in `β`. To go further the coupling must be allowed to run from one `l` to the next; no sharper constant in this argument reaches it.

## 263. The shears out through the shells: 1, 3, 5 on 12, 42, 92 sites, and the 147 nodes as the 144 pairs and three, 2026-12-29

**Speculative, exploratory** (Tom 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"): the theorems are proved; their reading as α, light, a share of the coupling or a force is a guess, not a result.

Tom: "Up the shells. Follow the shears out through the close packing's shells, 12, 42, 92, and count what each fixes". `Vendor/Whole/Dec29/DrumWalls/ShellShears.lean`, `RH.DrumWalls`, 37 theorems (132 in the folder's `Axioms.lean`), standard, built under memguard. On unfold.html, panel 7, with a table computed in the browser.

**What was there.** `RH.PlaneJoins.inCuboct`, `origin_shells` (1, 13, 55, 147 sites; `147 = 144 + 3`, from the origin document); 259 to 261 (`words`, `shears_turn`, `shears_fix_seven`); `docs/DERIVATION_CHAIN_CLEAN.md` ("147 nodes … 10 forbidden … 137 transmission windows", `147 − (7 + 3) = 144 + 3 − 7 − 3`).

**In Lean.**
- Generic over any finite set the moves act on: `IsAct`, `Ra`, `Pa`, `kindA`, `Pa_sq`, `trace_Pa`, **`finrank_kindA`**, **`fix_iff`** (both shears ⟺ all 24 turns), **`fix_iff_kind`**, `partsA_sum`; points and pairs of a kept set, `ptA`, `prA`, `card_fix_pt`, `card_fix_pr`.
- `ballF`, `shellF` on `inCuboct`; **`shells_count`** (1, 12, 42, 92; 13, 55, 147; the first shell is the contacts); **`shell_move`**.
- **`shells_fixed`** (1, 3, 5; pairs 7, 76, 355), **`balls_fixed`** (2, 5, 10).
- **`nodes_are_pairs`** (for every turn, fixed sites among 147 = fixed contact pairs + 3; the centre keeps 1 site and 0 pairs), `rchi`, `rconv`, `rcolumns`, `rtraces`, **`same_kinds`** (10, 5, 24, 51, 57 against 7, 5, 24, 51, 57), **`moved_137`**.

**What it teaches.** The origin document's 137 windows come out of the shears: 147 is the sites within three steps, 10 the patterns on them that no turn moves, and as motions of the turns the 147 sites are the 144 pairs of contacts plus three still patterns, kind for kind. The `144 − 7` of the pairs and the `147 − 10` of the sites are one 137. It needs the turns alone (with the mirrors the sites keep 9 and the pairs 5), and it does not continue: the shells' pairs keep 7, 76, 355 and the balls 2, 5, 10, so 137 belongs to the first shell's pairs and the three-step ball's sites only.

**Triviality, and what it does not say.** The counts are traces by kernel `decide`; that they count patterns is proved. `nodes_are_pairs` is a finite comparison of fixed points: two permutation representations of the rotation group differing by three trivial ones. The document's split `10 = 7 + 3` (blocked and colour modes) is not this one (`1 + 1 + 3 + 5` by shell). **Not here:** why three steps; the measured 137.036; the ladder `8 → 16 → 24`.

## 260. At ranks 4 and 8 the tower's moments are the moments of `|Γ(1 + it/2)|²` and `|Γ(2 + it/2)|²`, 2026-12-29

Tom: "Now do ranks 4 and 8".
Lean: `Vendor/Whole/Dec29/ThroatNodes/HigherMoments.lean`, `RH.ThroatNodes`, standard axioms (each printed with `#print axioms`).

**Searched before building.** No Fourier transform at ranks 4 or 8 is in the tree (`rg` for `sinh` weights, `sech²` transforms, `Γ(1 + ·)`,
`Γ(2 + ·)`, rank-`n` Plancherel); the tree's Plancherel is rank 1 and `sech_fourier` is rank 2. So ranks 4 and 8 are built from rank 2 (join 242)
with Mathlib's `iteratedDeriv_mul`, `integral_convolution`, `Integrable.integrable_convolution`, `Integrable.ae_convolution_exists`,
`intervalIntegral_tendsto_integral`, `Complex.Gamma_add_one`, `Complex.Gamma_mul_Gamma_one_sub`.

- **Rank 4.** **`norm_Gamma_one_sq`**: `|Γ(1 + it/2)|² = (πt/2)/sinh(πt/2)`. **`integral_sech_conv`**: `∫ sech a · sech(B − a) da = 2B/sinh B`, from
  `sinh B · sech a · sech(B − a) = tanh a + tanh(B − a)` (`sinh_mul_sech_sech`) and `∫_{−R}^{R} = log cosh(B + R) − log cosh(B − R) → 2B`
  (`integral_tanh_add`). **`conv_g2`**: `g₂ ⋆ g₂ = 4π g₄`. **`moment_conv`**: the moments of the convolution are the binomial sums of the moments.
  **`moment_mul`**: Leibniz on the throats, `⟨e₀, Jʲ e₀⟩_{a+b} = ∑ₖ C(j, k) ⟨e₀, Jᵏ e₀⟩_a ⟨e₀, J^{j−k} e₀⟩_b`. **`hurwitz_moments`**:
  `⟨e₀, Jʲ e₀⟩ = (1/π) ∫ tʲ |Γ(1 + it/2)|² dt`.
- **Rank 8.** **`norm_Gamma_two_sq`**: `|Γ(2 + it/2)|² = (1 + t²/4)|Γ(1 + it/2)|²`. `deriv_deriv_thr4`: `(sech²)'' = 4 sech² − 6 sech⁴`, so
  **`octavian_tower`**: `⟨e₀, Jʲ e₀⟩₈ = (2/3)(⟨e₀, Jʲ e₀⟩₄ + ¼ ⟨e₀, J^{j+2} e₀⟩₄)`. **`octavian_moments`**: `⟨e₀, Jʲ e₀⟩ = (2/3π) ∫ tʲ |Γ(2 + it/2)|² dt`.
- **Gauss.** **`hurwitz_cut_gauss`**, **`octavian_cut_gauss`**: the cut towers are the Gauss rules of `(1/π)|Γ(1 + it/2)|² dt` and `(2/3π)|Γ(2 + it/2)|² dt`.

**What it teaches.** The ladder of number systems is a ladder of convolutions and multiplications. The Hurwitz rung's measure is the
Gaussian rung's measure convolved with itself, because its throat is the square of the Gaussian throat; the octavian rung's measure is
the Hurwitz measure times `1 + t²/4`, which on the throat is the operator `1 − ¼ d²/du²`. Every one of these is a Gamma factor on a vertical
line, and every one is the spectral measure of its tower. Checked from both sides: `1, 2, 16, 272, 7936` (rank 4) and `1, 4, 56, 1504, 64256`
(rank 8).

**What is left.** Rank 1, the integers: the Plancherel identity `throat_spectral_gamma` is in the tree, and the step to the moments needs
integrability of `tʲ |Γ(¼ + it/2)|²` (a decay bound for `Γ` on vertical lines; the tree has `‖Γ(¼ + iy)‖(1/16 + y²) ≤ Γ(9/4)`, which gives `O(1/t²)` and so only
moments `j < 1`). The rank-1 measure is not the convolution of anything already done.


## 264. The three pieces of the repaired descent: SameTable's box defect is PurityStep's, the end at the tree's own entry is proved, and the collapse refutes every long chain against a finite mass, 2026-12-29

Tom: "try all 3", the three left by join 260: the end box at influence `1/4`, the tubes in Lean, the bridge from `defB` to `defW`.
Lean: `Vendor/Whole/Dec29/YMLight/{Bridge, Entry, Collapse}.lean`, `RH.YMLight`, 13, 7 and 9 theorems with `#print axioms`, all standard (`AxiomsBridge`, `AxiomsEntry`, `AxiomsCollapse`); 107 s, 12 s, 15 s.

**Used by name.** `RH.OneBox.siteZ_time`, `act4_cut`, `boxZ_cube`, `cut`, `measurePreserving_cutLinks`, `sPlaq`, `tPlaq`, `rungHaar`, `linkHaar`, `cubeSites_shift`; `RH.WeakCoupling.partW`, `prodW`, `partW_relabel`, `Plane`, `renorm`, `exists_max`, `Entered`, `entered_blockSteps`, `blockSteps`, `convW`, `convW_w`, `powW`, `near_pow`, `Near`, `int_c`; `RH.HurwitzGauge.kernelW`, `sliceW`, `linkW`; `RH.BoxPurity.defW`, `defW_le_of_infl`; `RH.SpectralWeight.Infl`, `infl_floor`; `RH.SameTable.chain`, `defB_le_of_near`, `card_plane`, `card_box`, `boxW_pos`; `RH.CurvatureBite.steps_sharp`; `RH.YMLight.WilsonStop`, `WilsonDescent`, `uniformGap_of_stop` (join 260).

**The bridge, proved.** `prodW_cut` and `partW_time` redo the tree's time-slicing (`act4_cut`, `siteZ_time`) for any plaquette weight, with products of `ω` in place of sums of `plaq`; the spatial weights are split as `√w · √w` between the two steps next to a slice. On the cubic slice the weighted kernel is `kernelW` (`siteKernelW_cube`), so **`boxW_cube`**: `boxW ω n L L L = cyclic (kernelW ω L) n`, and **`defB_eq_defW`**: **`defB ω (n + 1) = defW ω n` for every plaquette weight**. Through it, PurityStep's influence bound holds for SameTable's defect (`defB_le_of_infl`). A weight of influence below `1/14` has a pure box at every large side (`eventually_defB_small`), and the end input of `WilsonStop` is then discharged (`wilsonStop_of_infl`, `uniformGap_of_steps_infl`).

**The end box: the tree's entry proved, `1/4` not reached.** The box defect does not see the renormalisation (`prodW_renorm`, `partW_renorm`, **`defB_renorm`**; `2·8L₀⁴·6 = 16L₀⁴·6`, a free energy per site cancels). The tree's own `Entered` is `14τ < 1` for the renormalised weight, so **`uniformGap_of_steps_to_entry`**: the gap at `P` follows from `Purer` at the `blockSteps P ≤ 4P + 8 log P + 36` steps to the entry (`blockSteps_le_count`), at boxes enlarged by any `L` past some `L₁`. The flat end and its 82 extra steps are gone: the end is proved and only the steps are left. Why `1/14` and not `1/4`: the tree's box bound is a Dobrushin criterion. A spatial link has 12 neighbours in its slice (4 spatial plaquettes, 3 links each), and the two time plaquettes weigh `s` and `1/s`, so the condition is `τ(12 + s + 1/s) < 1`. PatchGap's slab loss counts fewer, `2δt + 4δs < 1`, and reaches `β = 2/5` for Wilson's weight. But its forgetting constant `(chgC ω L)⁻²` belongs to the whole slice (`slab_forget_patch`), so it gives a gap and no box. The missing statement is the patch forgetting in local form: a constant for a function of a few links that does not see `L`. With it, `cross_ratio`'s link-by-link argument would carry the slab loss to a box. By join 260 the entry is consistent for about 38% of couplings, those whose last step before the entry starts above `a = 1/16`.

**The tubes: replaced by the collapse, refutation proved modulo a finite mass.** Sharp four-plaquette tube rates on both tables are not proved; the tree's box bound has one plaquette per unit of time. In their place:
- **`near_conv`**: convolution squares the deviation from constant, `Near ε → Near 8ε²` for `ε ≤ 1/2`. Write `w = μ + f`, `∫f = 0`; a class function averages the same against `g⁻¹x` as against `g` (`integral_inv_mul`), so `w∗w = μ² + f∗f` and `|f∗f| ≤ ε²M²`.
- **`near_mkStep`**: one step sends `ε ≤ 1/16` to `2¹⁷ε⁴`. This is ym_gap's laboratory `a ↦ 256a⁴`, proved with its constant.
- **`near_mkIter`**, **`defB_collapse`**: from `ε₀ ≤ 2⁻⁶` the weight after `K` steps is within `(2⁶ε₀)^{4^K}/2⁶` of constant, and its box `2` has defect at most `24(2⁶ε₀)^{4^K}`.
- **`FiniteMass ω A M`** (physics, named): box defect at least `A e^{−ML}`.
- **`not_purer_chain_of_mass`**, **`eventually_not_purer_chain`**: `Purer` at `K` steps from `ω` would give `defB ω (2^K·2) ≤ 24(2⁶ε₀)^{4^K}` through SameTable's chain, against at least `A e^{−M·2^{K+1}}`. Since `4^K` beats `2^{K+1}`, every long enough chain is false.
- **`not_wilsonDescent_of_mass`**: `WilsonDescent P` is false once a step of the flow from `P` is within `2⁻⁶` of constant with a finite mass and the explicit inequality holds for the steps left. For the flow from the passage, the collapse starts near `a = 256^{−1/3}` and the descent runs about 80 steps past it, so with `M` of order 20 the inequality holds after a handful.

**What it teaches.** The descent's steps live in a window, and both edges are now in Lean. Above the crossover the steps are open, with the right sign. Below it, any long chain is refuted: a Migdal–Kadanoff weight loses its distance from constant like `θ^{4^K}`, while a theory with a mass loses its box defect only like `e^{−M 2^K}`. The end of the window is proved at the tree's entry, through the bridge. Between the entry `a < 1/56` and the crossover `a = 1/16` lies one missing estimate, a local slab-loss forgetting. The two box defects were the same numbers all along; the bridge makes SameTable's exact chain and PurityStep's strong-coupling bound one tool.

**Triviality, and what is open.** The bridge is the tree's Wilson time-slicing redone for weights, with nothing new in the method; `defB_eq_defW` is the join. `defB_renorm` is algebra on the plaquette count. `near_conv` is the new estimate; its iterates and the refutations are short. `FiniteMass` is named, not proved. Open: `Purer` above the line, the local patch forgetting (the box between influence `1/14` and `1/4`), and the compression.

## 265. At rank 1 the tower's moments are the moments of `|Γ(¼ + it/2)|²`; all four rungs closed, 2026-12-29

Tom: "Do rank 1".
Lean: `Vendor/Whole/Dec29/ThroatNodes/IntegerMoments.lean`, `RH.ThroatNodes`, 12 theorems, standard axioms; its two inputs from the tree,
`CohnElkies.complexGamma_vertical_polynomial_bound` and `RH.BerryKeating.Plancherel.throat_spectral_gamma`, print standard axioms too.

**Searched before building.** The step that was missing at rank 1 (join 260) was a decay bound for `Γ(¼ + it/2)`; the tree's bound in
`BKPlancherel` (`‖Γ(¼ + iy)‖(1/16 + y²) ≤ Γ(9/4)`) gives only `O(1/t²)`. `rg` for vertical Gamma bounds found
`complexGamma_vertical_polynomial_bound` in `Vendor/P2M/Definitions/Def_SpherePacking.lean` (namespace `CohnElkies`): `|Im z|ᵏ ‖Γ(z)‖ ≤ Γ(Re z + k)`
for `Re z > 0` and every `k`, from `Γ(z + k) = Γ(z) ∏ (z + j)` and `‖Γ(w)‖ ≤ Γ(Re w)`. That is polynomial decay of every order, which is all the
moments need; no exponential bound was built.

- `norm_Gamma_quarter_bound`, `pow_mul_g1_le`: `|t|ⁿ |Γ(¼ + it/2)|² ≤ K/(1 + t²)`; **`integrable_pow_g1`**: every moment is finite.
- `g1_even`: `|Γ(¼ − it/2)| = |Γ(¼ + it/2)|`; `integral_g1_sin`: the sine part vanishes.
- **`fourier_g1`**: `𝓕|Γ(¼ + i·/2)|²(ξ) = (4π√π/√2)/√cosh(2πξ)`, from `throat_spectral_gamma` at `x = 2πξ`.
- `moment_one_fourier`: `Real.iteratedDeriv_fourier` with `iteratedDeriv_throat` at rank 1.
- **`integers_moments`**: `⟨e₀, Jʲ e₀⟩ = (√2/(4π√π)) ∫ tʲ |Γ(¼ + it/2)|² dt`. **`integers_cut_gauss`**: the bridge's tower cut at `N` is the Gauss rule
  of that measure to degree `2N + 1`.

**What it teaches.** The ladder is closed. At every rung `n = 1, 2, 4, 8` (integers, Gaussian integers, Hurwitz quaternions, octavians) the
Jacobi tower `b_m = √(m(m − 1 + n/2))` is the three-term recurrence of the Kerr factor's Gamma measure `|Γ(n/4 + it/2)|²` on a vertical line;
its evolution converges to the throat `(1/√cosh u)ⁿ` (join 227); its cut towers are the measure's Gauss rules (joins 242, 260, 265); and its Gauss
nodes carry the measure's positive point of the amplituhedron (join 239, `throat_point`). The rank-1 input was already in the tree, in a
sphere-packing file: the polynomial vertical Gamma bound Cohn–Elkies needed is the bound the integers' moments need. Checked from both sides:
`1, 0.5, 1.75, 17.375, 342.0625`.

## 265. One doubling at a falling coupling: the step stated, light tested first, and the flux free once the box is small, 2026-12-29

Tom: "Run the coupling. State one step comparing 2l at β with l at a lower β, tested on light first".
Lean: `Vendor/Whole/Dec29/TwistedTorus/{FluxFree, RunChain, Running}.lean`, `RH.TwistedTorus`, `#print axioms` on the main theorems, standard, no `sorry`; `lake build` of `Running`. Not checked by a second reader.

**Used by name.** §257's `Pass`, `price`, `box_of_pass`, `Zs_le_box`; §262's `box_explicit`; `RH.OneBox.Twist.double_le`, `Spectral.double`, `Box.scales`; `RH.SpectralWeight.smallBox_two_eighth` (`SmallBox 2 β` for `β ≤ 1/8`); `RH.WeakCoupling.continuous_boxDefect`; `RH.YmChainJoins.GrowingBox`, `PhysicalBox`, `gap_of_physicalBox`; Seth's `compactU1RotorSpectrum`, `compact_u1_rotor_purity_le`. ym_gap's `CompressionDoor.CompressionAt` is the untwisted ancestor of the step.

**The step.** `Good β a`: the twisted box `l = 2a` passes at the length `a`, and its unit of flux costs at most `1/400`. **`RunStep b β₁`** (open): for `β > β₁` and `a ≥ 2`, `Good (fall b β) a → Good β (2a)`, `fall b β = max (β − b) (β/2)`. Twice the box is paid by the amount `b` of the inverse coupling. Asymptotic freedom's amount is `11 log 2/(3π²) = 0.2575` (known, not used).

**Light first.**
- Free waves, computed from the product of the modes (stdout, not Lean): on the last box their purity does not fall under doubling from `a = 2` to `64` and levels off at `6.7·10⁻⁵`, against the `0.994` asked. So "no less pure at every size" holds for light with no running and says nothing on a mass. The step is asked only of boxes that pass.
- **`never_good`**: `Pass β (2a) a` fails for `β ≥ K a³³`. The step is empty there (`run_empty`).
- **`no_run`**: a test that passes at every coupling up to `β₁` and fails at one coupling at every length has the step at no rate `b > 0`. **`light_no_run`**: the electric flux of compact light (Seth's three rotors, a model, not derived from the `U(1)` Wilson action) passes for `β ≤ 1/64` and never for `β ≥ 1`, so it has no step.

**The flux is free.** **`good_of_box`**: `boxDefect 2 β a ≤ 1/800` gives `Good β a`, by squaring alone, first for the flux through the small torus and then for the flux along the long side. **`good_iff_small`**: some `a` is good exactly when `SmallBox 2 β`. So the price of the last unit of flux, a second input in §257 and §262, is not one: it comes with the box.

**What the step gives.** **`run_reach`**: a good length `a ≤ C 2^{β/b}` at every `β > 0`. **`run_gap`**: from `RunStep b (1/8)` at any `b > 0`, `UniformGap 2 β` at every `β ≥ 0`. `run_growing`: `GrowingBox 2 c` for `c > (log 2)/b`. **`run_continuum`**: with `ε(β) ≤ C 2^{−β/b}` a gap in the units of the continuum. **`run_two`**: a step at any small rate from `1/8` on, and the step at the rate `b` only from some `β₁` on, give the same. The second is for the crossover, where lattice measurements have the running slower than `0.2575` (from memory, not checked).

**Triviality.** `chain` is an induction and `no_run` its contrapositive. The step is at least as strong as what it gives; it ties the lengths at two couplings, and that is where `2^{β/b}` comes from. Its premise holds on the whole start (`start_uniform`, `start_eighth`).

**What is open.** `RunStep b β₁` for any `b > 0`. No case of it is proved in which its premise holds. (Since then: proved for `β ≤ 2/5`, §272; the open part starts there.)

**What it teaches.** Neither half of the statement sees a mass alone. The doubling is true of light at weak coupling and the start is true of light at strong coupling. Together they are false of light, because its flux does not know the length. So a proof of the step has to break exactly where compact light changes phase: it must use, at every coupling between `1/8` and the weak end, something that the group's turns do and an angle does not.

## 266. Light and mass in the 0.036: the level-167 coupling split into the photon's share, the mass modes' share and the 1/240, 2026-12-29

**Speculative, exploratory** (Tom 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"): the theorems are proved; their reading as α, light, a share of the coupling or a force is a guess, not a result.

Tom: "it is the probability of a electrons emitting or absorbing a energy photon so it has to be relative to the lattice light mode vs. the mass mode and the duty cycle"; "Split light and mass. Lean: split the tree's 0.036 into the photon's share, the mass modes' share and the 1/240". `Vendor/Whole/Dec29/LightMass/LightMass.lean`, `RH.LightMass`, 10 theorems in `Axioms.lean`, standard, built under memguard. On unfold.html, panel 7, with the table computed in the browser from `B₂(167)`.

**What was there.** `RH.DressedLight` (`Dressed`, `bare167`, `steps`, `light_at_167`, `not_measured`, `counts`, `steps_shift`); `RH.GapSurvival` (`spec167`, `spec167_eigen`, `eigen_three_photon`, `ramanujan_two`, `perp_of_ne_three`, `Q_mul_P`); `RH.AlphaDigits` (`sum_pow_spec167`, `sigma_values`, `alphaFull_lower`, `alphaFull_upper`); `RH.JitterbugPhase.three_is_value`; the duty cycle of 2026-11-21 (`RH.CrossThread.aligned_iff_dvd`).

**In Lean.**
- `i₀`, `photon_value`, **`photon_unique`** (one value `3`), **`mass_modes`** (the other fourteen under `2√2`), **`mass_traces`** (`1, 41, 7, 197`).
- `light β = 3/(β − 3)`, `mass`, **`split`**, **`coupling_split`** (`1/α = 137 + light + mass + 1/240`).
- **`shares`** (photon `0.02238204`–`0.02238205`, mass `0.0094832`–`0.0094843`, `1/240`), `steps_measured`, `need`, **`measured_needs`**.

**What it teaches.** The tree's equation has the shape of the reading: 137 whole channels, then what the photon hands on (62 % of the excess), what the mass modes hand on (26 %) and the vacuum's 1/240 (12 %). The photon's part is fixed by its one value; the miss to the measured value is a factor of about `0.9965` on the mass modes, which would be a duty cycle on matter.

**Triviality, and what it does not say.** `split` takes one term out of a sum; the content is that exactly one term is the photon, from the uniqueness of the vacuum at 167. `measured_needs` is `not_measured` written as a fraction of the mass share. **Not here:** a reason for the factor `0.9965`; the `1/240`; the level 167 (2377 lands nearer, `RH.OneUnit`).


## 267. The slab-loss forgetting made local, and the box from slab losses with both ends held, 2026-12-29

Tom: "Local slab-loss forgetting. Prove PatchGap's forgetting with a volume-free constant, closing the box between influence 1/14 and 1/4".
Lean: `Vendor/Whole/Dec29/YMLight/{PatchLocal, PatchEnds}.lean`, `RH.YMLight`, 24 theorems with `#print axioms`, standard (`AxiomsPatch.lean`); 20 s.

**Used by name.** `RH.PatchGap.cov_decay` (the covariance bound, which does not see the volume), `slab_forget_patch`, `chg`, `chgF`, `chg_free`, `slabW_chg`, `SlabLoss`, `PatchLoss`, `cellS`, `cellD`, `cell_unique`, `cell_depth`, `card_near`, `cell_sum`, `slab_splits`, `patchR`; `RH.SpectralWeight.endD`, `rhoV`, `rho_ratio`, `prod_star_bounds`, `star`, `lks`, `hl`, `card_star_le`, `cross_step`, `cross_scale`, `cross_of_average`, `trace_of_cross`, `iter_kernelS`, `iter_kernelT`, `iter_kernelW`, `nLinks`, `mean`, `abs_mean_sub_le`; `RH.BoxPurity.defW`, `cyclic_pos`, `cyclic_congr`; `RH.YMLight.defB_eq_defW`, `WilsonStop`, `uniformGap_of_stop` (joins 260, 264).

**Where the volume came from.** PatchGap's forgetting changes the whole first slice at once. Its change of weight `chg` is one ratio `w(·y'⁻¹)/w(·y⁻¹)` per link of the slice, hence `chgC = c^{3L³}`; the covariance bound under it is volume-free.

**(A) The local forgetting, proved.** **`chg_local`**: links that do not change contribute `1`, so `c^{|E|} ≤ chg ≤ c^{−|E|}` for a change on `E`. **`slab_forget_patch_gen`**: PatchGap's argument with the bound of the change as a parameter. **`slab_forget_local`**, **`slab_forget_one`**: one link of the first slice moves the mean of a function of the last slice by at most `2c⁻² r⁻¹ ‖a‖ r^{n+1}`, a constant that does not see the volume. **`slab_forget_poly`**: any change, link by link, `3L³ · 2c⁻² r⁻¹ ‖a‖ r^{n+1}` in place of `c^{−6L³}`.

**(B) The box from any forgetting rate, proved.** DoublingDefect's chain uses its Dobrushin forgetting through one estimate only. In the slab with the last slice held, a function of links next to the last slice moves by at most `D·|Λ|ℓ` when the first slice changes (`EndForget ω L n D`). **`endD_one_link_gen`**, **`endD_cross_gen`**, **`cross_ratio_gen`**, **`trace_doubling_gen`**: `(Tr T^{n+1})² ≤ e^{3L³·24c⁻¹²D} Tr T^{2(n+1)}`. **`defW_le_of_forget`**, **`defB_le_of_forget`**: the box `n + 1` has defect at most `24(n + 1)³·24c⁻¹²Dₙ`. **`eventually_defB_small_of_forget`**: `(n + 1)³Dₙ → 0` makes the box pure at every large side.

**(C) The forgetting from slab losses, proved on one named input.** The slab with both ends held (`endW`, **`ov_ends`**: it is `endD`'s weight), its free links per cell (`cellM ⊆ cellS`, so uniqueness, depths, counts and loss sums carry over by inclusion), **`end_splits`**. **`EndLoss ω L δt δs`** (named): the patch losses of those cells, PatchGap's `SlabLoss` with the last slice frozen. **`end_ratio_bounds`**, **`end_ratio_free`**: one link of the first slice multiplies the weight by a factor in `[c⁶, c⁻⁶]` that reads depths `0` and `1`. **`end_forget_one`**: `cov_decay` on that slab gives `c⁻¹² r^{n−2} |Λ|ℓ` per link, volume-free. **`end_forget_all`**, **`endForget_of_endLoss`**: `EndForget ω L n (3L³ c⁻¹² r^{n−2})`. **`eventually_defB_small_of_endLoss`**: **slab losses with `2δt + 4δs < 1`, both ends held, at every side, make the box pure at every large side.** **`wilsonStop_of_endLoss`**, **`uniformGap_of_steps_endLoss`**: the descent can stop at a weight that meets the slab-loss criterion, in place of `Entered`.

**What it teaches.** The box needs only a forgetting rate. The slab-loss criterion, which counts 6 neighbours (`2δt + 4δs < 1`) against Dobrushin's 14, gives one link by link with a constant that does not see the volume. PatchGap's gap-but-no-box was a feature of changing the whole slice at once, not of the criterion. So where the descent can stop is now decided by a weight's patch losses. For Wilson's weight they are computed up to `β = 2/5`, `a ≈ 0.1`, past the crossover `a = 1/16` (`loss_space`, `loss_time`, free last slice).

**Triviality, and what is open.** (A) is PatchGap's proof with the constant made a parameter; (B) is DoublingDefect's chain with the estimate as a hypothesis; (C) is `cov_decay` on the slab with both ends held, plus inclusions into PatchGap's cells. Open: `EndLoss` for any weight. For Wilson's weight it is `loss_space` and `loss_time` with the last slice frozen; for the weights of the Migdal–Kadanoff flow between the entry `a < 1/56` and the crossover `a = 1/16` it is not computed. That computation is what remains of the box between influence `1/14` and `1/4`.

## 268. Up the rungs by four: the tower's moments are the moments of `|Γ(n/4 + it/2)|²` for every rank `n ≢ 3 (mod 4)`, 2026-12-29

Tom: "take it higher rungs".
Lean: `Vendor/Whole/Dec29/ThroatNodes/LadderMoments.lean`, `RH.ThroatNodes`, standard axioms (each printed with `#print axioms`).

**Searched before building.** Joins 242, 260 and 265 closed ranks 1, 2, 4, 8 one by one. The step used for rank 8 (`norm_Gamma_two_sq`,
`deriv_deriv_thr4`, `octavian_tower`) is the case `n = 4` of a step that works at every rank; nothing else was needed from outside the
`ThroatNodes` files.

- **`gN_add_four`**: `|Γ(n/4 + 1 + it/2)|² = ((n/4)² + t²/4)|Γ(n/4 + it/2)|²` (`Γ(z + 1) = zΓ(z)`), for `n ≥ 1`.
- **`deriv_deriv_thrN`**: with `k = n/2`, `(sechᵏ)'' = k² sechᵏ − k(k + 1) sech^{k+2}` (`hasDerivAt_isqrt_cosh`, `hasDerivAt_isqrt_cosh_pow`, `isqrt_cosh_four`).
  So `((n/4)² − ¼ d²/du²) sechᵏ = (k(k + 1)/4) sech^{k+2}`: the Fourier side of multiplying the measure by `(n/4)² + t²/4`.
- **`tower_add_four`**: `⟨e₀, Jʲ e₀⟩_{n+4} = (k²⟨e₀, Jʲ e₀⟩_n + ⟨e₀, J^{j+2} e₀⟩_n)/(k(k + 1))`.
- **`ladder_step`**: `LadderAt n → LadderAt (n + 4)` with `c_{n+4} = 16c_n/(n(n + 2))` (`LadderAt n`: all moments of `|Γ(n/4 + it/2)|²` finite and the tower's
  moments `c` times them).
- `ladder_one`, `ladder_two`, `ladder_four` (joins 265, 242, 260); `ladder_climb`; **`ladder_moments`**: `LadderAt n` for every `n ≥ 1`, `n % 4 ≠ 3`;
  **`ladder_cut_gauss`**: the cut tower is the Gauss rule of `c |Γ(n/4 + it/2)|² dt`; **`lattice_rungs_gauss`**: ranks 16, 24, 32.

**What it teaches.** Climbing the ladder four ranks at a time is one operator. On the measure it multiplies by `(n/4)² + t²/4 = |n/4 + it/2|²`,
the Gamma recursion at the point of the line; on the throat it is `(n/4)² − ¼ d²/du²`, which raises `sech^{n/2}` to `sech^{n/2+2}` because the
`sech^{n/2}` term cancels exactly at `a = n/4`; on the tower it mixes the moment `j` with the moment `j + 2`. Above the octonions there is no
division algebra, but the tower, the throat, the Gamma measure and its Gauss rules go on, through the lattice ranks 16, 24 and 32.
Checked at stdout at ranks 12, 16, 24, 32 (e.g. rank 24: `12, 456, 30432` from both sides).

**What is left.** The ranks `3, 7, 11, …`. The step is the same; the base `|Γ(¾ + it/2)|²` is missing. Its Fourier transform `sech^{3/2}` is neither in
the tree's Plancherel identities (rank 1) nor reachable by the elementary convolution used at rank 4: `g₁ ⋆ g₂ ∝ g₃` is Barnes' first lemma, and the
tree does not have it (`rg Barnes` finds only names).

## 269. The Kronecker–Hurwitz class number relation at every prime; Deuring's count by trace is one CM injection, 2026-12-29

Tom: "prove Deuring's count by trace then", "we have the modular". `Vendor/Whole/Dec29/DeuringCount/` (`RH.DeuringCount`, 8
modules, 95 declarations, standard, `deuringcount1_axioms.log`, `deuringcount2_axioms.log`; in `Vendor.lean`).

**What was there.** `RH.WeilES.DeuringCount` (the statement) and `deuring_count`/`eichler_selberg_tau` (kernel checks at
`p ≤ 19`); `Gross23.hurwitz12`; the Kronecker–Hurwitz relation as a named hypothesis in the thesis intake
(`RHClose/KroneckerHurwitz.lean`, "not proved in general anywhere"); the FLT tree's modular polynomial for every `N`
(`nonempty_modularPolynomialData`, `isUnit_leadingCoeff_diag`, `eval_jLattice_eq_zero_of_isAddCyclic`, `hasRamBound_*`), its
Deuring lifting and uniformization; the tree's proved Kronecker congruence; `natCard_U` (`p² − p` models).

**In Lean.**
- **`khPrime`**: for every prime `p ≥ 5`, `Σ_{t² < 4p} H(4p − t²) = 2p`, by Popa–Zagier (arXiv 1604.02822): each of the `p` Hermite
  cosets `(p r; 0 1)Γ` holds angle-weighted elliptic weight exactly 1 per half (`pzCoset`), through their tiling of `{y ≥ 1}` by
  triangles indexed by the tree of `PSL₂(ℤ)` (`cone_step`, `sum_TP_wt`), and the coset `(1 0; 0 p)Γ` holds none.
- `deuringCount_iff_upper` (`DeuringCount ↔ DeuringUpper ∧ KHPrime`, since the gaps are nonnegative and sum to zero over
  `p² − p` models), `deuringCount_of_upper_of_le`, **`deuringCount_iff_deuringUpper`**.
- `card_modelsWithTrace_eq_classes` (`#models_t = (p − 1) Σ_{[E], a_E = t} 1/#Aut E`, the `(u⁴, u⁶)` action with stabiliser
  `Aut`), `deuringCount_iff_classes` (Deuring's classical form).
- `natDegree_diagPoly`: `deg Φ_p(X, X) = 2p` (Kronecker's congruence and the unit leading coefficient), `card_roots_diagPoly`.
- `kh_hurwitz12_small` (`p ≤ 61`), `pzCoset_small` (`p ≤ 31`), kernel.

**What it teaches.** Deuring's count was a curve statement and a class-number statement fused together. The class-number
half is a theorem at every prime, by elementary combinatorics: the Stern–Brocot tree of `SL₂(ℤ)` tiles a half-plane so that
every Hecke coset carries the same weight. Kronecker's own route through `Φ_p(X, X)` gives only `≤` from the tree's branch
machinery (the transversality of branches to the diagonal is not there), and `≤` would also have sufficed with the upper bound.

**Open.** `DeuringInjection` (`LiftLattice.lean`): the `𝔽_p`-classes of trace `t` inject into the reduced forms of
discriminant `t² − 4p` with `formAut ≤ #Aut`. Route in the docstring: FLT's Deuring lifting of `π + n` (CRT choice of `n`), then
uniformization; the obstacle is that the lifting's valuation ring is existential, so the lifts must be put at one place.

## 270. A Collatz pattern is a closed orbit of the billiard: its runs are its eras, and it links the trefoil `2m − K` times, 2026-12-29

Tom: "Join Collatz to the knots", "Write a Collatz pattern as a billiard word, compute its linking number, set it against the cycle test". `Vendor/Whole/Dec29/CollatzKnot/CollatzKnot.lean`, `RH.CollatzKnot`, 21 theorems with `#print axioms` (`Axioms.lean`), standard, built under memguard.

**What was there.** The two shears `shT`, `shR` and Rademacher's function from the matrix (`RH.DedekindSum.turnsOf`, `rademacher`, `pos_word`, 236); `Turns` and `Links`, additive on matrices without negative entries, `T` with `+1` and `R` with `−1` (`RH.EraKnot.Turns.mul`, `RH.GhysLink.Links.mul`, `links_T₁'`, `links_R₁'`); the axis of a cycle, the turns of `Δ` along it and Gauss's integral with the trefoil (`RH.EraKnot.Axis`, `Axis.cycle_winds`, `RH.GhysLink.cycle_link`, `cycle_off`, `I_gauss`, `I_view`; 233, 235); the eras `Am a`, with `Am a · Am b = T^a R^b` (`turns_pair`). On the Collatz side the patterns and their counts (`patOdd`, `natPat`), `pattern_cycle_iff`, `same_count_test` (163), `cycle_decompose` and `RunsFrom` (110), `cycle_approx` (191), `logRatio_bounds` (182). A word of the Collatz steps in the two shears, Stern–Brocot, Farey or Minkowski's function: searched for in the tree's Lean, none.

**In Lean.**
- `shear`, `bword ε k`: the shears in the order of the steps, `T` at an odd step and `R` at an even one. **`bword_turns_links`**: `Turns` and `Links` of the word are `2m − k`. `bword_dedekind`: so Dedekind's formula gives `(a + d)/c − 12 s(d, c) − 3 = 2m − k`.
- `runWord`, `bword_add`, `bword_true`, `bword_false`, **`runs_word`**: a list of runs `(kⱼ, lⱼ)` has the word `∏ Am kⱼ · Am lⱼ`. **`cycle_eras`**: read from its least element, a Collatz cycle is the billiard cycle whose eras are its runs, `k₁, l₁, k₂, l₂, …`.
- `eig`, `fixPt`, **`axis_of_pos`**: every matrix without negative entries with `c > 0` and trace above 2 has its axis; `bword_low`, `bword_top`, `trace_gt_two`, **`bword_axis`**: so does the word of every pattern with both letters. **`pattern_winds`**, **`pattern_link`**, **`pattern_ghys`**: along its orbit the discriminant runs round zero `2m − K` times, and Gauss's linking number with the trefoil, seen from any point on neither curve, is `2m − K`. `cycle_letters`, **`collatz_cycle_link`**, **`collatz_cycle_ghys`**: for every Collatz cycle.
- `natPat_shift`, **`cycle_conj`**: from the `a`-th point of a cycle the word is `P⁻¹ W₀ P`, `P` the word of the first `a` steps: one orbit, whichever point it is read from.
- **`cycle_link_floor`**: if `2m < (3n₀ + 1) log 2`, then `2m − K = ⌊m (2 − log₂ 3)⌋`. **`cycle_link_pos`**: with `m ≥ 3` as well, at least `1`. **`trivial_link`**: `1 → 2 → 1`, gone round any number of times, has `0`.
- **`no_link_criterion`**: no predicate of `K` and the linking number decides which contracting patterns carry cycles.
- `last_letter`, `cancel_shear`, **`bword_inj`**, `cycle_iff_of_bword`, `bword_congr`, `pos_is_bword`, **`every_word_is_a_pattern`**: patterns of `k` steps and matrices without negative entries of `k` letters correspond one to one.
- **`test_words`**: `1010` has the word `(5 3; 3 2)`, trace 7, and closes; `0110` has `(3 2; 4 3)`, trace 6, and does not; both link `0` times.

**What it teaches.** The Collatz steps are the billiard's two shears, so the patterns are exactly the closed orbits of the billiard near the bang, a run of odd steps and a run of even ones making one pair of eras, and a Collatz cycle is one of these orbits, the same one from every point. Ghys's theorem knots it. On words with no negative entry Rademacher's function is additive, `T ↦ 1`, `R ↦ −1`, so the knot counts letters: the odd steps less the even ones, the diagonal `(3^m, 2^K)` of the composite in another form. On a cycle whose least element is not small the knot is fixed by `m` alone, `⌊m (2 − log₂ 3)⌋`, positive from `m = 3`; `1 → 2 → 1` is the unknotted orbit. Being a count, the knot cannot be the cycle test, and `same_count_test` shows that it is not. What the knot misses the orbit still has: the word is complete, and its length separates `1010` from `0110`. The order of the steps sits in the orbit's length `2 log λ` and in the Dedekind sum of its row, which Dedekind's formula ties to the knot by `12 s(d, c) = (a + d)/c − 3 − (2m − K)`. The cycle half becomes: which closed orbits of the billiard, read as patterns, have `2^K − 3^m ∣ S`.

**Triviality, and what it does not say.** `bword_turns_links` is `Turns.mul` and `Links.mul` letter by letter; the content is that the Collatz letters are the billiard's shears with the tree's signs, and the statements about the orbit around it. `cycle_link_floor` is `cycle_approx` with `Int.floor_eq_iff`; `cycle_link_pos` is about a second cycle, and no known cycle meets its hypotheses (`1 → 2 → 1` has `m = 1`). `bword_inj` and `pos_is_bword` are the freeness of the shears, the second by the induction of `pos_word`. `no_link_criterion` is `same_count_test`. **Not here:** a property of the class, other than the cycle test itself, that singles the Collatz cycles out; the Gauss periodic point of a Collatz word; the length `λ` of a cycle's orbit against the gap `2^K − 3^m`.


## 271. Wilson's SU(2) slab losses with both ends held, and the one box up to `β = 2/5`, 2026-12-29

Tom: "Wilson, ends held. Redo loss_space and loss_time with the last slice frozen, SU(2) up to β = 2/5".
Lean: `Vendor/Whole/Dec29/YMLight/EndLossWilson.lean`, `RH.YMLight`, 11 theorems with `#print axioms`, standard (`AxiomsEndLossWilson.lean`); 13 s.

**Used by name.** `RH.PatchGap.loss_space`, `loss_time`, `others_field`, `cell_field`, `space_form`, `space_cor` (their proofs, redone), `staple`, `cor_held`, `cor_one`, `cor_two`, `near_cor`, `kapp`, `kapp_mono`, `twoW`, `w4`, `pair_of_cor2`, `patchLoss_of_poincare`, `Reads.four_links`, `Reads.two_angles`, `split_sets`, `tEdge`, `at2_ext`, `ext_update`, `cell_unique`, `card_star_le`, `sEdge_injective`; `RH.SpectralWeight.wilson_w`; `RH.YMLight.EndLoss`, `endW`, `middle`, `ends`, `cellM`, `eventually_defB_small_of_endLoss` (join 267); `RH.SameTable.defB_wilson`; `RH.OneBox.SmallBox`.

- PatchGap's loss proofs use the slab only through `ov (later n L) y`: which links are free, and that a free link reads its own value. **`cell_fieldJ`**, **`others_fieldJ`**, **`space_formJ`**, **`space_corJ`**, **`loss_spaceJ`**, **`loss_timeJ`**: the same proofs for any set `J` of free links (`wtJ`, `cellJ`). A spatial cell with its four links free has the loss `18/100`, a time cell with both free `1395/10000`. **`patchLoss_single`**, **`patchLoss_empty`**: a cell with one free link or none has any loss `≥ 0`.
- **`endLoss_wilson`**: **`EndLoss (wilson 2 β) L (1395/10000) (18/100)` for `0 ≤ β ≤ 2/5`, `L ≥ 3`.** With both ends held a spatial cell is wholly free or wholly frozen (its links share a slice), and a time cell keeps two, one or no free links.
- **`eventually_boxDefect_small_two_fifths`**: with `2 · 0.1395 + 4 · 0.18 = 0.999 < 1`, `eventually_defB_small_of_endLoss` makes the box defect of Wilson's SU(2) theory at most `1/100` at every large side. **`smallBox_two_fifths`**: **`SmallBox 2 β` for `0 ≤ β ≤ 2/5`.** The one-box criterion was proved to `β = 1/8` (`RH.SpectralWeight.smallBox_two_eighth`, influences); the gap to `2/5` (`uniformGap_two_fifths`). Now the box reaches the gap's range.

**What it teaches.** The slab losses do not care which end is held. Freezing the last slice removes links from cells and never adds a neighbour, so the losses computed for one held end hold for two. With the local forgetting (join 267), PatchGap's slab-loss criterion gives the box as well as the gap. For Wilson's weight that is the one-box criterion at `β = 2/5`, where the fundamental coefficient `I₂(β)/I₁(β) ≈ 0.098` lies past the crossover `a = 1/16`. The weights of the Migdal–Kadanoff flow are not Wilson's, and their losses are not computed. Their `EndLoss` near the crossover is what is left of the box between influence `1/14` and `1/4`.

**Triviality, and what is open.** The `J` versions are PatchGap's proofs with `later` replaced by `J`; the case split of `endLoss_wilson` is new and short; `smallBox_two_fifths` is the composition with joins 264 and 267. Open: the slab losses of the flow's weights near the crossover, the steps above it, and the compression.

## 272. The first case of the step at a falling coupling: proved for SU(2) up to `β = 2/5`, and at every coupling for a small fall, 2026-12-29

Tom: "First real case. Try to prove the step just above β = 1/8, where its premise is known to hold".
Lean: `Vendor/Whole/Dec29/TwistedTorus/{FluxFree, FirstStep, Running}.lean` (`RH.TwistedTorus`), `Vendor/Whole/Dec29/PatchBox/BoxTwoFifths.lean` (`RH.PatchBox`), `#print axioms` on the main theorems, standard, no `sorry`; `lake build` of `Running`. Not checked by a second reader.

**Used by name.** `RH.YMLight.endLoss_wilson`, `endForget_of_endLoss`, `defB_le_of_forget`, `smallBox_two_fifths` (the slab losses with both ends held, the other session's work of the same day); `RH.SameTable.defB_wilson`; §265's `Good`, `RunStep`, `good_of_box`; `RH.OneBox.Box.scale`.

**With no fall the step is a theorem.** **`good_double`**: `Good β a → Good β (2a)`, at every `β ≥ 0` and `a ≥ 2`. Doubling squares the defect. For this the numbers in `Good` are now `1/800` and `1/800` (they were `1/160` and `1/400`), and the box that gives it is `boxDefect ≤ 1/900`. `defect_of_good`: a good box leaves room, `boxDefect 2 β (2a) ≤ 3/5000`.

**A small fall, at every coupling.** **`step_explicit`**: `Good β' a → Good β (2a)` when `0 ≤ β − β' ≤ 1/(8·10⁶ a⁴)`. The action of the box is at most 12 per site (`act4_le`), so the change of the coupling moves `log Z` by at most the number of sites times that (`siteZ_low`, `siteZ_anti`).

**Up to `2/5`.** **`uniform_two_fifths`**: for each `η > 0` one length from which every box has the defect `≤ η`, for all `β ≤ 2/5` at once. **`step_long`**: from one length `A` on the step holds at every rate, its premise is true, and its conclusion too. **`step_two_fifths`**: one `b > 0` with `Good (fall b β) a → Good β (2a)` for every `0 < β ≤ 2/5` and every `a ≥ 2`. `Running.lean` now starts at `2/5`: `run_gap` needs `RunStep b (2/5)`.

**Triviality.** For `β ≤ 2/5` and long boxes the conclusion holds without the premise, because this is the region where the box is known to be small. For `a < A` the premise is used, through `step_explicit`. So this case does not test how the box pays for a fall that does not shrink with its size. The `b` it gives is about `10⁻⁴⁰` (by hand: `r = √(576/576.001)` makes `A` about `10⁸`).

**What is open.** `RunStep b (2/5)` for any `b > 0`. Along a chain of doublings the falls of `step_explicit` add up to at most `16/15` of the first, so it does not leave a bounded range of `β`.

**What it teaches.** The doubling costs nothing and the whole content of the step is the fall. `step_explicit` pays for it with the whole action of the box, which grows like `a⁴`. The price is really a difference: `d/dβ log(Z(2a)/Z(a)²) = 2⟨S⟩ₐ − ⟨S⟩₂ₐ`, the mean action of the box twice as long against two of the short ones, where the volume cancels. If that difference is at most one `K` for good boxes, whatever their size, the step holds at a fixed `b` of about `5·10⁻⁴/K`. That is one inequality on one box (by hand, not in Lean). Scaling expects it: there the ratio depends on `a/ξ(β)` alone.

## 273. `τ`'s monodromy has trace `a_E` and determinant `q` at every closed point, with no hypothesis, 2026-12-29

Tom: "Both in parallel" (StalkLevelExt and Eichler–Shimura). `Vendor/Whole/Dec29/WeilFamily/DegreeZero.lean` (`RH.WeilFamily`, 52
declarations, standard, `degreezero_axioms.log`; imports the port).

**In Lean.**
- `degreeZeroComparison`: for `f` proper and a cartesian square, the germ at `(V, v)` of a section over `X ×_Y V` goes to its
  restriction to the fibre along `(f' ≫ v, g')`; `germCmp_bijective` (Stacks 03Q1 then the port's base change, Tag 0A3U),
  `germCmp_equivariant` (Frobenius moves the lift `v` to `a ≫ v`), `degreeZeroFrobenius` at every prime.
- With 252's dimension shift: **`stalkLevelExt`**, **`exists_monodromy_rep_frobenius`**: `τ`'s monodromy `σ : π₁(U) → GL₂(ℚ_ℓ)` has
  `Tr σ(Frob_y) = a_{E_y}` and `det σ(Frob_y) = #κ(y)` at every closed point, for `p ≥ 5`, `ℓ ≠ p`;
  **`towerSum_eq_pointSum_sym10_unconditional`**: `τ`'s tower sum is the point side of the port's trace formula for `Sym¹⁰ σ`.

**What it teaches.** Frobenius-equivariance of proper base change in degree zero is not an extra fact: it is the fibre
comparison being natural in the lift of the geometric point, automatic when built germwise. Degree one follows by dimension
shifting. So the trace route for `τ` rests only on the port's compiled theorems: `τ`'s tower sum is
`Σ_i (−1)^i Tr(Frob | H^i_c(U, Sym¹⁰ σ))` once a `ρ` with character `Sym¹⁰ σ` is built (`Sym¹⁰` of a `GL₂` representation as a
monoid hom), and what is left for `TowerLefschetz` is the identification of that cohomology with `τ`'s pair (258).

## 274. The rank-`n` Plancherel identity: the throat of every rank is the Fourier transform of `|Γ(n/4 + it/2)|²`; the moments at every rank, 2026-12-29

Tom: "Rank-n Plancherel. Generalize the tree's rank-1 Mellin–Plancherel proof to the n-dimensional Gaussian; closes every rank".
Lean: `Vendor/Whole/Dec29/ThroatNodes/PlancherelN.lean` and `AllRankMoments.lean`, `RH.ThroatNodes`, standard axioms (each printed).

**Read before building.** `Vendor/Nov02/BKPlancherel.lean` (the rank-1 proof, read whole) and `Vendor/Nov01/Throat.lean`. The rank-1 proof
has rank-free parts, used here by name (`integral_Ioi_eq_exp_neg`, `integrable_Ioi_iff_exp_neg`, `integral_fourier_mul`, `fourier_translate`,
`mellin_gaussian_vendored`), and three rank-1 inputs: the Gaussian `ξ`, the throat pairing `throat_vendored`, and the decay of `Γ(¼ + iy)`. The
generalization replaces each: `ξ` by the half-line profile `f_n(v) = v^{(n−1)/2} e^{−πv²}` of the `n`-dimensional Gaussian, the pairing by its
closed form, the decay by `CohnElkies.complexGamma_vertical_polynomial_bound`.

- `rN n u = exp(−nu/2 − πe^{−2u})`, `integrable_rN`. **`mellin_fN`**: `𝓜f_n(s) = Γℝ(s + (n − 1)/2)/2` (`mellin_cpow_smul`). **`fourier_psiN`**:
  `𝓕r_n(w) = Γℝ(n/2 + 2πiw)/2`; `norm_fourier_psiN`: `(π^{−n/4}/2)|Γ(n/4 + iπw)|`.
- `norm_Gamma_line_le`: `(1 + y²)|Γ(σ + iy)| ≤ Γ(σ) + Γ(σ + 2)`; `integrable_fourier_psiN`; `psiN_parseval`.
- **`autocorr_rN`**: `∫ r_n(u + y) r_n(u) du = (Γ(n/2)/2) π^{−n/2} 2^{−n/2} cosh(y)^{−n/2}` (Mathlib's `integral_rpow_mul_exp_neg_mul_rpow`).
- **`throatN_spectral_exp`**: `cosh(x)^{−n/2} = cN n ∫ e^{−ixt} |Γ(n/4 + it/2)|² dt`, `cN n = 2^{n/2}/(4πΓ(n/2))`.
- `integrable_pow_gN`, `gN_even`, **`fourier_wN`**, `thrN_eq_rpow`, `moment_fourier`; **`allrank_moments`**: `⟨e₀, Jʲ e₀⟩ = cN n ∫ tʲ |Γ(n/4 + it/2)|² dt` for
  every `n ≥ 1`; **`allrank_cut_gauss`**: the cut tower is that measure's Gauss rule; `rank_three_moments`.

**What it teaches.** The `n`-dimensional throat never needs the `n`-dimensional integral: the dilation acts on the radial line, and the
radial profile `v^{(n−1)/2}e^{−πv²}` carries the whole rank, since the factor `v^{(n−1)/2}` shifts the Mellin variable by `(n − 1)/2` and moves
the Gamma factor from `Γ(¼ + it/2)` to `Γ(n/4 + it/2)`. One constant, `2^{n/2}/(4πΓ(n/2))`, reproduces the four rungs found one by one today
(`√2/(4π√π)`, `1/2π`, `1/π`, `2/3π`) and the ladder's `16c/(n(n + 2))`. At every rank the tower, the throat, the Kerr factor's Gamma measure, its Gauss
nodes and its amplituhedron point are one object; the ranks `3 (mod 4)` that join 268 left open are closed. Checked at stdout at ranks
3, 7, 11, 13 with the absolute constant (rank 3: `1, 1.5, 9.75, 142.125` from both sides).
