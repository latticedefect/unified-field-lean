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
- Each is a hypothesis of 24 to 27 theorems. Among them: `RH.FLTRamanujan.Levels.ramanujan_every_level`,
  `RH.GluedGenus.ramanujan_ssGenus`, `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt`,
  `RH.CdData.brandt_ramanujan_of_flt_of_definite`, `RH.CdBalance.cd_ss_shtuka_ramanujan`, `RH.ShtukaRungs.shtuka_rungs`.
- `RH.OggShtuka.DeuringEvery` (`Vendor/Whole/Dec14/OggShtuka/OggDeuring.lean:43`) is an `abbrev` for the first Deuring input.
- Upstream they are proved without `sorry`: 4,040 of FLT's 29,511 theorems (`brandt_ramanujan/NOTES.md`, `scratch/flt18.py`,
  2026-12-17, not rerun). They are at our Mathlib pin on Prove2me (`0df444a`), so no toolchain repair is needed.
- The proofs are not in the tree. The closure is 7,698 files, about 50 GB built (`dag/plans/2026-11-19_flt_brandt_two_agents.md`
  §1). Tom's word of 2026-11-19 was "Statements only (20 files)". Track 1 of that plan, bringing the proofs in, is still
  decision 1 for Tom.
- Not checked: whether `RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order) follows
  from the two Deuring inputs. The class-set bijection reaches every supersingular `W` from `X₀` by a kernel-ideal isogeny,
  which suggests that it does.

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
- The one piece with content is an OpenAI `GaugeGroup` whose `image` is `SU(N)` inside `U(N)`. Its field `generates` needs
  `X ∈ 𝔰𝔲(N)` iff `exp(tX) ∈ SU(N)` for every `t`. No such instance was found in the submission (`specialUnitaryGroup` occurs
  only in a comment of `checks/ImportedAFGauge.lean`).
- Size:
  - `PublicWilson`'s cone is 2 local modules and `YM.Wilson.Law`'s is 6, over Mathlib alone.
  - The submission is on Lean `v4.32.0` (ours is `v4.33.1`).
  - Of the submission, only `Nonnegative` and `Kolmogorov` are in the tree.
- This bridge is the law only. Reaching `YMReview.Acceptance.combined_acceptance` also goes through their family and its
  scaling limit (`WilsonBridge.lean`, 48 modules).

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
2. RH, GRH, ERH and `GainLowerBound` applied to the 44 + 5 + 9 + 7 statements about objects (section 4). One line each.
3. The lattice-law bridge from `StatementsV3` to `YangMills.wilsonLaw` on the reviewers' template, with `SU(N)` as a
   `GaugeGroup` (section 3). About 8 of OpenAI's modules and one file.
4. The explicit formula for `hecke_touch`: the closure of three outside modules, then the prime-sum chain into the tree
   (section 5).
5. The Fermat tree's proofs of the 25 inputs (section 1). It reverses "Statements only" and is about 50 GB built, so it is
   Tom's decision.
