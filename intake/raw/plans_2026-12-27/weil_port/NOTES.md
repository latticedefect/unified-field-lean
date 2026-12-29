# weil_port — AxiomMath/Weil compiled on our pin, to discharge the tree's `WeilConjecturesStatement`

Tom, 2026-12-27: "is ti avaliable?", "you can port it", "did you see what we already have", then "AxiomMath/Weil first / Port
the 980-file Weil copy to discharge the tree's WeilConjecturesStatement". Downloads approved for this port.

## What the tree already had

Searched first (`rg --no-ignore` over all of disk): `intake/raw/axiommath_weil/` (AxiomMath/Weil @ 27cdb20, 980 files, copied
2026-11-07); `intake/raw/axiommath_stacks/` (one Stacks file, `PositiveExponentialSums`, @ 012108f), moved raw to
`Vendor/Whole/Nov07/AxiommathStacks/PositiveExponentialSums.lean`; the GRR probe (`intake/raw/grothendieck_riemann_roch/
NOTES_rh-lean.md`: Stacks closure 15,245, 179 of 240 bottom modules compile at our pin); and four verbatim copies of the
LeanEval statement, universe-fixed to `Type`, each taken as a hypothesis `hW`:

| copy | file | consumers |
|---|---|---|
| `WeilConjecturesStatement` | `Vendor/Whole/Nov07/WeilPositivity/WeilStatement.lean` | — |
| `RHIntake.WeilDeligne.WeilConjecturesStatement` | `Vendor/Whole/Nov07/ESWeilFromWeil.lean` | `test_ramanujan_of_weil` |
| `RHIntake.PointCount.WeilConjecturesStatement` | `Vendor/Whole/Nov07/WeilDeligne/RamanujanFromPointCount.lean` | `test_ramanujan_of_pointCount`, `WireWeil.eichlerCorrespondence_of_weil_pointCount`, `…_of_tate_lefschetz` |
| `RHIntake.WeilKummer.WeilConjecturesStatement` | `Vendor/Whole/Nov07/WeilDeligne/ESWeilFromWeilKummer.lean` | `test_ramanujan_of_weil_kummer` |

The tree also has the curve case proved: `RH.P2M.WeilConjectures.weil_conjectures_curves` (used by
`WireWeil.eichlerCorrespondence_of_zeta_numerator`). The port gives every dimension `d`.

## What was copied

`Ports/AxiomWeil/` (lean_lib `«AxiomWeil»` in `lakefile.lean`): the import cone of `Weil.LeanEval.WeilConjectures`
(`LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, the LeanEval statement verbatim, `E : Type _`):

* 69 `Weil/*` modules from `intake/raw/axiommath_weil` (AxiomMath/Weil @ 27cdb20);
* 20,434 Stacks modules @ 012108f (19,988 `StacksFrontier`, 446 `StacksCore`, and `StacksCore.lean`), fetched by raw file
  (`closure.txt`, `MANIFEST.sha256` of 20,501 files as fetched); `LICENSE` Apache-2.0;
* `WeilPortMathlib/`: 17 Mathlib 16edf57 modules newer than our pin, copied whole as shims.

Scan (comments and strings stripped): no `sorry`, `admit`, `axiom`, `native_decide`.

## Pins

The port: Lean v4.34.0-rc2, Mathlib 16edf57 (2026-09-01). Ours: Lean v4.33.1, Mathlib 0df444a (2026-08-21). AxiomMath/Stacks has
no commit at our Mathlib: its first published commit (2026-11-04) is already at 16edf57. 663 Mathlib commits, 4,746 files lie
between the pins.

## Repairs, in passes (all scripted, idempotent, every edited line marked `-- PORT:`)

1. **Moved and new Mathlib modules** (`scripts/weil_port_edits.py`): 16 imports redirected to the module's old path, 17 new
   modules copied as `WeilPortMathlib.*` shims; 527 import lines in 508 files.
2. **Mechanical source changes** (`scripts/weil_port_source_edits.py`): Mathlib #42663 made `List.TFAE.out` 1-based between the
   pins (`h.out i j` there is `h.out (i-1) (j-1)` here), 1,237 lines; Lean v4.34 renamed `if_pos`/`if_neg`/`dif_pos`/`dif_neg`
   and `ite_cond_eq_true`… to `ite_eq_left`/… and `ite_eq_left_of_eq_true`…, 1,807 uses renamed back; three Mathlib renames
   (`Set.equivOfEq` = our `Equiv.setCongr`, `Set.orderIsoOfEq` = our `OrderIso.setCongr`, with `_apply`), 8 uses. The core
   renames are written back to the old names rather than defined again: `OAI.PortShim`, `GrhCompact/Lib/PortShimIte` and
   `AlpogeZeros.PortShim` already define them at the root, and a fourth copy would clash.
3. **Import closures** (`scripts/weil_port_imports.py`): Mathlib's own import graph changed between the pins, so a file sees, at
   16edf57, modules its imports do not reach here (e.g. `Topology.IsConstructible` was "unknown" although our Mathlib has it).
   For every file the visible Mathlib modules at both pins are computed (module system: `public import` re-exports) and a
   minimal set of the missing ones added as `public import … -- PORT: visible at 16edf57`: 6,689 lines in 1,688 files.
4. **Reducibility** (`scripts/weil_port_reducible.py`, list `reducibility_16edf57.tsv`): between the pins Mathlib made 112
   existing definitions reducible: 95 `@[implicit_reducible]` (`HomologicalComplex.eval`, `ShortComplex.map`, `Cat.of`,
   `Limits.pair`, `Over.forget`, `NatTrans.vcomp`, …), 1 `@[instance_reducible]`, 16 `def` → `abbrev` (`CosimplicialObject`
   and its whiskerings, `localCohomology.diagram`, `isCardinalPresentable`, `Ordinal.ToType`, …). The port's `rw`/`simp`/
   instance steps rely on them. `WeilPortMathlib/Reducible/<M>.lean` (49 files) sets them on our definitions (`set_option
   allowUnsafeReducibility true`), wired into every file that sees `M`. Test: `StacksCore.Algebra.Homology.ShortComplex.Exact`
   (under 8,934 modules) failed on a `rw` motive at implicit transparency and compiles with the one import, nothing else
   changed. The missing `Preadditive (CosimplicialObject C)` was the `abbrev` change.
5. **Backports** (`WeilPortMathlib/Backport/<path>.lean`, 59 modules, wired by name by `scripts/weil_port_backports.py`; names
   generated by `to_additive`/`to_dual`/`reassoc` and short dot-notation names are listed on `-- PORT-NAMES:` lines):
   declarations of 16edf57 files that our pin lacks, copied with their proofs, written by two agents (one for category
   theory and homology, one for the rest) from the lists `agentA.tsv`, `agentB.tsv` (CONFIRMED = reported missing by the
   build) and each checked clean. Names the tree already backports are re-exported, not restated: `OAI.PortShim`
   (`MvPolynomial.monomial_mul_monomial`, `Complex.isIntegral_I`), `AlpogeZeros` (`Ideal.mem_inertia`,
   `inertia_quotient`, …). Two signature changes are fixed at the call (`LinearMap.index_comp`: `f` implicit here).
6. **Instances** (`WeilPortMathlib/Instances/<M>.lean`, wired like pass 4): unnamed instances 16edf57 adds to existing modules,
   which no name scan finds: `IsGrothendieckAbelian X.Modules` (16edf57's `AlgebraicGeometry.Modules.Sheaf`; it gives
   `HasInjectiveResolutions X.Modules`).
7. **New modules seen transitively**: at 16edf57 Mathlib's own modules import some of the new ones (`Modules.Sheaf` imports
   `GrothendieckAxioms.SheafOfModules`), so pass 3 also adds the shim where the new module was visible: 1,281 imports.
   18 shims now (the agent added `Functor.KanExtension.AdjunctionPreserves`).
8. **By hand**, at the failing line, marked `-- PORT:`: the shims `Filtration.Basic` (category laws and `comm` proofs written
   out where `cat_disch` stops), `GrothendieckAxioms.PresheafOfModules` (the `HasSeparator` instance 16edf57 adds to
   `Presheaf.Generator`), `Galois.FullSubcategory` (our `hasFiberFunctor` wraps the functor in `Nonempty`).

Known signature changes not backportable (the name exists at both pins): `Functor.homologySequenceδ_naturality` (triangles
explicit here), `DerivedCategory.singleFunctorIsoCompQ` (the identity at 16edf57, not here).

## Build

Inside `scripts/memguard.sh` at lake's width (`BATCH=1 sh scripts/memguard.sh 1500 0 7200 sh scripts/lean_queue.sh
Weil.LeanEval.WeilConjectures`), one log per round.

| round | log | state |
|---|---|---|
| 1 | `build_r1.log` | before passes 2–4: 370 modules failing, 15,708 of 20,518 blocked; stopped at 21,482 jobs when the app quit |
| 2 | `build_r2.log` | after 2–3: 117 failing at 11,852 jobs; stopped to take pass 4 |
| 3 | `build_r3.log` | after 2–4: 153 failing at 15,051 jobs; the Mac ran out of memory (the build at lake's width plus two agents' LSP workers plus another session's 8.7 GB worker; Tom: "sorry oom"). Since then the build runs alone and agents only between rounds |
| 4 | `build_r4.log` | after 2–8: 58 failing at 17,214 of 17,330 jobs, 4,257 port modules built in all; stopped to write the curve join (below) |
| 5 | `build_r5.log` | the same sources, run alone: 19 modules failing on their own errors, 16,049 of 20,628 behind them; the shim `Logic.Equiv.Sigma` (under 16,038, wired into 899 files by pass 7) lacked the import of its backport `Equiv.subtypeSigmaEquivSigma`, fixed by hand. The other 18 repaired by two agents, build stopped (proofs only, each `-- PORT:`; no statement changed): `simp` not firing `ShortComplex.map`/`mapHomologicalComplex`/`comp_id` lemmas closed by `erw`, explicit `Category.comp_id`/`id_comp`, `dsimp [ShortComplex.map]`; 16edf57's `IsIso (homologyMap φ i)` instances backported (`Backport/Algebra/Homology/ShortComplex/HomologicalComplex`); `AdicCompletion.map` is a linear map at 16edf57 and a function here, so `adicCompletionTensorMap`'s body builds that linear map inline (type unchanged) |
| 6 | `build_r6.log` | after the 18 repairs, alone, at the old one-hour cap (exit 124): 2,186 modules built, 131 failing. `scripts/lean_queue.sh` now takes `BATCHLIMIT` (commit 2694eac48), and from round 7 the build runs alongside the repair agents (Tom: "I feel its faster to continue to build whatever you can"), watched for available memory under 5 GB |
| 7 | `build_r7.log` | 883 built, 133 failing; the 131 of round 6 repaired meanwhile by two agents (`repair_r6_A.txt`, `repair_r6_B.txt`) |
| 8 | `build_r8.log` | 783 built (9,183 port oleans), 64 failing; largest Lean process 35 GB (`AbelianInverseImageForget`'s kernel check) |
| 9 | `build_r9.log` | 352 built (9,533), 58 failing; three agents on `repair_r8_A.txt`, `repair_r8_B.txt` and `AbelianInverseImageForget` |
| 10 | `build_r10.log` | 2,146 built (11,855 port modules built and current), 52 failing, 8,716 modules behind them; lowest available memory 8.2 GB |
| 11 | `build_r11.log` | after pass 9 on round 10 and pass 10; three agents on `repair_r10_A/B/C.txt` (43 proof failures; the other 9 were timeouts only) |
| 12 | `build_r12.log` | 116 built, 48 failing; heartbeats on round 11 (2 kernel timeouts); `PositiveExponentialSums` now re-exports the tree's identical `Vendor/Whole/Nov07/AxiommathStacks/PositiveExponentialSums.lean` (no rebuild: nothing above it was built) |
| 13 | `build_r13.log` | 995 built: the homology agent's repairs opened the derived-category cone; 59 failing (20 already repaired during the round, 4 timeouts only), 7,501 behind them |
| 14 | `build_r14.log` | 79 built (12,709 port oleans); every round-10 repair (43 files and `GlobalSectionsAffineCase`) compiled; 44 failing, 40 on the round-13 lists `repair_r13_A.txt`, `repair_r13_B.txt` (and four ring-theory files to the third agent), 4 new |
| 15 | `build_r15.log` | 1,116 built (13,862 port oleans); 73 failing, 35 new (`repair_r15_A/B/C.txt`) |
| 16 | `build_r16.log` | 319 built (14,190); 49 failing, 13 new (`repair_r16_A/B.txt`), 5,927 behind them |
| 17 | `build_r17.log` | 721 built (14,942); 56 failing, 17 new (`repair_r17_A/B.txt`), 5,092 behind them; 26 of the 56 repaired during the round |
| 18 | `build_r18.log` | 374 built (15,200 port oleans); 32 failing, 4,854 behind them |
| 19 | `build_r19.log` | 1,725 built (17,019); 38 failing, 2,926 behind them |
| 20 | `build_r20.log` | 202 built (17,235); 46 failing (30 already repaired), 2,691 behind them |
| 21 | `build_r21.log` | 51 built (17,292); 41 failing, 2,635 behind them |
| 22 | `build_r22.log` | 469 built (17,781 of 20,649); 39 failing, 2,145 behind them |
| 23 | `build_r23.log` | stopped at the wrap-up (Tom: "lets wrap up please and commit") |
| 24 | `build_r24.log` | two files of the closure had never been fetched: `StacksFrontier/Topology/Stratification/RefineConstructible.lean` (Stacks 09Y4, at Stacks @ 012108f, 1,068 modules above it) and `Weil/RingTheory/PowerSeries/Inverse.lean` (copied from `intake/raw/axiommath_weil`); passes 1–5 run on both. 1,020 built; 30 failing, every one with a repair agent (`repair_r23_A/B/C.txt` and four new); stopped when the repair session hit its usage limit and then by the Mac's reboot (a system update, 16:55) |
| 24′ | `front_r24.log` | round 24's repaired files compiled on their own, two per `lake build`: 28 of 28 built |
| 25a | `build_r25a.log` | the 1,008 modules above them that wait on none of the five files still under repair: 338 built, no failure; stopped by the reboot |
| 25c | `build_r25c.log` | the same 1,008, bottom-up, at most two compiles at a time (`scripts/weil_port_pairs.py`; Tom: "careful of OOM its 48gb machine") |
| 25d | `build_r25d.log` | `EtaDerivedAffineComparison`, `LerayEdgeInjective` (agent B) compile; 25c had built 118 and found 2 failures, stopped to release them |
| 25e | `build_r25e.log` | 149 built, 1 failure (`AffineSpecBaseChange`); stopped to release agent B's next four |
| 25f | `build_r25f.log` | `InductiveSteps`, `DegreeZero`, `Additivity`, `AffineSpecBaseChange` (agent B) compile |
| 25g | `build_r25g.log` | two held (`AffinePullbackComparisonCocycle`, `AbelianBaseChangeQuasiIso`): 201 built, 5 failures, all repaired by agent B; the held three repaired by agent A |
| 25h | `build_r25h.log` | nothing held: 1,232 to build toward `Weil.LeanEval.WeilConjectures`, two at a time |
| 25i | `build_r25i.log` | AffineSpecComposition held: 42 built; stopped when agent B's repair of it checked clean |
| 25j | `build_r25j.log` | nothing held: 242 built, 10 failures, all repaired |
| 25k | `build_r25k.log` | 463 built, 11 failures, all repaired; the runner died on a system file-table overflow (Errno 23) |
| 25l | `build_r25l.log` | ~40 spurious `bad import` failures from a second file-table overflow; `probe_r25l.log` shows the module builds alone |
| 25m | `build_r25m.log` | `weil_port_pairs.py` retries a lake call after a file-table overflow: 136 built, 1 failure (CompactSupportSheafCohomologyLinear, repaired) |
| 25n | `build_r25n.log` | the last 18: **`Weil.LeanEval.WeilConjectures` compiles**, 0 failures |

**State at the wrap-up, 2026-12-28.** 17,781 of the 20,649 port modules compile on our pin; `Weil.LeanEval.WeilConjectures`
does not yet. The 39 failing files of round 22 and their repair lists are `repair_r19_*`–`repair_r22_*`; the homology agent
had finished `repair_r20_A`, `repair_r21_A` (round 23 untested) and was on `repair_r22_A`; the sites agent was on
`repair_r18_B`/`repair_r19_B`; the ring-theory agent on `repair_r19_C`. The three were stopped mid-file: the files they had open
(e.g. `ProperBaseChange/ModuleBaseChangeMap`, `Constructions/ProjChartGradedThetaChartHom`,
`Duality/TwistedInverseImage/DerivedPullbackUnitLawsOfRingedSpace`) may carry a partial repair; the next build round shows them.
To resume: rerun `scripts/weil_port_heartbeats.py` on the newest log, build the next round, hand the new failures to repair
agents by area. The commonest causes now: our pin's `DerivedCategory.singleFunctor` (through `Qh`, `singleFunctorsPostcompQIso`
with identity components) unfolds only at default transparency; `implicit_reducible` definitions (`Triangle.mk`,
`mapHomologicalComplex`, `Hom.isoOfComponents`) whose `@[simps]` lemmas `simp` skips; `moduleSpecΓFunctor`/`fromTildeΓ` typed
on `Spec (.of ↑R)`. `set_option backward.isDefEq.respectTransparency false in` was accepted on a few declarations (an
elaboration setting; the kernel checks the proofs); each carries `-- PORT:`.

**What waits on it.** `Vendor/Whole/Dec28/WeilDischarge/WeilDischarge.lean` (the three statement copies and the five consumers
from `weil_conjectures`, not in `Vendor.lean` until the port compiles); the `hW` hypothesis of `RH.GLnPolarized.WeilRoots`,
`RH.HurwitzWeil`, `RH.PotentialJoin`; and Stacks' `LAdicSheaf.weightBound`, the Weil II input of `RH.TauSheaf.Sym10Sheaf`.

**Settings and notes from the repairs of rounds 13–16** (each `-- PORT:`): `set_option backward.isDefEq.respectTransparency false in`
on one theorem (`ExactPlusSingleCompatible.mapDerivedCategorySingleFunctor_comp_inv_app`), an elaboration setting like the
heartbeat budgets, the kernel checks the proof; `set_option maxRecDepth 4096` on one lemma (`UniversalEffectiveEpi`);
`DerivedIndexing.SingleDegreeUnit` closes by `rfl`, both sides being identities by definition on our pin (our
`DerivedCategory.singleFunctors` is defined differently from 16edf57's), so the lemma holds here and carries nothing; named
implicits added to five statements where our pin could not infer them (`(R := CommRingCat.of R)` on `moduleSpecΓFunctor`/
`fromTildeΓ` in `Divisors.Norm.Basic` and `FittingRank.Basic`, `(L := DerivedCategory.Qh)` in `SupportedSectionsSheafTriangle`),
the elaborated types unchanged. New: `WeilPortMathlib/Instances/AlgebraicGeometry/Modules/Tilde.lean` (quasicoherence of
`tilde.functor R` over `Spec R` and two compatibility instances by `rfl`: on our pin `moduleSpecΓFunctor`, `fromTildeΓ`,
`tilde.functor` live on `Spec (.of ↑R)`), `WeilPortMathlib/Backport/Algebra/Order/GroupWithZero/Canonical.lean` (re-exports the
`WithZero.exp` iff lemmas of `Ports/AlpogeP05/AlpogeP05/Backport/WithZeroExp.lean`), `Subtype.subsingleton_iff` backported.

**What the agents' repairs were** (proofs only, each `-- PORT:`, no statement changed), by kind:
- (rounds 25) the `tilde.functor`/`fromTildeΓ` spelling clash, solved by typing the counit on one side (`let ε : … := fromTildeΓNatTrans.app _`) or, in `EtaDerivedAffineComparison`, by stating the complex iso over arbitrary functors (`mapComplexIsoOfCounit`); on our pin `reassoc_of%` can leave a lemma unassociated, so its pattern never matches: spell out `Category.assoc` with an explicit first argument; a kernel timeout on the abstract `isIso_Q_map_comp_of_isIso_derivedBaseChange` is avoided by using the étale `Qh` form proved in `AbelianBaseChangeResolution` by name;
- the `@[simps]` lemmas of the definitions pass 4 makes reducible are skipped by `dsimp` here: `dsimp [ShortComplex.map]`,
  `erw`, `exact Category.comp_id _`, `rfl`;
- signatures that changed with the name kept: `Functor.homologySequenceδ_naturality` (`T T'` explicit here),
  `List.tfae_of_forall` (`(l := _)`), `isIntegral_algebraMap_iff` (takes the injectivity), `LinearMap.index_comp`;
  `Discrete` morphisms are `ULift (PLift _)` here (`⟨⟨h⟩⟩`); `not_imp` is ambiguous (`_root_.not_imp`);
- `tilde.functor`, `fromTildeΓ`, `moduleSpecΓFunctor` need `(R := CommRingCat.of R)` and their instances by name;
  `AdicCompletion.map`, `LinearMap.reduceModIdeal` built inline as linear maps;
- an `=` of Hom types equal only up to `ModuleCat.of` in a subtype: one side ascribed, `(x :)` (`Adequate.BaseChange`);
- `AbelianInverseImageForget` (678 modules above it) split into two private steps,
  `forget_externalSheaf_mapCommGrp_steps` and `forget_map_comparison_aux`, the second with `maxHeartbeats 4000000`;
- `InternalHom` takes 16edf57's `isLeftAdjoint_of_preservesColimits_of_isSeparating` under a new name `…_univ` (our
  lemma of that name has another universe signature);
- 16edf57's `Infinite`/`Countable`/`Small` instances for `R[M]` (`WeilPortMathlib/Instances/Algebra/MonoidAlgebra/Cardinal`).

9. **Heartbeats** (`scripts/weil_port_heartbeats.py <log>`): every `(deterministic) timeout`, at elaboration or in the kernel,
   gets `set_option maxHeartbeats 800000 in` (or `synthInstance.maxHeartbeats 80000`) on the one declaration, `-- PORT:
   heartbeats`; a declaration that times out again under such a budget moves up one step (800000, 1600000, 4000000; 80000,
   200000), and past the last it is a proof repair. A budget the authors wrote is never changed. Round 8: 10 declarations in
   8 files; round 10: 11 in 10. Resource settings only: nothing is assumed.
10. **Simp tags** (`WeilPortMathlib/Attributes/<M>.lean`, wired like pass 6 into files not yet built, so nothing compiled
    rebuilds; 720 imports into 315 files, with the pass 4 and 6 imports those files lacked): lemmas 16edf57 tags `@[simp]`
    and our pin does not, which the port's `simp` calls use unnamed: `iSup_of_empty'`, `iInf_of_isEmpty`,
    `Set.image_insert_eq`, `List.tfae_cons_of_mem`, `exteriorPower.finrank_eq`, `Circle.norm_coe`,
    `ContinuousLinearMap.coe_le_coe_iff`, `SSet.yonedaEquiv_symm_app_objEquiv_symm`, `birkhoffSum_zero`/`_one`,
    `birkhoffAverage_zero`/`_one`, `Rat.padicValuation_cast`, `Cardinal.mk_Iio_lt` (the eleven files checked together on
    our pin, clean).

**Why the cone is 20,000 modules** (counted from the import graph with the shims, 2026-12-28; Tom: "how do we we need 20000
modules just for this one thing", "you sure or just what you think"). Measured: `Weil.LeanEval.WeilConjectures` imports
20,635 modules; the Grothendieck trace formula alone (`LAdicTraceFormulaFinal`) 17,900; Stacks' `LAdicSheaf.weightBound`
20,491; `RankinTraceFormula` 2,838. Read: Rankin's bound `norm_le_of_satisfiesFrobeniusTraceFormula` (Weil II, Lemme 1.5.2)
takes the Frobenius trace formula for every `τ^{⊗2i}` (`htf`) and the weight bound on the coinvariants (`hcoinv`) as
hypotheses, and those are what the 17,900-module trace formula proves: the Rankin route is shorter only as a conditional
statement. Not measured: how many of the 20,635 modules hold a declaration the proof uses. That is counted once the cone
compiles, by walking `weil_conjectures`'s constants through the oleans.

**The curve case is in the tree without this port** (Tom, mid-port: "did you even try and wire and solve"): every consumer of
`WeilConjecturesStatement` uses it only for curves, and `Vendor/Whole/Dec27/WeilCurves/WeilCurves.lean` (commit 5ca644781,
joins §131) proves that case, for projective curves, from the tree's `RH.P2M.WeilConjectures.weil_conjectures_curves`. This port
then adds dimension `d ≥ 2` and proper (not only projective) varieties. Tom: "Finish the port".


**State, 2026-12-28 23:41.** `Weil.LeanEval.WeilConjectures` and its whole cone (19,587 modules) compile on our pin;
`LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures` prints `propext, Classical.choice, Quot.sound`
(`Vendor/Whole/Dec28/WeilDischarge/Axioms/WeilDischarge.lean`, `discharge_build.log`). Repairs of rounds 25h-25n, by kind
(proofs only, each `-- PORT:`): arguments unification no longer finds, named (`quotientCompQhIso`'s category and complex,
`ΓNatIsoSheafSections`'s site, `Iso.hom_inv_id_app`'s iso and object, the ring of `moduleSpecΓFunctor`/`fromTildeΓ`,
`Plus.Qh`'s object); instances supplied (`Additive`/`PreservesZeroMorphisms` over `Abelian.toPreadditive`, `IsTorsionFree`,
`LocallyOfFiniteType` of a closed immersion, `Injective` of injective-object terms); `simpa` split where its closing check
fails on Hom-type spelling; `homologySequenceδ_naturality` given `T T'`; `@[simps]` lemmas skipped by `dsimp` unfolded by
hand; the overlapping-instances linter switched off where it times out; heartbeat budgets in TwistNegOneTrace (six at
800000) and BaseChangeStacking (one at 4000000, a kernel check). Name clashes with the tree, found by the discharge:
`AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected` (the tree's Prove2me file, reached through WireWeil)
and root `reprMap` (`Ports/GrhCompact/Lib/Cohomology/Etale/Defs.lean`); so WeilDischarge stays out of `Vendor.lean`.

**State, 2026-12-29.** Both heartbeat budgets of round 25n are gone, each replaced by its cause (Tom: "fix the two cheap
budgets"). One cause in both: at our pin Lean's defeq check does not compare the arguments of a projection application, so
when the same object is spelled two ways it unfolds the structure under the projection. TwistNegOneTrace (commit
bf481c2c9): the stalk of `(twistNegOne fX hF).level n` was unfolded down to the internal Hom `Stacks.Kummer.twistNegOneModule`;
`twistNegOneModule` locally irreducible in section Twist (semireducible in the two proofs that read its sections), the last
`mapIso` of `twistNegOneStalkIso` with its objects named, a variable-sheaf germ lemma; under 100000 heartbeats, all 40
declarations hash equal to the budgeted build. BaseChangeStacking (commit df0941743): the kernel compared
`(derivedPushforwardSquareIso ..).hom.app` at two spellings of one object (`NatTrans.app` is a projection); a local `rfl`
lemma `ef'` and `Iso.app_hom` in the simp set make them syntactically equal. Round 25o (`weil_port_pairs.py --above
TwistNegOneTrace`, `build_r25o.log`): the 47 modules above rebuilt, 0 failed, up to `Weil.LeanEval.WeilConjectures`. The port
still has 54 budgets added by the repair passes (`-- PORT: heartbeats`, mostly 800000), not yet examined for the same cause;
AxiomMath's own budgets are unchanged.
