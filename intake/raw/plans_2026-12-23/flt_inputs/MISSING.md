# The 24 FLT inputs: what is proved here, and what is missing for each (2026-12-23)

Tom: "we should have most of it already if you search". Scope: the 24 propositions `RHIntake.FLTInputs.<Stem>`
(`Definitions/Def_U64_*`, `Vendor/Whole/Nov19/FltRamanujan/ModularCurve_ssPlaces_nonempty.lean`).

**Terms.** *Held* means a file `S_<name>.lean` or `Sol_<name>.lean` without `sorry` is on disk (`scratch/count_held.py`,
`scratch/held_and_missing.json`, matched by file name). A held file may still import something missing. *Missing* means
no such file is on disk. When the lists below were written none of the 16 open inputs had its own upstream proof file on
disk, so their import lines were unknown; they are now fetched (last section), and the closures there replace the (C) lists. The lists below are of three kinds:

- **(S)** the statement's own hypotheses and instances, read from the Lean;
- **(T)** a door in this tree that takes the input apart, read from the Lean;
- **(C)** candidates: upstream names that `../../plans_2026-11-19/flt_ramanujan/scratch/crawl.log` fetched right after the
  input in its depth-first walk (new nodes below the input), or names that share its stem. None of them is established
  as an import of the input.

## Proved here: 24 of 24, each a theorem with exactly the input's type and no hypothesis

Axioms are in `axioms.out` (`lake env lean Axioms.lean`). Each line reads `[propext, Classical.choice, Quot.sound]`.
Each module was built with `lake build Vendor.Whole.Dec23.FltInputs.<Name>`.

| input | theorem | file | from |
|---|---|---|---|
| `ValuationSubring_isAlgClosed_residueField_of_isAlgClosed` | `RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed` | `Vendor/Whole/Dec23/FltInputs/ResidueFields.lean` | Mathlib; the argument of OpenAI's `residue_closed` |
| `ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat` | `RH.FltInputs.valuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat` | same | Mathlib (primitive part of an integer polynomial, reduced mod `p`) |
| `ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure` | `RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure` | `.../FrobeniusPlace.lean` | grh-compact: `exists_rat_place_of_prime`, `FinPlace.isPlaceOver_placeOver`, `IsPlaceOver.exists_isFrob` (compiled; `Ω` is `AlgebraicClosure ℚ`) |
| `AlgebraicCurve_Divisor_correspondence_single` | `RH.FltInputs.algebraicCurve_divisor_correspondence_single` | `.../CorrespondenceSingle.lean` | `Vendor/FLT` `Divisor.pullbackAlong_single`, `pushforwardAlong_single` |
| `ModularCurve_heckeAlphaCIntegral_unconditional` | `RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional` | `.../DegeneracyIntegral.lean` | `Vendor/FLT` `nonempty_modularPolynomialData`, `ModularPolynomialData.eval_jqNModC_mul_eq_zero` |
| `ModularCurve_heckeBetaCIntegral_unconditional` | `RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional` | same | the same, with `transcendental_jqModC` and `transcendental_jqNModC` |
| `ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof` | `RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof` | `.../PrincipalRoof.lean` | `Vendor/FLT` `isSeparable_jqNModC_of_natCast_ne_zero`; `Vendor/P2M` `hasPrincipalDivisors_of_transcendental_of_isSeparable` |
| `ModularCurve_ssPlaces_finite` | `RH.FltInputs.modularCurve_ssPlaces_finite` | `.../FromFlt.lean` | the Fermat tree's `ModularCurve.ssPlaces_finite`, built in `Vendor/FLT` (last section) |
| `ModularCurve_ssPlaces_nonempty` | `RH.FltInputs.modularCurve_ssPlaces_nonempty` | same | its `ModularCurve.ssPlaces_nonempty` |
| `ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces` | `RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces` | same | its `ModularCurve.one_le_placeWidthChar_of_mem_ssPlaces` |
| `ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar` | `RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar` | same | its `ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar` |
| `ModularCurve_heckeOperatorsCommuteBar` | `RH.FltInputs.modularCurve_heckeOperatorsCommuteBar` | `.../FromFlt.lean` | its `ModularCurve.heckeOperatorsCommuteBar` |
| `ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` | `RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` | same | its `ModularCurve.qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` |
| `ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt` | `RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt` | `.../FromFlt.lean` | its `ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt` |
| `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` | `RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` | `.../FromFlt.lean` | its `CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` |
| `ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime` | `RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime` | `.../FromFlt.lean` | its `ModularCurve.placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime` |
| `ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` | `RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` | `.../FromFlt.lean` | its `ModularCurve.placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` |
| `WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` | `RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` | `.../FromFlt.lean` | its `WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` |
| `ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` | `RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` | `.../FromFlt.lean` | its `ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` |
| `ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` | `RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` | `.../FromFlt.lean` | its `ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` |
| `ModularCurve_frobeniusQuadratic_JZero` | `RH.FltInputs.modularCurve_frobeniusQuadratic_JZero` | `.../FromFlt.lean` | its `ModularCurve.frobeniusQuadratic_JZero` (Eichler–Shimura) |
| `ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` | `RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` | `.../FromFlt.lean` | its `ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` (Weil) |
| `ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` | `RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` | `.../FromFlt.lean` | its `ModularCurve.exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` (the toric part) |
| `ModularCurve_kroneckerCongruence` (already in the tree) | `RH.KroneckerVanishing.modularCurve_kroneckerCongruence` | `Vendor/Whole/Dec18/TurokCmHartnollMp/KroneckerDoors.lean:21` | the tree |

## Open: none

All 16 that were open are now proved (table above). `RH.FltInputs.ramanujan_every_level` (`EveryLevel.lean`) supplies
the nineteen of them that `RH.FLTRamanujan.Levels.ramanujan_every_level_vendored` takes, so that theorem holds with no FLT
hypothesis. The lists below are what was recorded for each while it was open.

### Deuring and Čerednik–Drinfeld

**1. `WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`** (Deuring: every maximal order
of the definite algebra ramified at `q` is `End` of a supersingular curve).
- The upstream name is not in the Nov 19 crawl. It came from the Nov 16 GitHub cache, which is gone, so its closure is
  unknown.
- (T) `RH.OggShtuka.DeuringEvery` is an `abbrev` for it (`Vendor/Whole/Dec14/OggShtuka/OggDeuring.lean`).
  `Vendor/Whole/Dec23/DeuringBridge` uses it as a hypothesis (`deuringEnd_of_flt`, `deuringFrobenius_of_flt`) and does
  not prove it.
- The tree has the other direction (`deuringEnd_every_prime`, conditional on it), maximal orders in every `ℍ[ℚ,a,b]`
  (`exists_isMaximalOrder`), explicit supersingular curves at `q ≡ 3 mod 4` and `q ≡ 2 mod 3`
  (`EpochSupersingular.lean`), and 10 held `IsMaximalOrder` lemmas in `Vendor/FLT`.
- Missing: the construction of a curve for an arbitrary maximal order. That is the Deuring correspondence: an ideal
  class gives an isogeny from a fixed supersingular `X₀`. No candidate upstream name was found.

**2. `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`**.
- Not in the Nov 19 crawl; closure unknown.
- (S) It needs `Fintype (ssPlaces q' 1 κ)` (input 9). Its `hα hβ` are bound inside its conclusion, and
  `DegeneracyIntegral.lean` now supplies them.
- Held in `Vendor/FLT`: `CerednikDrinfeld.exists_kernelIdealSet_eq_star_smul_ofFiniteIdele`,
  `exists_injective_mem_rationalHomSet_kernelIdealSet_eq_nrd_dvd`,
  `exists_kernelIdealSet_realisation_isAddCyclic_ker_of_inf_conjByFiniteIdele`,
  `WeierstrassCurve.exists_mem_rationalHomSet_ker_eq_and_forall_comp_and_kernelIdealSet_eq`,
  `exists_quotient_dualPair_kernelIdealSet_comp_eq`. In the tree: `Vendor/Whole/Dec15/CdData` (finite class sets,
  `mem_ssJSet_of_isogeny`, `exists_ssPlace_of_moduliPlace_one`).
- (C) missing: `CerednikDrinfeld.classSet_mk_eq_iff_nonempty_variableChange_of_kernelIdealSet`,
  `exists_mem_rationalHomSet_comp_eq_id_forall_mem_ker_of_image_kernelIdealSet_eq_image_mul`,
  `exists_units_image_kernelIdealSet_eq_image_mul_of_exists_variableChange`.

### Supersingular places and widths

**3. `ModularCurve_ssPlaces_finite`**: proved, `RH.FltInputs.modularCurve_ssPlaces_finite` (`FromFlt.lean`), from the Fermat tree's own proof built in `Vendor/FLT`.

**4. `ModularCurve_ssPlaces_nonempty`**: proved, `RH.FltInputs.modularCurve_ssPlaces_nonempty` (`FromFlt.lean`), from the Fermat tree's own proof built in `Vendor/FLT`.

**5. `ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces`**: proved, `RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces` (`FromFlt.lean`), from the Fermat tree's own proof built in `Vendor/FLT`.

**6. `ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime`** and
**7. `…heckeBetaC_heckeAlphaC_single_apply_eq_of_prime`** (the width balance).
- (S) Their `HasPrincipalDivisors` instance and their `hα hβ` are now theorems here (`PrincipalRoof.lean`,
  `DegeneracyIntegral.lean`).
- Neither follows from the other, as I read the statements over `K = K̄` (inference, not Lean): `f = 1` at rational
  places, so 6 compares `e(α)`-sums and 7 compares an `e(β)`-sum with an `e(α)`-sum.
- (C) for 6: `placeWidthChar_restrictAlong_mul_ramificationIndexAlong_heckeAlphaC_heckeBetaC_cross_of_prime`,
  `ord_jGeomGen_sub_algebraMap_eq_one_of_evalAt_eq`, `WeierstrassCurve.natCard_fibre_dvd_jWidth_of_variableChange_orbitMap`,
  `card_stabilizer_variableChange_eq_two_mul_jWidth`.
- (C) for 7: the `ModularCurve.PlaceSpecialization.*` family (`mapDomain_reduceFst_heckeDivBar_single_apply_eq_correspondence_of_ne`,
  `exists_placeSpecialization_prolongationTuple_isModel_regularityLaw_nodeValueLaw_orderLawFixed`, …). All missing.

### `J₀(N)`: Hecke, Galois, Eichler–Shimura, the toric part

**8. `ModularCurve_heckeOperatorsCommuteBar`**: proved, `RH.FltInputs.modularCurve_heckeOperatorsCommuteBar` (`FromFlt.lean`), from the Fermat tree's own proof built in `Vendor/FLT`.

**9. `ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar`**: proved, `RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar` (`FromFlt.lean`), from the Fermat tree's own proof built in `Vendor/FLT`.

**10. `ModularCurve_frobeniusQuadratic_JZero`** (Eichler–Shimura).
- (T) `RH.MixedEichlerShimura.frobeniusQuadratic_JZero_of_specialFibreData`
  (`Vendor/Whole/Dec14/MixedEichlerShimura/JZeroJoin.lean:73`) reduces it to `Nonempty (SpecialFibreData N p ℓ A)` at
  every good `ℓ`. The fields of that bundle:
  - `IsCurveOver` of `modularFunctionFieldC` mod `ℓ`;
  - `HeckeInputsAlong` (`hα`, `hβ`, `principal`, `hFI`, `hfin`, `hN` over `ℚ̄`; these are not the char-`ℓ` lemmas proved
    here);
  - `LaurentReductionInputs`;
  - `PlaceCongruence` (proved at `N = 1`: `PlaceCongruenceOne.lean:528`);
  - `frobenius_comm`;
  - `injective_torsion`.
- Also `frobeniusQuadratic_JZero_of_reduction (hR : JZeroReduction)`.
- The tree supplies `KroneckerCongruence` and the residue fields (proved here). The reduction-of-places fields are
  missing (no candidate held).
- OpenAI's `XL/Fiber/Glacier/Case.lean:31` (`es`) is an Eichler–Shimura relation up to a constant `b`. It is not
  compiled here, and its objects are not `JZero`.

**11. `ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`** (the toric part).
- A seed; closure unknown.
- (S) `KroneckerCongruence` (proved), `hlegs` (proved here: `DegeneracyIntegral.lean`), `Fintype (ssPlaces …)`
  (input 3).
- (C) missing: `PlaceSpecialization.exists_heckeModule_componentGroup_toricMonodromyPart_mem_of_isModel`,
  `exists_mem_toricMonodromyPart_sp_eq_of_toPic0Pair_eq_zero_of_isModel`,
  `CerednikDrinfeld.exists_cartierAnchors_degeneracyDuality_jZero_ssPlaces_correspondence_arithFrobC_restrictAlong_placeWidthChar`.
- Search for toric / character group / Raynaud / Néron / component group in the tree, `Ports/OpenaiErh`, grh-compact:
  no hit.

### Weil for `X_H` mod `ℓ` and the reduction

**12. `ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt`** (Weil).
- A seed. The curve-level theorem is on disk under another name, for any curve `F` over `K = K̄` with a model `F₀` over
  a finite `k` (`hgen : K·F₀ = F`, `φ` the `k`-Frobenius):
  - `AlgebraicCurve.exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension`: a monic `P`,
    `deg = 2g`, `P(0) = q^g`, point counts. Its closure on disk is 138 files, 0 missing, 3 unbuilt (in
    `intake/raw/prove2me_fetch`).
  - `AlgebraicCurve.norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq`: roots of norm `√q`. Built in
    `Vendor/P2M` (closure 140, all built).
  - `AlgebraicCurve.isPrincipal_aeval_pushforwardAlong_torsion_of_natCard_fixedPoints_restrictAlong_eq`: `P(φ_*)` kills
    the `ℓ`-power torsion. Closure 1,373 files, 0 missing, 1,120 unbuilt in `intake/raw/prove2me_fetch`.
  - `Pic0.exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius`: 152, 0 missing, 12
    unbuilt.
- Missing is the bridge to `F = qExpFunctionFieldC K Γ`, none of it on disk by name:
  - `F₀ = qExpFunctionFieldC (ZMod p) Γ` with the coefficient map;
  - `IsCurveOver` for both;
  - `hfg`, `hgen`;
  - `φ = qExpand p` as the `K`-Frobenius;
  - `qExpFrobeniusPushforwardModL K Γ p` as `φ_*` on `Pic⁰`.
- Also missing: building the 1,120 unbuilt modules (beyond the 4-module bound of one build).
- (C) missing: `ModularCurve.qExpFrobeniusPullbackModL_qExpFrobeniusPushforwardModL_of_transcendental`,
  `genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd`.
- `WeilConjectures.weil_conjectures_curves` (`Vendor/P2M`, built) is the scheme form, over `k` finite, and is not joined
  to `AlgebraicCurve.Pic0`.

**13. `ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd`**,
**14. `ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt`** (proved, `FromFlt.lean`; the notes below are for 13 and 15),
**15. `ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero`**.
- Seeds; closures unknown.
- (S) `reductionQExpModL` is `laurentReduction`, a `dif` on `LaurentReductionInputs`: a place map `r` with
  `deg (r P) = deg P` and the integral principal divisors generating. These statements are not true by construction.
- (C) missing: `reductionInputsModL_of_not_dvd`, `reductionInputsQExpModL_of_finrank_le_of_genusFF_eq`,
  `exists_constantReduction_pic0Map_eq_reductionQExpModL`, `reductionQExpModL_gammaH_heckeOperatorHAlong`.
- In 13, the first conjunct (`j` transcendental, field finite over `k(j)`) has its ingredients here
  (`transcendental_jqModC`, the integrality argument of `DegeneracyIntegral.lean`). The second conjunct does not.

**16. `ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull`**: proved, `RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` (`FromFlt.lean`), from the Fermat tree's own proof built in `Vendor/FLT`.

## What could not be established without the missing files

When this was written, no open input's own upstream proof was on disk, so the (C) lists are names only. The proofs are now
fetched (next section); each input's real closure is in `scratch/fetch/per_input.tsv`, and the paths in `scratch/fetch/closure.txt`.

## The proofs of the 16, fetched (Tom, 2026-12-23: "Fetch them")

The proof closure of the 16 open inputs, from `anthropics/fermats-last-theorem` at `6e837e753555` (`raw.githubusercontent.com`, GET only),
walked import by import from each input's `Theorems/Thm_<Stem>.lean` by `scratch/fetch_closure.py`. Files already in `Vendor/FLT`, or for
Definitions in `Vendor/P2M`, were not fetched; their import lines were read from those copies.

- 8,611 files in the closure: 1,192 were in the tree, 7,419 fetched (1,551,878 lines, 110 MB: 270 Definitions, 3,574 Theorems,
  3,574 `P2M/Sol` proofs, and `P2M/Util.lean`). None failed.
- They are in `.lake/flt_fetch/src/` (not committed; `.lake/` is ignored). `scratch/fetch/MANIFEST.sha256` has the sha256 of each,
  `closure.txt`, `held.txt`, `fetched.txt` the paths, `per_input.tsv` the closure of each input alone.
- Scanned before anything else was done with them: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
  `#eval`, `run_cmd`, `initialize`, `IO.Process`, `IO.FS` or `debug.skipKernelTC`. The one file with `macro`/`syntax` and an
  `import Lean` is `P2M/Util.lean`, the same bytes as the tree's `P2M/Util.lean`. No file outside `Definitions/`, `Theorems/`, `P2M/`.
- 1,156 of the fetched proofs have a file of the same name in `intake/raw/prove2me_fetch`; none has the same body once import,
  namespace, `open` and `set_option` lines are removed, so the copy of the one pinned revision is the one used.
- Scanned by machine only, as above; the files have not been read end to end. What is relied on is the kernel: a theorem
  taken from them is used only after `#print axioms` (`axioms.out`) shows it on the standard axioms.

**Laid out in `Vendor/FLT` and built (Tom: "Build them").** `tools/layout.py` writes each fetched file to `Vendor/FLT/<same path>`
(7,104 files; nothing existing is overwritten), with `scripts/pipeline/vendor_flt.py`'s header and instance-name rules. An upstream
import resolves to the copy already in `Vendor/FLT`, a unit-17 bundle in `Definitions/`, the unit-64 module, a copy in
`Vendor/P2M` (by file name, or a `P2M.Dup` statement filed there as `Thm_P2M_Dup_<X>`), `P2M.Util`, or the fetched file.
`tools/build.py` builds an input's closure four modules at a time under the memory guard (`build/build_log.tsv`). The
repairs, each recorded in `flt_ports.json` with a `-- PORT:` comment in the file:

- `Algebra.norm_prod` is renamed `Algebra.norm_prod_ring` in `Theorems/Thm_Algebra_norm_prod.lean` and its two users: the
  name is Stoll's lemma (`Vendor/Whole/Dec19/MordellWeil/Stoll/Mathlib/Polynomial.lean`, commutative rings only).
- An instance that Vendor/P2M's `Def_AlgebraicCurve_RatFuncPlaceInfty` states as the theorem
  `nontrivial_valueGroup_inftyValuation` is taken out of 1,376 `attribute [-instance]` lines (`tools/drop_inst.py`).
- Files using the fifteen `jWidthChar` / `placeWidthChar` lemmas import `Theorems.Thm_ModularCurve_<lemma>`, where unit 64
  files each lemma (`tools/width_imports.py`, 15 files).
- `negAut_smul_point` gives the proof argument in its `change` (`negVC_smul W`), so that `rw [autPt_some]` matches at the
  rewrite's transparency (4 files).
- Two statements declared as `P2M.Dup.AlgebraicCurve.RationalFunctionField.{eq_ofHeightOneSpectrum_or_eq_placeInfty,
  placeInfty_ne_ofHeightOneSpectrum}` and their proofs are Vendor/P2M's `Thm_P2M_Dup_*` / `S_P2M_Dup_*` (the same statements);
  the laid-out copies are removed and their 19 importers changed (`tools/p2m_dup.py`).
- `simp` at our pin does not open `mapGL ℝ` of an unfolded `⟨M, _⟩`: `one_mem_strictPeriods` (seven copies) simplifies with
  `mapGL_coe_matrix`, `map_apply_coe` and `coe_T` before `T` is unfolded, and `heckeDiagMatrix_mul_mapGL` opens `mapGL` before
  `conjSL` is unfolded (quick test `scratch/t_mapgl.lean`).
- In `heckeOperatorBar_comm_of_heckeExchangeAt`, `rw [heckeOperatorBar_apply]` (an `rfl` lemma) does not match; the `show`
  that follows it unfolds it, so the two `rw` lines are dropped.
- Instances that take more than the default 20,000 heartbeats at our pin: `synthInstance.maxHeartbeats 400000`, the limit of
  the Prove2me preamble, on two theorems of `modularFunctionFieldBar_eq_restrictScalars` and on the file
  `relfinrank_laurentBaseChange`.

A scan of declared names (`scratch/decls.py` over `Vendor`, `Definitions`, `Theorems`, `Solutions`, `P2M`) finds no other public
name declared both in a laid-out file and elsewhere. Built: 7,104 modules, the closures of all 23 inputs proved from them, each module once (`build/build_log.tsv`; `build/run_all.out` is the first run over
the ten, 5.8 hours, ended by the memory guard with 198 modules set aside before the upstream options were set;
`build/run_all2.out` the run since); these are in `Vendor.lean`. All 7,104 laid-out files are built and committed; none is left parked. `build/run_all3.out` to `run_all5.out` are runs at 8 and 12 modules a round, `build/run_pipe.out` the run
of `tools/build_pipe.py`, which starts a module as soon as a slot is free (10 at once).

| input | closure | in the tree | fetched |
|---|---|---|---|
| `CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` | 1622 | 1137 | 485 |
| `ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` | 1905 | 909 | 996 |
| `ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` | 7249 | 1078 | 6171 |
| `ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` | 2608 | 172 | 2436 |
| `ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` | 1882 | 904 | 978 |
| `ModularCurve_frobeniusQuadratic_JZero` | 2267 | 824 | 1443 |
| `ModularCurve_heckeOperatorsCommuteBar` | 488 | 272 | 216 |
| `ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces` | 933 | 811 | 122 |
| `ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` | 1409 | 849 | 560 |
| `ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime` | 1392 | 849 | 543 |
| `ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` | 411 | 258 | 153 |
| `ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt` | 605 | 143 | 462 |
| `ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar` | 48 | 22 | 26 |
| `ModularCurve_ssPlaces_finite` | 293 | 264 | 29 |
| `ModularCurve_ssPlaces_nonempty` | 460 | 343 | 117 |
| `WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` | 1725 | 1149 | 576 |
