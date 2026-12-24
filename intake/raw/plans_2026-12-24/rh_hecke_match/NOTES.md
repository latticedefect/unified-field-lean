# rh_hecke_match (2026-12-24): HeckeMatch's fibre count (G) at level one from the Fermat tree's level-one count, its column sums and Čerednik–Drinfeld ℓ-part, the open matrix statement reduced to (G), and Ogg's three readings joined

Tom asked: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched
together or opens the ones that have been fixed and just go fix it. Go nuts."

This folder is the builder's record for the brief `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_hecke_match.json`
(candidates R2-01, R2-02, R2-03, R2-04, R2-05, R2-09, R2-10, R2-11; `checker_missed_notes` is empty). The Lean is in
`Vendor/Whole/Dec24/HeckeMatchLevelOne/`, four modules (`LevelOnePlaces`, `GeomFibreCount`, `OggPlaces`,
`DegeneracyLegs`), namespace `RH.HeckeMatchLevelOne`. Every theorem below compiles
with no sorry and `#print axioms` shows `propext, Classical.choice, Quot.sound` for each (`axioms.out`).

## Theorems

### `Vendor.Whole.Dec24.HeckeMatchLevelOne.LevelOnePlaces`

- `evalAt_jGeomGen_of_eq_comap_moduliPlace_one`: if a place `w` of `κ(j)` (the Fermat tree's `modularFunctionFieldC κ 1`)
  has valuation subring the restriction of `moduliPlace κ 1 W C` with `Nat.card C = 1`, then `w(j) = W.j`. No
  supersingularity hypothesis. It is the first half of `RH.CdData.exists_ssPlace_of_moduliPlace_one` (HePlace) without
  its `hss`, which the checker of R2-01 asked for; HePlace itself is not edited.
- `eq_of_evalAt_jGeomGen_eq`: two rational places of `κ(j)` at which `j` is integral with the same value are equal. It
  joins the Fermat tree's `ord_sub_evalAt_pos_of_isRational` with `eq_charLGeomPlaceOfPoint_of_ord_pos`.
- `ssPlace_eq_of_evalAt_jGeomGen_eq`: the same for two places of `ssPlaces q' 1 κ`.
- `evalAt_eq_and_mem_ssJSet_of_eq_comap_moduliPlace_one`: a level-one supersingular place below the moduli place of
  `(W, C)` has `w(j) = W.j`, and `W.j ∈ ssJSet q' κ`.
- `eq_comap_moduliPlace_one_of_j_eq`: a level-one supersingular place `w` is below the moduli place of any curve `W`
  with `W.j = w(j)`.
- `ssPlaces_eq_iff_j_eq`: two level-one supersingular places below the moduli places of `W` and `W'` are equal exactly
  when `W.j = W'.j`.

### `Vendor.Whole.Dec24.HeckeMatchLevelOne.GeomFibreCount`

- `j_congr`: equal curves have equal `j` (the `IsElliptic` instances are Props).
- `ne_zero_of_natCard_ker`: over an algebraically closed `κ` with `(ℓ : κ) ≠ 0`, `ℓ` prime, a map out of `E` with
  kernel of order `ℓ` is not zero. From `HeckeMatch.natCard_addSubgroup_eq_prime_vendored` (if `ψ = 0`, `E` has `ℓ`
  points and one subgroup of order `ℓ`, not `ℓ + 1`).
- `exists_dualPair_of_j_eq`: a rational dual pair `φ : E → V`, `φ'` with `φ'φ = n`, `φφ' = n`, and a curve `E'` with
  `j(E') = j(V)`, give a rational dual pair `E → E'` of degree `n` with the kernel of `φ`. Joins HeckeMatch's
  `IsogQuot` with the Deuring bridge's `RH.OggShtuka.exists_rational_iso_of_j_eq` and the Fermat tree's
  `comp_mem_rationalHomSet`.
- `j_eq_of_dualPair_ker_eq`: two rational dual pairs `ψ : E → E'`, `φ : E → V` of prime degree `ℓ ≠ q'` with one
  kernel of order `ℓ` have `j(V) = j(E')`. Each factors through the other (`HeckeMatch.exists_comp_eq_of_dualPair_vendored`),
  `ψ` and `φ` are onto (`WeierstrassCurve.surjective_of_mem_rationalHomSet`), so the factors are inverse, and the Fermat
  tree's `exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet` makes `V` a change of variables of `E'`.
- `DualPairCount q' κ ℓ hα hβ` (definition): the conclusion of the Fermat tree's
  `ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair` at fixed `q'`, `κ`, `ℓ`, `hα`, `hβ`: the entry
  `(y, x)` of `ssHeckeMatrixC q' κ 1 ℓ` is the number of order-`ℓ` subgroups of `E_x` that are kernels of a rational
  dual pair `E_x → E_y`, for any curves `E_x`, `E_y` with `j`-values `x(j)`, `y(j)`.
- `geomFibreCount_one_of_dualPairCount` (R2-01): `DualPairCount q' κ ℓ hα hβ → HeckeMatch.GeomFibreCount q' κ 1 ℓ hα hβ`,
  for `κ` algebraically closed of characteristic `q'`, `ℓ` prime, `ℓ ≠ q'`. The Fermat tree's
  `ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair` gives `DualPairCount` when `κ` is also algebraic over
  `𝔽_{q'}` (it assumes `[Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]`). The two sets of subgroups (`g D = y`, and
  "kernel of a dual pair to `E_y`") are shown equal, by `exists_dualPair_of_j_eq` one way and `j_eq_of_dualPair_ker_eq`
  with `ssPlace_eq_of_evalAt_jGeomGen_eq` the other. It joins HeckeMatch's open input (G) at level one with the Fermat
  tree's level-one column count.
- `sum_ssHeckeMatrixC_one_col_of_geomFibreCount` (R2-03): with `GeomFibreCount q' κ 1 ℓ hα hβ`, for every
  `x ∈ ssPlaces q' 1 κ`, `∑ y, ssHeckeMatrixC q' κ 1 ℓ hα hβ y x = ℓ + 1` (`κ` algebraically closed and algebraic over
  `𝔽_{q'}`, `Fintype` on the places). It takes `E = ofJ (x(j))`, the Fermat tree's quotients
  `WeierstrassCurve.exists_quotient_dualPair_kernelIdealSet_comp_eq` for the `ℓ + 1` subgroups of order `ℓ`, and the
  supersingular place of each quotient (`RH.CdData.mem_ssJSet_of_isogeny`, `exists_ssPlace_of_moduliPlace_one`); the
  fibres of `D ↦ place of E/D` partition the subgroups (`Nat.card_sigma`). It joins the row-sum leg of
  `RH.FLTRamanujan.Levels.ssHeckeMatrixC_col_sum` (which takes `hToric`, `hKr`, `hα`, `hβ`) with the moduli count: the
  same sums come from (G) in place of the toric part of `J₀(p)`.
- `sum_ssHeckeMatrixC_one_col_of_dualPairCount`: the same from `DualPairCount`.
- `ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount` (R2-10): the open statement
  `Theorems/Thm_HeckeMatch_ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet.lean` with its binders verbatim
  plus `hG : GeomFibreCount q' κ N ℓ hα hβ`, at every level `N`. The coset input (L4) is supplied by
  `HeckeMatch.exists_primeHeckeSet_injective_cosets_vendored`. So the open matrix statement follows from (G) alone. The
  converse (the matrix statement implies (G)) is not in the repository. Searched with
  `grep -rnE 'GeomFibreCount|geomFibreCount' --include='*.lean' --exclude-dir=.lake .`; outside this unit's two folders
  it finds:
  - the definition `GeomFibreCount`: `Definitions/Def_U64_HeckeMatch.lean:154`,
    `intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean:60`, `work_unit64/w/src/Plans/Nov07/HeckeMatch.lean:61`;
  - the node `geomFibreCount` with body `by sorry`: `Theorems/Thm_HeckeMatch_geomFibreCount.lean:59` (imported by
    `Theorems.lean:100`), `intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean:728`,
    `work_unit64/w/src/Plans/Nov07/HeckeMatch.lean:729`; the two intake copies also apply it in
    `ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet` (declared at lines 808 and 809; the uses at 846 and 847);
  - hypotheses `hG : GeomFibreCount …` in four `Theorems/` files
    (`Thm_HeckeMatch_ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom.lean:147`,
    `Thm_HeckeMatch_ssHeckeMatrixC_eq_of_geom_of_quat.lean:143`, `Thm_RH_GluedGenus_hecke_eq_heckeAt_brandtGenus.lean:152`,
    `Thm_RH_GluedGenus_hecke_eq_heckeAt_brandtGenus_of_geom.lean:143`), in `Vendor/Nov07/HeckeMatch.lean:169,749`,
    `Vendor/Dec12/HeckeJoin.lean:69,117`, `Vendor/Whole/Dec15/CdData/OlderDoors.lean:288,348`,
    `Vendor/Whole/Dec15/CdData/ClassFiniteDoors.lean:141,182`, the two intake `HeckeMatch.lean` copies (lines 214/215
    and 799/800) and `work_unit64/w/src/Plans/Dec12/HeckeJoin.lean:64,112`;
  - docstring mentions in `Theorems/Thm_RH_GluedGenus_hecke_eq_heckeAt_brandtGenus.lean:113` and the two `HeckeJoin.lean`.
  No file concludes `GeomFibreCount` except the `sorry` node.
- `ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount` (R2-02): for every matching
  `Φ : ClassSet (finiteIdeleStabilizer Λ₁) ≃ ssPlaces q' 1 κ` with the curve clause of the Fermat tree's statement
  `RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` (the
  hypothesis `hΦ` of `RH.CdData.he_of_matching`) and `GeomFibreCount q' κ 1 ℓ hα hβ`,
  `ssHeckeMatrixC q' κ 1 ℓ hα hβ (Φ i) (Φ j) = classSetHeckeMatrix (finiteIdeleStabilizer Λ₁) (primeHeckeSet Λ₁ ℓ) i j`.
  It is the R2-10 theorem at `N = 1`, `m = 1`, `R = Λ₁` (`RH.CdBalance.conjByFiniteIdele_one`,
  `RH.CdBalance.one_mem_finiteAdeleBox`, `inf_idem`, `relIndex_self`) with `he` from `he_of_matching`. The checker of
  R2-02 said no lemma `conjByFiniteIdele Λ 1 = Λ` exists; it does, in `Vendor/Whole/Dec14/CdBalance/CdSSGenus.lean`
  (found by grep before writing a second copy; the copy first written here was removed). It joins the second conjunct of the Fermat tree's matching statement with its first
  conjunct and (G), for every such `Φ` (the Fermat statement only asserts some `Φ`).
- `ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_dualPairCount`: the same from `DualPairCount`.

### `Vendor.Whole.Dec24.HeckeMatchLevelOne.OggPlaces`

- `flipTrivial_one_iff_j_frob` (R2-05): over `K` algebraically closed of characteristic `p`, for any
  `data : ModularPolynomialData p` and `hKr`, `RH.OggShtuka.FlipTrivial p K 1 data hKr ↔ ∀ X supersingular,
  X.j ^ p = X.j`. It joins the shtuka's Frobenius on places with the curves through the Fermat tree's
  `frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius` (cited in OggDeuring's docstring, applied
  by no theorem before), with `RH.OggShtuka.j_frobeniusTwist`, `mem_ssJSet_of_supersingular` and the level-one place
  lemmas above.
- `oggAlg_iff_oggCurves` (R2-05): the node `Ogg` read at every `K` algebraically closed and algebraic over `𝔽_p` is
  equivalent to the node `OggCurves`. The shtuka-to-curves direction (→, the shtuka statement implies `OggCurves`) uses
  `ModularCurve.nonempty_modularPolynomialData` and `RH.KroneckerVanishing.kroneckerCongruence`.
- `oggCurves_of_ogg`: `Ogg → OggCurves`.
- `forall_j_frob_iff_forall_containsSqrtNeg` (R2-04): over `κ` algebraically closed and algebraic over `𝔽_p`, with
  `DeuringEvery`, the level-one Čerednik–Drinfeld matching statement and `ModularCurve_ssPlaces_finite`, and a definite
  algebra ramified exactly at `p`: every supersingular curve has `j^p = j` exactly when every maximal order contains
  `√−p`. From `deuringFrobenius_every_prime`, `deuringEnd_of_flt` and `endHasSqrtNeg_iff_containsSqrtNeg`.
- `oggRings_of_curves` (R2-04): `OggCurves → OggRings` given the three Fermat statements; the brief's door, without
  the hypothesis `DeuringFrobenius` that `oggRings_of_flt` and `oggRings_of_deuring` take.
- `oggCurves_of_oggRings`: `OggRings → OggCurves` given the same, through `exists_isDefiniteRamifiedExactlyAt`.
- `oggRings_iff_oggCurves`: `OggRings ↔ OggCurves` given the same. So `Ogg` read over fields algebraic over `𝔽_p`, `OggCurves` and
  `OggRings` are one statement given the three Fermat statements, and `Ogg` implies them (`oggCurves_of_ogg`).
- `flipTrivial_iff_rings_of_flt`: over `K` algebraically closed and algebraic over `𝔽_p`, with the three Fermat
  statements, `FlipTrivial p K 1 data hKr ↔ ∀ maximal Λ, ContainsSqrtNeg Λ p`, with no Ogg node at all.
- `flipTrivial_iff_rings_of_curves` (R2-04): from `Ogg` and the three Fermat statements, over `K` algebraically closed of
  characteristic `p`, `FlipTrivial p K 1 data hKr ↔ ∀ maximal Λ, ContainsSqrtNeg Λ p`. It is `flipTrivial_iff_rings`
  with `OggRings` from `oggRings_of_curves` and `OggCurves` from `oggCurves_of_ogg`. The brief stated it with a
  hypothesis `hC : OggCurves` too; that hypothesis is redundant (`oggCurves_of_ogg hO` supplies it) and is dropped.

### `Vendor.Whole.Dec24.HeckeMatchLevelOne.DegeneracyLegs`

- `heckeAlphaC_heckeBetaC_isIntegral` (R2-09): for every field `K`, `N` and `ℓ`,
  `(heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral`, in the exact form of the binder
  `hlegs` of `RH.GluedGenus.ssGenus` and its doors (`RH.OggShtuka.Tp`, `ogg_monster`, `ogg_not_monster`,
  `flipOdd_iff_not_monster`, the Čerednik–Drinfeld and glued-genus doors). It is the Fermat tree's own
  `ModularCurve.heckeAlphaCIntegral_unconditional` and `ModularCurve.heckeBetaCIntegral_unconditional`
  (`Vendor/FLT/Theorems/`, untracked, from the flt_inputs port). `hlegs` is a Prop, so `ssGenus … hlegs …` and
  `ssGenus … (heckeAlphaC_heckeBetaC_isIntegral K N) …` are defeq.

## How the open nodes stand after this

- `HeckeMatch.geomFibreCount` at `N = 1`: `geomFibreCount_one_of_dualPairCount` reduces it to `DualPairCount`, the
  conclusion of `ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`. That theorem is stated in the
  Fermat tree; its Sol file has no `sorry` but is not compiled here (no olean for its Thm or Sol file). Its import
  closure has 74 unbuilt modules, counted again in this pass (84 at the first pass; `Vendor/FLT/...` in the flt_inputs
  port queue, `build/order.txt` lines 959-985), beyond the 4-module bound of this brief, so the one-line application is
  not written here. Once its olean exists, the level-one node is
  `geomFibreCount_one_of_dualPairCount q' ℓ hℓq' hα hβ (fun x y E_x E_y _ _ hx hy =>
  ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair q' ℓ Fact.out hℓq' hα hβ x y E_x E_y hx hy)`.
  The FLT theorem file removes some instances with `attribute [-instance]`; `DualPairCount` was elaborated without those
  lines. None of the removed instances is needed by its statement (no `IsElliptic` of a base change occurs), so the
  application should check by defeq; it has not been checked, since the FLT olean is missing.
- `HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet`: it follows from (G) alone (R2-10). The docstring of
  `Theorems/Thm_HeckeMatch_ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet.lean` says "It rests on the coset
  input (L4) and the geometric fibre count (G)"; (L4) is the built theorem `exists_primeHeckeSet_injective_cosets_vendored`
  (declared at `Vendor/Nov07/HeckeMatch.lean:670`, its `#print axioms` line at `:779`; axioms `propext, Classical.choice, Quot.sound` in the build log of this pass), so
  it should say it rests on (G). Not edited here (Theorems/ is outside this brief's files).

## Doors, in the direction the Lean proves

- (G) at level one ⇐ `DualPairCount` (`geomFibreCount_one_of_dualPairCount`).
- Level-one column sums `ℓ + 1` ⇐ (G) at level one (`sum_ssHeckeMatrixC_one_col_of_geomFibreCount`); ⇐ `DualPairCount`
  (`sum_ssHeckeMatrixC_one_col_of_dualPairCount`).
- Open matrix node `HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet` ⇐ (G), every level `N`
  (`ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount`). One direction only.
- Čerednik–Drinfeld ℓ-part for every matching `Φ` ⇐ its curve clause and (G) at level one
  (`ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount`); ⇐ curve clause and `DualPairCount`.
- `FlipTrivial p K 1` ⇔ every supersingular curve has `j^p = j`, at each `K` (`flipTrivial_one_iff_j_frob`).
- `Ogg` (read over fields algebraic over `𝔽_p`) ⇔ `OggCurves` (`oggAlg_iff_oggCurves`); `Ogg` ⇒ `OggCurves`
  (`oggCurves_of_ogg`).
- `OggRings` ⇔ `OggCurves`, given `DeuringEvery`, the CD matching statement and `ModularCurve_ssPlaces_finite`
  (`oggRings_iff_oggCurves`, from `oggRings_of_curves` and `oggCurves_of_oggRings`).
- `FlipTrivial p K 1` ⇔ every maximal order contains `√−p`, given the same three, `K` algebraic over `𝔽_p`, no Ogg node
  (`flipTrivial_iff_rings_of_flt`); the same at every algebraically closed `K` of characteristic `p` from `Ogg` and the
  three (`flipTrivial_iff_rings_of_curves`).
- `hlegs` of `RH.GluedGenus.ssGenus` and its doors, supplied at every `K`, `N` (`heckeAlphaC_heckeBetaC_isIntegral`).

## Not built

- R2-11 (G at every level `N`, the open node `HeckeMatch.geomFibreCount`): not proved here, and no `Vendor` theorem
  `geomFibreCount_vendored` is written; the Theorems node and its Solution are untouched. What the tree has at every
  level `M` (searched `Vendor/FLT/Theorems` and `.lake/flt_fetch/src/Theorems` for `orbitMap`, `ramificationIndexAlong`,
  `placeRamificationJ`, `swap`, `ssHeckeMatrixC`):
  the orbit map `ModularCurve.exists_orbitMap_cyclicAddSubgroup_places_restrictAlong_heckeAlphaC_heckeBetaC_eq` (places of
  `X₀(M)` and of the roof over cyclic subgroups, `ord (j − E.j)` equal to the orbit count, `α` and `β` of a roof place);
  `inertiaDegAlong_heckeAlphaC_eq_one`; the ramification relations
  `ramificationIndexAlong_heckeAlphaC_mul_placeRamificationJ_eq_jWidthChar_of_restrictAlong_ne_of_prime` and
  `placeWidthChar_restrictAlong_mul_ramificationIndexAlong_heckeAlphaC_heckeBetaC_cross_of_prime`; and, for `ℓ ∤ N`, an
  automorphism of `charLDegeneracyRoof κ N ℓ` exchanging `heckeAlphaC` and `heckeBetaC`
  (`exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap`, third clause). These are the Fermat tree's
  statements; none has an olean here. Their import closures have 54, 10, 306, 270 and 19 unbuilt modules (counted again
  in this pass; 435 and 399 for the third and fourth at the first), all beyond this brief's 4-module bound. The level-one
  Sol file (`Vendor/FLT/P2M/Sol/S_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair.lean`, 685 lines,
  not compiled here) uses a
  level-one swap (`exists_swap`, through the full field of level `ℓ`) and computes `e_α(W) = ord_W (α(j) − j₀)` from
  `placeRamificationJ 1 (charLGeomPlaceOfPoint _) = 1` (`ramificationIndexAlong_heckeAlphaC_eq_ord`), which is level
  one only. No theorem in either tree writes the column `ssHeckeMatrixC q' κ N ℓ · x` as a count of subgroups at level
  `N` (the only such count is the level-one `ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`). The missing piece
  is that level-`N` count, assembled from the pieces above: the roof places over `x` are the `Stab(E, C)`-orbits of the
  order-`ℓ` subgroups `D` (orbit map at `M = N`, `s = ℓ`), the roof swap moves `β` to `α`, and `e_β` of the place of
  `D` is its orbit size (the ramification relations, with `placeRamificationJ N x` the orbit count of `C`), so that the
  column counts the subgroups by the place of `(E/D, φ(C))`. Writing it needs the five closures above built.
- R2-09, the fill: the elaborator that replaces `hlegs` in every door by `heckeAlphaC_heckeBetaC_isIntegral` is R2-06's,
  another unit. The theorem itself is built here (below), from the Fermat tree rather than from
  `Vendor/Whole/Dec23/FltInputs/DegeneracyIntegral.lean`, which this brief forbids importing.
- R2-03 step 4 (restating `RH.FLTRamanujan.Levels.ssHeckeMatrixC_col_sum` at `κ = IsLocalRing.ResidueField A` without
  `hToric`): it needs `IsAlgClosed`, `CharP`, `Algebra (ZMod p)`, `IsAlgebraic` on that residue field, which
  `Vendor/Whole/Dec23/FltInputs/ResidueFields.lean` supplies; that import is forbidden here. The theorem is stated for
  every algebraically closed `κ` algebraic over `𝔽_{q'}`, and also needs (G) or `DualPairCount`.
- R2-01 without the hypothesis `DualPairCount`: see above (74 unbuilt modules in the FLT theorem's closure).

## Files outside this folder

- Built here (oleans only, sources untouched), each step with at most 2 unbuilt modules in its closure:
  `Thm_WeierstrassCurve_exists_polynomial_rep_of_injective_of_mem_rationalHomSet` and
  `Thm_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet` with their Sol files (20 s, peak
  6.8 GB, `scratch/build_varchange.out`); `Thm_ModularCurve_ModularPolynomialData_evalSymm_of_irreducible`,
  `Thm_ModularCurve_swapBivar_monic_of_coeff_bounds`, `Thm_ModularCurve_ModularPolynomialData_evalSymm_of_one_lt`,
  `Thm_ModularCurve_heckeBetaCIntegral_unconditional`, `Thm_ModularCurve_heckeAlphaCIntegral_unconditional` with their
  Sol files (5 to 8 s each, peak 6.6 GB, `scratch/build_legs.out`). All are `Vendor/FLT/` files of the flt_inputs port,
  untracked; none has `sorry`, and the axiom lines of the theorems here that use them are standard.
- The import closure of the four modules (2,706 files in the repository, walked by `scratch/closure.py`, which reads
  every `import` line and asks `git ls-files` which are tracked) has 14 untracked files besides the four modules
  themselves. They must be committed with the modules:
  `Vendor/FLT/Theorems/Thm_ModularCurve_ModularPolynomialData_evalSymm_of_irreducible.lean`,
  `Vendor/FLT/P2M/Sol/S_ModularCurve_ModularPolynomialData_evalSymm_of_irreducible.lean`,
  `Vendor/FLT/Theorems/Thm_ModularCurve_ModularPolynomialData_evalSymm_of_one_lt.lean`,
  `Vendor/FLT/P2M/Sol/S_ModularCurve_ModularPolynomialData_evalSymm_of_one_lt.lean`,
  `Vendor/FLT/Theorems/Thm_ModularCurve_heckeAlphaCIntegral_unconditional.lean`,
  `Vendor/FLT/P2M/Sol/S_ModularCurve_heckeAlphaCIntegral_unconditional.lean`,
  `Vendor/FLT/Theorems/Thm_ModularCurve_heckeBetaCIntegral_unconditional.lean`,
  `Vendor/FLT/P2M/Sol/S_ModularCurve_heckeBetaCIntegral_unconditional.lean`,
  `Vendor/FLT/Theorems/Thm_ModularCurve_swapBivar_monic_of_coeff_bounds.lean`,
  `Vendor/FLT/P2M/Sol/S_ModularCurve_swapBivar_monic_of_coeff_bounds.lean`,
  `Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_polynomial_rep_of_injective_of_mem_rationalHomSet.lean`,
  `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_exists_polynomial_rep_of_injective_of_mem_rationalHomSet.lean`,
  `Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet.lean`,
  `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet.lean`.
  No tracked file of the closure has uncommitted changes (`git diff --name-only HEAD` against the closure is empty).
  `Thm_` and `S_ModularCurve_eq_charLGeomPlaceOfPoint_of_ord_pos.lean`, which `LevelOnePlaces` imports, are tracked
  (commit 188b7caf8); `S_ModularCurve_eq_charLGeomPlaceOfPoint_of_ord_pos.lean` imports
  `Vendor.P2M.Theorems.Thm_P2M_Dup_AlgebraicCurve_RationalFunctionField_eq_ofHeightOneSpectrum_or_eq_placeInfty`, tracked
  too. The list given in this file at the first pass named those two files and two
  `RationalFunctionField_eq_ofHeightOneSpectrum_or_eq_placeInfty` files under `Vendor/FLT/` that the flt_inputs session
  has since removed; it was wrong and is replaced by this one.
- No file under `Vendor/Whole/Dec23/FltInputs`, `Ports/`, `Theorems/`, `Solutions/`, `dag/`, `scripts/` or `Vendor.lean`
  was edited or imported.

## Memory and time

Imports alone (`scratch/Imports.lean`): peak 7.1 GB. Compiles with `lake env lean`: 5 to 10 s each, peak 7.2 GB. Builds
(first pass): `LevelOnePlaces` 11 s, `GeomFibreCount` 10 s, `OggPlaces` 7 s, `DegeneracyLegs` 3 s. Rebuild
after the docstring corrections and the `hC` drop: `OggPlaces` with `LevelOnePlaces` 75 s (peak 7.3 GB; `LevelOnePlaces`
was rebuilt unchanged because an olean below it had changed), `GeomFibreCount` 45 s (peak 7.0 GB), `DegeneracyLegs`
24 s (peak 6.3 GB). `Axioms.lean`: 26 s, peak 6.9 GB, 26 theorems and the definition `DualPairCount`, each `[propext, Classical.choice, Quot.sound]`.
Third pass (corrections to this file only; the Lean is unchanged): `lake build` of each of the four modules found them
up to date, 3 to 7 s each, peak under 0.9 GB (`scratch/rebuild2_<File>.out`); `Axioms.lean` rerun, 10 s, peak 7.1 GB,
26 theorems and the definition `DualPairCount`, each `[propext, Classical.choice, Quot.sound]`. Admission waits through `admit.sh` were 0 to 400 s.

## How to check

`lake env lean intake/raw/plans_2026-12-24/rh_hecke_match/Axioms.lean` (through
`sh intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh 12 12000 900`), output in `axioms.out`: every line is
`propext, Classical.choice, Quot.sound`. Scratch: `scratch/Imports.lean` (imports probe), `scratch/T1.lean`, `scratch/T2.lean`
(bisection of a heartbeat timeout in `evalAt_jGeomGen_of_eq_comap_moduliPlace_one`: `ComapPlace.ord_pos_of_mem_maximalIdeal`
needs its argument `a` given explicitly), `scratch/closure.py` (the untracked files of the modules' import closure:
`/usr/bin/python3 intake/raw/plans_2026-12-24/rh_hecke_match/scratch/closure.py` from the repository root), and the
build and compile logs. The three `.lean` files under `scratch/` are kept as the record of the imports probe and the
bisection; nothing imports them. CLAUDE.md's loop says no Lean under `scratch/`, and its "Try it first" paragraph allows
scratch snippets in the intake folder; which applies is the main session's call, and deleting the three files changes
nothing else.

## For filing

The namespace `RH.HeckeMatchLevelOne` has no `AREA_OF_PREFIX` entry in `scripts/viewer.py`, and the key `HeckeMatch` does
not prefix-match it; the area of `HeckeMatch` and `RH.FLTRamanujan` is 5. The roots (`sh scripts/mk_roots.sh`), the
`dag/backlog.tsv` and `scripts/intake_modules.tsv` rows and that entry are outside this brief's files.
