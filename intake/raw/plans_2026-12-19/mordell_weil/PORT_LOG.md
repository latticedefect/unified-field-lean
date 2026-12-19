# Port log: Stoll's Mordell–Weil theorem onto our pin

Source: MichaelStollBayreuth/EllipticCurves @3e6f71825694c8f75729b61c4f565d3355f48857 (Apache-2.0), written for Lean
v4.37.0-rc2 / Mathlib b9f574942dafd657c030219c419bcc08f20663b6. Target: Lean v4.33.1 / Mathlib 0df444a.

Generator: `prepare_stoll.py` (the only writer of the tree files below). Repairs: `stoll_edits.py` (`EDITS`,
`REPLACE_ALL`, `EXTRA_IMPORTS`). Regenerate with `/usr/bin/python3 -I intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py`
from the repository root.

## Result

All 11 modules build, each with `lake build Vendor.Whole.Dec19.MordellWeil.<M>`, in the order asked.

| module | status |
|---|---|
| MathlibUnitsModPow | builds |
| Stoll.Mathlib.Basic | builds |
| Stoll.Mathlib.Polynomial | builds |
| Stoll.Mathlib.FractionalIdeal | builds |
| Stoll.Mathlib.SIntegers | builds |
| Stoll.Mathlib.SelmerGroup | builds |
| Stoll.Mathlib.NumberField | builds |
| Stoll.VariableChange | builds |
| Stoll.DescentMap | builds |
| Stoll.WeakMordellWeil | builds |
| Stoll.MordellWeil | builds |

`AxiomsStoll.lean` → `axioms_stoll.out`:

```
'WeierstrassCurve.Affine.fg_point_of_numberField' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeierstrassCurve.Affine.finiteIndex_range_nsmulAddMonoidHom_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeierstrassCurve.Affine.fg_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sh scripts/forbidden-scan.sh`: clean. There is no `sorry`, `axiom`, `native_decide` or `#eval` in any generated file.

Not done (out of scope for this brief, which said not to touch them): `Vendor.lean` / `sh scripts/mk_roots.sh` (the 12 new
tree modules below are not in the root yet), `dag/`, the backlog, commits.

## Files read end to end

All 10 Stoll source files: `Mathlib/Basic`, `Mathlib/Polynomial`, `Mathlib/FractionalIdeal`, `Mathlib/SIntegers`,
`Mathlib/SelmerGroup`, `Mathlib/NumberField`, `VariableChange`, `DescentMap`, `WeakMordellWeil`, `MordellWeil`. Also
read whole: Mathlib b9f5749 `GroupTheory/QuotientGroup/UnitsModPow.lean` and `RingTheory/DedekindDomain/AdicValuation/Ramification.lean`.
The other Mathlib b9f5749 files fetched (list below) were read at the declarations cut and their context lines, not whole.

## Statement-level mappings (rule 4)

Their classes `IsMulFG` / `IsAddFG` (finite generation as a semigroup; for a group the same as finite generation as a group,
their `Group.isMulFG_iff`) and `HasUniqueDiv` do not exist at our pin. Mapped, whole-file, by `REPLACE_ALL` (a header
`-- PORT:` line in each file says so; the doc comments that name the class change with it):

| file | their | ours | count |
|---|---|---|---|
| Mathlib/SelmerGroup | `IsMulFG` | `Group.FG` | 11 |
| Mathlib/SelmerGroup | `IsAddFG` | `AddGroup.FG` | 2 |
| Mathlib/SelmerGroup | `HasUniqueDiv` | `IsAddTorsionFree` (our name for the same class; their `IsAddTorsionFree` is another, later class) | 2 |
| WeakMordellWeil | `IsMulFG` | `Group.FG` | 1 |
| MordellWeil | `IsMulFG` | `Group.FG` | 4 |
| MordellWeil | `IsAddFG` | `AddGroup.FG` | 3 |
| Mathlib/NumberField | `IsMulFG` | `Group.FG` | 1 (inside EDITS 15) |

So the end statements read: `fg_point_of_numberField : AddGroup.FG W.Point`, `fg_point ... [∀ p, Group.FG (W.ringOfIntegersFactor R p)ˣ] : AddGroup.FG W.Point`.
The same mapping is applied to the four Mathlib declarations brought in with these classes in their statements
(`Group.FG.of_ker_le`, `isAddFG_addSubgroup`, `isMulFG_subgroup`, the `(𝓞 K)ˣ` instance; see below). No other statement changed.

## Mathlib declarations brought in (rule 2)

Fetched one file at a time into `upstream/mathlib_b9f5749/<path>`; declarations cut by anchor lines into new tree modules
`Vendor/Whole/Dec19/MordellWeil/Mathlib<Name>.lean` (copyright block kept, `-- PORT:` header naming file and commit).

| tree module | source (Mathlib b9f5749) | declarations | how |
|---|---|---|---|
| MathlibUnits | `Algebra/Group/Commute/Units.lean`, `Algebra/Group/Units/Equiv.lean` | `exists_unit_eq_pow_iff` (+ additive); `AddUnits.mapEquiv`, `AddUnits.mapEquiv_symm`, `AddUnits.coe_mapEquiv` | first verbatim; theirs puts `@[to_additive]` on `Units.mapEquiv` etc., ours has the three without it and `attribute [to_additive]` cannot translate them afterwards (aux proof and imported bodies invisible), so the additive twins are written as the `to_additive` image and linked by `attribute [to_additive existing]` |
| MathlibUnitsModPow | `GroupTheory/QuotientGroup/UnitsModPow.lean` | the whole file | verbatim, one repair (EDITS 1) |
| MathlibQuotientGroup | `GroupTheory/QuotientGroup/Defs.lean` | `QuotientGroup.map_injective_iff` (+ additive) | verbatim |
| MathlibPolynomialDiv | `Algebra/Polynomial/Div.lean` | `Polynomial.add_divByMonic`, private `add_divByMonic_modByMonic` | verbatim |
| MathlibToLin | `LinearAlgebra/Matrix/ToLin.lean` | `LinearMap.toMatrix_prod_eq_fromBlocks` | verbatim |
| MathlibClassGroup | `RingTheory/ClassGroup/Basic.lean` | `ClassGroup.mk0_pow_eq_one_iff`, `ClassGroup.isPrincipal_pow_card` | verbatim |
| MathlibSelmerGroup | `RingTheory/DedekindDomain/SelmerGroup.lean` | `valuationOfNeZero_eq_iff`, `toAdd_valuationOfNeZero_eq_log`, `valuationOfNeZero_surjective`, `valuationOfNeZeroMod_mk`, `valuationOfNeZeroMod_mk_eq_one_iff`, the scoped notation `K⟮S, n⟯`, `mem_selmerGroup_iff`, `mk_mem_selmerGroup_iff` | verbatim; all proofs (including the `rfl` of `valuationOfNeZeroMod_mk`) go through against our definitions of `valuationOfNeZero`/`valuationOfNeZeroMod`, which differ from theirs as definitions |
| MathlibIndex | `GroupTheory/Index.lean` | `Subgroup.relIndex_mul_card` (+ additive) | verbatim |
| MathlibFiniteness | `GroupTheory/Finiteness.lean` | `IsMulFG.of_ker_le` as `Group.FG.of_ker_le` (+ additive) | docstrings verbatim, statement mapped (rule 4), proof redone with our API (6 lines) |
| MathlibFiniteAbelian | `GroupTheory/FiniteAbelian/Basic.lean` | `AddCommGroup.isAddFG_addSubgroup`, `CommGroup.isMulFG_subgroup` (instances) | docstrings verbatim, statements mapped, proofs redone (Noetherian ℤ-module) |
| MathlibDirichletUnits | `NumberTheory/NumberField/Units/DirichletTheorem.lean` | their `instance : IsMulFG (𝓞 K)ˣ` as `instance : Group.FG (𝓞 K)ˣ` | from our pin's `Monoid.FG (𝓞 K)ˣ` via `Group.fg_iff_monoid_fg`; their text kept as a comment |
| MathlibFiniteDimensional | `LinearAlgebra/FiniteDimensional/Lemmas.lean` | their `LinearMap.finrank_range_add_finrank_ker` (rings with `HasRankNullity`) | verbatim, renamed `finrank_range_add_finrank_ker_of_hasRankNullity`: our pin uses their name for the division-ring case |
| MathlibSubgroupComap | `Algebra/Group/Subgroup/Map.lean`, `Algebra/Group/Submonoid/Operations.lean` | `MonoidHom.subgroupComap_injective`, `MonoidHom.submonoidComap_injective` (+ additive) | verbatim |

`IMPORT_MAP`: their `AdicValuation.{Valuation,Completion}` ↦ our single `RingTheory.DedekindDomain.AdicValuation`; their
`AdicValuation.Ramification` ↦ ours plus `NumberTheory.RamificationInertia.Valuation`, where our pin has
`valuation_liesOver` (exponent `v.asIdeal.ramificationIdx' w.asIdeal` for their `w.asIdeal.ramificationIdx A`). Of the 14
newer adic-valuation declarations only `valuation_liesOver` is used by Stoll's files, so nothing else was brought in.

Other upstream files fetched for comparison only (no cut): `RingTheory/DedekindDomain/Factorization.lean`,
`Algebra/GroupWithZero/Torsion.lean`, `RingTheory/Finiteness/Defs.lean`.

## EXTRA_IMPORTS (15)

`MathlibUnitsModPow` ← MathlibUnits; `Mathlib/Basic` ← MathlibUnitsModPow (their `DedekindDomain.SelmerGroup` imports it,
ours does not), MathlibQuotientGroup; `Mathlib/Polynomial` ← MathlibPolynomialDiv, MathlibToLin; `Mathlib/FractionalIdeal`
← `Mathlib.RingTheory.ClassGroup.Basic` (their `Factorization` brings `ClassGroup` in), MathlibClassGroup;
`Mathlib/SelmerGroup` ← MathlibSelmerGroup, MathlibIndex, MathlibFiniteness, MathlibFiniteAbelian, MathlibDirichletUnits,
MathlibFiniteDimensional; `Mathlib/NumberField` ← MathlibDirichletUnits; `WeakMordellWeil` ← MathlibSubgroupComap.

## EDITS (31), each marked `-- PORT:` in the tree file

1. MathlibUnitsModPow `mk_eq_one_iff_isSquare`: our `to_additive` cannot translate the `CommGroup` instance on `αˣ ⧸ (αˣ)²` (literal `2 : ℕ` makes it treat the type as fixed); the additive twin `AddUnits.ModNSMul.mk_eq_zero_iff_even` is written as its image. Not linked by `to_additive existing` (the check fails for the same reason); the multiplicative lemma is unchanged.
2. Basic `Finset.exists_eq_one_of_sum_eq_one`: our `lia` takes no term list; the facts are `have`s first (twice).
3. Basic `Units.ModPow.injective_map_iff`: their `IsMemLE.le_iff_mem_imp_mem` is our `SetLike.le_def`.
4. Polynomial `AdjoinRoot.equivPiFactors`: their `AlgEquiv.ofCommutes e h` is our `AlgEquiv.ofRingEquiv (f := e) h`.
5. FractionalIdeal `spanSingleton_eq_one_iff`: their `spanSingleton S` is a bundled `→*₀` (`map_one`); ours is a function with `spanSingleton_one`.
6. FractionalIdeal `valuation_eq_exp_neg_count`: their `count_coeIdeal` is our `count_coe`.
7. FractionalIdeal `nthRootHom_eq_iff`: their Mathlib finds `IsMulTorsionFree (FractionalIdeal R⁰ K)ˣ` by instance, ours does not; a local `haveI` proves it from `count` (in the proof only).
8. SIntegers `count_map_coeIdeal`: `count_coeIdeal` → `count_coe`.
9. SIntegers `Ideal.map_eq_top_of_inv_subset`: their `coeToSubmodule_one`, `coeIdeal_mul_inv`, `coeToSubmodule_mul` are our `coe_one`, `coe_ideal_mul_inv`, `coe_mul`.
10. SIntegers `mem_integer_of_mem_inv`: their `not_le_iff_exists_mem_notMem` is our `SetLike.not_le_iff_exists`.
11. SIntegers `valuation_heightOneSpectrumEquiv`: their `Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hne` is our `ramificationIdx'_eq_multiplicity hne P.isPrime` (our exponent is `ramificationIdx'`).
12. SIntegers same proof: their `multiplicity_self` takes a `FiniteMultiplicity` proof; ours needs none.
13. SelmerGroup `Units.card_ker_powMonoidHom_two`: their `orderOf_neg_one` applies to `-1 : Rˣ`; ours is for a ring, reached through `orderOf_units`; their `ite_eq_right h2` is our `if_neg h2`.
14. SelmerGroup `finrank_sUnit`: rank-nullity by `finrank_range_add_finrank_ker_of_hasRankNullity` (MathlibFiniteDimensional).
15. NumberField `fg_units_integralClosure`: statement `IsMulFG` → `Group.FG` (rule 4); their `IsMulFG.of_surjective f hf` is our `Group.fg_of_surjective hf`.
16–18. NumberField `finrank_add_nrComplexPlaces_add_one`, `finrank_eq_one_of_…`, `finrank_eq_two_of_…`: `lia [..]` → `have`s then `lia`.
19. NumberField `isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le`: their `NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt` is our `_root_.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`.
20. VariableChange `variableChange_addX`: our `grind` does not close it with the unfolding lemmas as hints; `simp only` the same lemmas, then `grind`.
21. DescentMap `X_sub_C_mul_fCofactor`: `algebra` tactic does not exist at our Lean; `ring`.
22. DescentMap `isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero`: our `convert` also leaves `Polynomial.commSemiring = CommRing.toCommSemiring`; `all_goals first | rfl | ring` (twice).
23. DescentMap `μX_of_eval_f_eq_zero`: their `dite_eq_left hx` is our `dif_pos hx`.
24. DescentMap `μX_of_eval_f_ne_zero`: their `dite_eq_right hx` is our `dif_neg hx`.
25. DescentMap `μX_mul_mul_eq_one`: `by algebra` → `by ring`.
26. DescentMap `exists_eq_two_smul_iff`: `simp only [C_eq_algebraMap]; algebra` → push `C` through (`map_add`, …, `C_ofNat`) and `ring`, after `rfl` for an instance goal.
27. DescentMap `eq_two_smul_of_μ_eq_one_of_ne`: `lia [..]` → `have` then `lia`.
28. WeakMordellWeil `eq_one_of_le_one_of_exp_neg_one_le_sq`: `lia [..]` → `have`s then `lia`.
29–30. WeakMordellWeil `mem_selmerGroupFactor_of_eval_f_{ne,eq}_zero`: their `MonoidHom.coe_ofClass` is our `MonoidHom.coe_coe`.
31. WeakMordellWeil `μX_component_mem_selmerGroupFactor`: their `WithZero.exp_le_one_iff` (added later) is unfolded as `rw [← exp_zero, exp_le_exp]`.

`grobner` exists at our Lean and every `grobner` call in the source went through unchanged.

## Could not do

Nothing is stuck. The one place a generated additive twin is absent as a *link* is EDITS 1: `AddUnits.ModNSMul.mk_eq_zero_iff_even`
exists and is proved, but is not registered as the `to_additive` image of `Units.ModPow.mk_eq_one_iff_isSquare`.

## Quick tests

Proof repairs were tried first in `scratch/port/` (`sq.lean`, `fg.lean`, `fg2.lean`, `ord.lean`, `vc.lean`) with `lake env lean`.
