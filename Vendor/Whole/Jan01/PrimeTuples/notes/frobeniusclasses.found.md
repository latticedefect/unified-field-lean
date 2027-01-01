# FrobeniusClasses.lean: what the tree and Mathlib already have (2027-01-01)

`RH.PrimeTuples.frobenius_class_count`: `|G| · goodCount ≤ Σ_{τ ∈ C} N_τ ≤ |G| · (goodCount + badCount + 1)` for the family
cover `M = familyCover k g` of `K(t)`, `K = k̄`, with `ψ` the lift of `t ↦ t^Q` and `C = cycleClass ρ`. Searched with
`lean_tree_search` over the whole tree (`irreducible_of_frob|dedekind_frobenius|IsCycle.*support = Finset.univ`,
`minimalPeriod.*\^ .*card|Irreducible .* ↔ .*IsCycle|single Frobenius orbit`, `residueInv|algebraMap_bijective_of_isIntegral`),
read whole: `FamilyCover.lean`, `ChebotarevTwisted.lean`, `FrobeniusLift.lean`, the two P2M Sols below, `Rabin.lean`,
`Cycles.lean`, FLT `Def_AlgebraicCurve_{DivisorClassGroup, IsCurveOver, BaseChangeGalois, PlacesOverDVR (l. 50–90, 453–470),
DivisorPushPull (l. 270–420), Correspondence (l. 200–215)}`, P2M `Def_AlgebraicCurve_RatFuncPlaceClassification` (l. 1–125).

## The cover, its roots and the Frobenius lift (this folder)

| name | file | what it gives |
|---|---|---|
| `RH.PrimeTuples.{Kbar, constMap, familyFactor, familyCover, frobRat, frobRat_X, cycleClass, twistedCount, classCount, goodCount, badCount}` | Vendor/Whole/Jan01/PrimeTuples/FamilyCover.lean | the objects of the statement, word for word |
| `RH.PrimeTuples.frobRat_isIntegral` | Vendor/Whole/Jan01/PrimeTuples/FrobeniusLift.lean | `t ↦ t^Q` is integral: the `hφi` of the two P2M theorems |
| `RH.PrimeTuples.familyCover_isCurveOver` | same | `IsCurveOver K M`, no hypothesis: every residue field of `M` is finite over `K` |
| `RH.PrimeTuples.FrobeniusLift.familyFactor_eq` | same | `gᵢ + t` with coefficients written through `K` |

## The orbit count (P2M, accepted; its Sol is in the import closure of FamilyCover)

Namespace `P2MW.S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.AlgebraicCurve.BombieriCount`,
file `Vendor/P2M/Sol/S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.lean`.

| name | line | what it gives |
|---|---|---|
| `galPlaceAction`, `gal_smul_def` | 66, 71 | `G` acts on `Place K M` by `τ • W = ofAlgAut (τ.restrictScalars K) • W` (`rfl`) |
| `restrict_restrictAlong` | 37 | `(ψ^*W)|_L = φ^*(W|_L)` from `ψ ∘ ι = ι ∘ φ`: a twisted fixed `W` lies over a fixed point of `φ` |
| `restrict_gal_smul` | 75 | `(τ • W)|_L = W|_L` |
| `sum_fiberOver_card_stabilizer` | 96 | `Σ_{W over P} |Stab W| = |G|`: transitivity on fibres, orbit–stabiliser |
| `card_filter_smul_eq` | 117 | `#{τ : σ • W = τ • W} = |Stab W|` |
| `solution` (the theorem `AlgebraicCurve.finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard`) | 145 | its proof: `N_τ`-sets are filters of the finite set `X = ⋃_{P ∈ Fix φ} fibre(P)`, and `Σ_τ N_τ = Σ_{W ∈ X} #{τ : ψ^*W = τW}` (`hSeq`, `hswap`, `hinner`): copied for the class-restricted sum |
| FLT `AlgebraicCurve.Place.exists_algEquiv_smul_eq_of_restrict_eq` | Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_exists_algEquiv_smul_eq_of_restrict_eq.lean | `G` transitive on each fibre |
| FLT `AlgebraicCurve.Place.fiberOver`, `mem_fiberOver` | Vendor/FLT/Definitions/Def_AlgebraicCurve_PlacesOverDVR.lean:453,457 | the finite fibre over a place of `L` |

## The points of the line fixed by `t ↦ t^Q` (P2M, accepted)

| name | file:line | what it gives |
|---|---|---|
| `AlgebraicCurve.RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow` | Vendor/P2M/Theorems/…_X_pow.lean:13 | `Fix φ` finite, `#Fix φ = Q + 1` |
| `P2MW.S_…_X_pow.AlgebraicCurve.RatFuncFrobFix.restrictAlong_placeOfPoint` | Vendor/P2M/Sol/S_AlgebraicCurve_RationalFunctionField_…_X_pow.lean:89 | `φ^*(t = a) = (t = a^Q)`: each `c ∈ k` gives a fixed point |
| `…RatFuncFrobFix.X_mem_placeOfPoint`, `inv_X_pow_sub_C_mem_placeOfPoint_iff` | same:31,46 | `t ∈ O_a`; `(t − a)⁻¹ ∉ O_a`: `t ≡ a` at the place `t = a` |
| `AlgebraicCurve.RationalFunctionField.placeOfPoint`, `placeOfPoint_injective` | Vendor/FLT/Definitions/Def_AlgebraicCurve_RatFuncPlaces.lean:236,247 | the place `t = a`; injective in `a` |

So `Fix φ` is the `Q` points `t = c`, `c ∈ k`, and one more (it is `∞`; the count `Q + 1` is all that is used).

## Places, residues, twists (FLT)

| name | file:line | what it gives |
|---|---|---|
| `AlgebraicCurve.Place`, `Place.ext`, `ResidueField`, `Algebra K v.toValuationSubring` | Def_AlgebraicCurve_DivisorClassGroup.lean:22–100 | a place is a DVR `O_W ⊋ K` of `M`; `κ(W) = O_W / m_W` |
| `AlgebraicCurve.IsCurveOver.finite_residueField` | Def_AlgebraicCurve_IsCurveOver.lean:33 | `κ(W)` finite over `K`, so `K ≅ κ(W)`; in the proof this comes as `Place.isRational_of_isAlgClosed` (below), and the residues stay in `κ(W)` with `k` acting through `K` |
| `AlgebraicCurve.Place.mem_of_eval_monic_eq_zero` | Def_AlgebraicCurve_PlacesOverDVR.lean:58 | a root of a monic polynomial with coefficients in `O_W` lies in `O_W`: the `ρᵢₐ` are in `O_W` |
| `AlgebraicCurve.Place.restrict_toValuationSubring` | Def_AlgebraicCurve_DivisorPushPull.lean:286 | `O_{W|L} = O_W ∩ L` |
| `Place.restrictAlong` | Def_AlgebraicCurve_Correspondence.lean:204 | `O_{ψ^*W} = ψ⁻¹(O_W)` (`Iff.rfl`) |
| `SemilinearAut.smul_toValuationSubring`, `inv_smul_def`, `toRingAut_ofAlgAut`, `ofAlgAut` a monoid hom | Def_AlgebraicCurve_BaseChangeGalois.lean:60–140 | `O_{τW} = τ(O_W)`, `x ∈ O_{τW} ↔ τ⁻¹x ∈ O_W` |

## Finite fields and permutations (Mathlib; the tree's Rabin test is the model)

| name | what it gives |
|---|---|
| `RH.DedekindGalois.irreducible_mod_of_frob` (Vendor/Whole/Dec31/DedekindGalois/Rabin.lean:69) | model: Frobenius period of a root, `minimalPeriod`, `IsPeriodicPt`; stated over `ZMod p` for `ℤ[X]`, so not applied |
| `RH.DedekindGalois.rho_pow_smul`, `card_le_of_roots` (Cycles.lean:81,100) | model: `β(σ^j a) = β(a)^{p^j}`; `n` distinct roots force degree `≥ n` |
| `FiniteField.frobeniusAlgHom`, `Polynomial.aeval_algHom_apply` | `p(x^Q) = p(x)^Q` for `p ∈ k[X]` |
| `minpoly.eq_of_irreducible`, `IntermediateField.adjoin.finrank`, `Module.card_eq_pow_finrank` | `#k⟮x⟯ = Q^n` for a root `x` of an irreducible `f` of degree `n` |
| `IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic`, `AlgHom.equalizer`, `Algebra.adjoin_le_iff` | `k⟮x⟯ = k[x]` is fixed by `y ↦ y^{Q^d}` once `x` is |
| `FiniteField.X_pow_card_sub_X_natDegree_eq`, `Polynomial.card_roots'` | `#{y : y^{Q^d} = y} ≤ Q^d`, so `x^{Q^d} = x` forces `n ≤ d` |
| `Function.minimalPeriod`, `Function.iterate_injOn_Iio_minimalPeriod`, `Finset.eq_univ_of_card` | the Frobenius orbit of a root has `n` points: the permutation is transitive |
| `Equiv.Perm.IsCycle.sameCycle`, `SameCycle.exists_pow_eq'`, `sameCycle_inv` | `IsCycle ∧ support = univ` ⟺ transitive (for `n ≥ 2`) |
| `Irreducible.separable` (`PerfectField k`), `Polynomial.Separable.of_dvd`, `nodup_roots`, `roots_multiset_prod_X_sub_C` | separable residue polynomial: its roots `r_W(ρᵢₐ)` are distinct |
| `Polynomial.card_le_degree_of_subset_roots` | a factor vanishing at all `n` roots has degree `≥ n` |

## Added on the coordinator's pointer (2027-01-01): GenusBound and LineCover, built

| name | file:line | what it gives | used |
|---|---|---|---|
| `RH.PrimeTuples.GenusBound.residue_X_of_restrict_eq` | Vendor/Whole/Jan01/PrimeTuples/GenusBound.lean:115 | over `t = c`, `t ∈ O_W` and its residue is `c` | yes (`frob_data`) |
| `GenusBound.liftFactor`, `map_residue_liftFactor` | same:207,227 | `gᵢ + t` over `O_W`; reduced, it is `gᵢ + c` over `κ(W)` | yes |
| `GenusBound.root_mem` | same:241 | the roots of `gᵢ + t` lie in `O_W` (through FLT `mem_of_eval_monic_eq_zero`) | yes |
| `GenusBound.isRoot_liftFactor` | same:250 | each `ρᵢₐ` is a root of the lifted factor: its residue is a root of `gᵢ + c` | yes |
| `GenusBound.not_separable_map_of_isRoot` | same:35 | two roots with one residue make the reduction inseparable: distinct residues at a separable `c` | yes |
| `GenusBound.apply_mem_and_residue_eq` | same:64 | a stabiliser element keeps residues | model for `residue_twist` (there `σW = W`; here `ψ^*W = τW` with `ψ` not invertible, so restated by the unit/inverse argument) |
| `GenusBound.ramificationIndex_eq_one_of_separable`, `eq_one_of_mem_stabilizer` | same:263,288 | trivial stabiliser over separable points | not needed: the count is `Σ_W #{τ : ψ^*W = τW} = |G|` per fibre, and the class condition is checked for every such `τ` |
| `AlgebraicCurve.Place.isRational_of_isAlgClosed` | Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_isRational_of_isAlgClosed.lean | `κ(W) = K` for `M` finite over `K(t)` | yes (`residue_twist`) |
| `RH.PrimeTuples.LineCover.{placeAction, card_stabilizer_eq}` | Vendor/Whole/Jan01/PrimeTuples/LineCover.lean:264,307 | the same action and orbit–stabiliser | not needed: the P2M `BombieriCount` lemmas above are stated for exactly the sets of `twistedCount` |

## Patterns that found nothing

- `r_W(ψ y) = r_W(τ⁻¹ y)` under `ψ^*W = τW` with `ψ` an endomorphism: not in the tree (GenusBound's `apply_mem_and_residue_eq` is
  the case `ψ = 1`); proved here as `residue_twist`.
- "irreducible over `𝔽_q` ⟺ Frobenius is an `n`-cycle on the roots": not in the tree (Rabin's test is the one-way, `ℤ[X]` form), not in Mathlib.
