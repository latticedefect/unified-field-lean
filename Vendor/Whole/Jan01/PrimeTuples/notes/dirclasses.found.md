# DirClasses.lean: what the tree already has (2027-01-01)

`RH.PrimeTuples.dir_frobenius_class_count`: `|G| · dirGoodCount ≤ Σ_{τ ∈ C} N_τ ≤ |G| · (dirGoodCount + dirBadCount + 1)` for
`M = dirCover k g v`, the splitting field of `∏ᵢ (gᵢ + t·v)` over `K(t)`, `K = k̄`, with `ψ` a lift of `t ↦ t^Q` and
`C = dirCycleClass ρ`. Part B of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`.

Searched over the whole tree: `lean_local_search` `dir_frob`, `frobRat_isIntegral`; `lean_tree_search`
`dirClassCount|dir_frobenius_class_count|residue_twist|frob_data` and `restrictAlong ψ hψi = SemilinearAut.ofAlgAut` (every
folder). Nothing for the family `gᵢ + t·v` beyond the definitions and the residue helpers below; the twisted-residue argument
exists only in `FrobeniusClasses.lean`, stated for `familyCover`. Read whole: `FrobeniusClasses.lean`, `DirCover.lean`,
`FamilyCover.lean`, `DirMonodromy.lean`; GenusBound l. 1–262; DirInfinity l. 160–185; the P2M `BombieriCount` signatures.

## The model (join 883, built, standard axioms)

| name | file:line | what it gives | used here |
|---|---|---|---|
| `RH.PrimeTuples.frobenius_class_count` | Vendor/Whole/Jan01/PrimeTuples/FrobeniusClasses.lean:470 | the same count for `gᵢ + t` | its proof copied with `t·v` |
| `FrobeniusClasses.sameCycle_of_isCycle`, `isCycle_of_sameCycle` | same:52,58 | `IsCycle ∧ support = univ` ⟺ transitive (`n ≥ 2`) | directly (family-independent) |
| `FrobeniusClasses.sameCycle_of_irreducible` | same:143 | irreducible over `𝔽_Q` ⇒ one Frobenius orbit on the roots | directly |
| `FrobeniusClasses.irreducible_of_sameCycle` | same:181 | one Frobenius orbit on `n` distinct roots ⇒ irreducible | directly |
| `FrobeniusClasses.isUnit_mk_iff` | same:262 | units of a valuation ring | directly |
| `FrobeniusClasses.mem_ofAlgAut_smul_iff`, `fix_iff`, `residue_twist` | same:244,254,281 | `ψ^*W = τW` ⇒ `r_W(ψ y) = r_W(τ⁻¹ y)` | restated for `dirCover` (stated for `familyCover k g`; same proofs) |
| `FrobeniusClasses.exists_perm` | same:328 | `τ` permutes each block | replaced by `DirMonodromy.blockHom` (generic) |
| `FrobeniusClasses.frob_data`, `mem_cycleClass_of_irreducible`, `irreducible_of_mem_cycleClass` | same:353,418,439 | residues are the roots of `gᵢ + c`, `σ⁻¹` is their Frobenius | restated for `gᵢ + c·v` |
| `RH.PrimeTuples.frobRat`, `frobRat_X` | FamilyCover.lean | `t ↦ t^Q` | directly |
| `RH.PrimeTuples.frobRat_isIntegral` | FrobeniusLift.lean | it is integral | directly |

## The family `gᵢ + t·v` (this folder, built)

| name | file:line | what it gives | used |
|---|---|---|---|
| `dirFactor`, `dirCover`, `dirCycleClass`, `dirTwistedCount`, `dirClassCount`, `dirGoodCount`, `dirBadCount` | DirCover.lean | the objects of the statement | yes |
| `DirMonodromy.finLift` | DirMonodromy.lean:131 | `gᵢ + t·v` over `O_W` when `t ∈ O_W` | yes |
| `DirMonodromy.map_subtype_finLift` | same:135 | it maps to `dirFactor` in `M` | yes (roots of the lift) |
| `DirMonodromy.map_residue_finLift` | same:144 | reduced, it is `gᵢ + c·v` over `κ(W)` | yes |
| `DirMonodromy.dir_root_mem` | same:157 | the `ρᵢₐ` lie in `O_W` when `t` does (from `hρ` alone) | yes |
| `DirMonodromy.aeval_rho`, `blockHom`, `blockHom_spec` | same:56,100,114 | roots; every `τ` permutes each block | yes |
| `DirInfinity.constO`, `subtype_comp_constO` | DirInfinity.lean:174,178 | the constants in `O_W` | through `finLift` |

## Places and residues (GenusBound, FLT, P2M)

| name | file:line | what it gives | used |
|---|---|---|---|
| `GenusBound.residue_X_of_restrict_eq` | GenusBound.lean:115 | over `t = c`: `t ∈ O_W`, residue `c` | yes |
| `GenusBound.not_separable_map_of_isRoot` | same:35 | two roots with one residue ⇒ inseparable reduction | yes (distinct residues) |
| `Place.isRational_of_isAlgClosed` | Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_isRational_of_isAlgClosed.lean | `κ(W) = K` | yes (`residue_twist`) |
| P2M `BombieriCount.{galPlaceAction, restrict_restrictAlong, restrict_gal_smul, sum_fiberOver_card_stabilizer, card_filter_smul_eq}` | Vendor/P2M/Sol/S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.lean:39–117 | the orbit count over each fixed point; generic in `M` | yes |
| FLT `Place.exists_algEquiv_smul_eq_of_restrict_eq`, `fiberOver`, `mem_fiberOver` | Vendor/FLT/… | `G` transitive on fibres | yes |
| P2M `RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow`, `RatFuncFrobFix.restrictAlong_placeOfPoint` | Vendor/P2M/… | `#Fix(t ↦ t^Q) = Q + 1`; each `t = c`, `c ∈ k`, is fixed | yes |

## What changes from the model

- The factor's degree: `(gᵢ + c·v).natDegree = n` from `deg v < n` (`natDegree_add_eq_left_of_natDegree_lt`), where the model had
  `natDegree_add_C`. This is the only use of `hv`.
- The root membership needs no monicity argument: `dir_root_mem` takes it from `hρ` (the split form is monic).
