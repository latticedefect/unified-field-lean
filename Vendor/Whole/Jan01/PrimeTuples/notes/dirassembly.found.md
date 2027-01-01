# DirAssembly.lean: what the tree and Mathlib already have (2027-01-01)

Part G of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`, `RH.PrimeTuples.prime_tuples_odd`: for every finite `F`
with `char F ≠ 2`, `n ≥ 2`, distinct `hᵢ` of degree `< n`,
`|nᵐ N − qⁿ| ≤ ((2m²n + 1)((n!)ᵐ + nᵐ + 1) + 16(m+1)²n^{m+2}) q^{n−1} √q`, along the lines `dirLine n a + t·v`.
Searched with `lean_tree_search` over every folder (`dirLine|dirGoodCount|dirBadCount`, `dirCycleClass|card_cycleClass|card_fullCycles`,
`schwartz_zippel_totalDegree`, `MvPolynomial.eval a … = 0).card`, `every monic … exactly one|sum_monicOf`,
`bijective_iff_injective_and_card`) and `lean_local_search` (`monicOf`, `separable_prod`). Read whole: `Assembly.lean` (the model),
`DirCover.lean`, `FamilyCover.lean`; the main statements and helpers of `DirMorse`, `DirLift`, `DirMonodromy`, `DirClasses`,
`DirGenus`, `DirWeil`, `ChowlaAll/Reduce.lean` (`monicOf` API), `ChowlaMany/Many.lean` (`bad_card_le_many`).
All oleans below are built; `DirWeil.olean` landed 16:50 (real import, no pending copy).

## The cover along `v` (tree, used as they are)

| path:line | name | statement | use |
|---|---|---|---|
| PrimeTuples/DirMorse.lean:1187 | `RH.PrimeTuples.dir_good_lines` | `char ≠ 2` ⊢ ∃ `v` (`deg v + 1 = n`, separable) ∃ `Φ ≠ 0`, `totDeg Φ ≤ 16(m+1)²n²`, off `Φ = 0`: `gᵢ = dirLine n a + hᵢ` coprime to `v`, `hmorse`, `hone` | `v`, `Φ`; the good lines. `v` is not stated monic: `t = coeff_{n−1}(f)/lc v` |
| PrimeTuples/DirMorse.lean:354 | `DirMorse.dirLine_add_monic` | `deg q < n` ⊢ `dirLine n a + q` monic of degree `n` | `hg` for every line; `dirLine n a + t·v` monic |
| PrimeTuples/DirMorse.lean:337 | `DirMorse.coeff_dirLine` | `coeff_j (dirLine n a) = [j = n] + [j < n−1] a_j` | injectivity of `(a, t) ↦ dirLine n a + t·v` |
| PrimeTuples/DirLift.lean:279 | `dirCover_isGalois` | monic degree `n`, `deg v + 1 = n`, coprime, injective ⊢ Galois | instance |
| PrimeTuples/DirLift.lean:285 | `dirCover_isCurveOver` | — | instance |
| PrimeTuples/DirLift.lean:293 | `dirCover_fg` | finitely generated over `K` | `hfg` |
| PrimeTuples/DirLift.lean:299 | `dir_exists_roots` | ∃ `ρ`, `hρ`, `hρinj` | the roots |
| PrimeTuples/DirLift.lean:341 | `dir_frobenius_lift` | `hfull` ⊢ ∃ `ψ` Frobenius, `ψ ∘ ι = ι ∘ frobRat`, `ψ ρ = ρ^Q` | `ψ` |
| PrimeTuples/DirMonodromy.lean:294 | `dir_line_full` | every `π ∈ S_nᵐ` is realised (no condition on `p`) | `hfull`; surjectivity of `blockHom` |
| PrimeTuples/DirMonodromy.lean:100,114,49 | `DirMonodromy.blockHom`, `blockHom_spec`, `rho_injective` | `Gal → ∏ Sym(n)` through the roots | `|G| = (n!)ᵐ`, the cycle class |
| PrimeTuples/DirGenus.lean:54 | `DirGenus.eq_one_of_blockHom_eq_one` | trivial on every block ⊢ `τ = 1` | injectivity of `blockHom` |
| PrimeTuples/DirClasses.lean:250 | `dir_frobenius_class_count` | `|G|·goodCount ≤ Σ_C N_τ ≤ |G|(goodCount + badCount + 1)` | the class count |
| PrimeTuples/DirWeil.lean:79 | `dir_twisted_weil` | `|N_τ − (Q+1)| ≤ 2g√Q` | for each `τ ∈ C` |
| PrimeTuples/DirGenus.lean:359 | `dir_genus_le` | `char ≠ 2` ⊢ `2g ≤ 2m²n·[M : K(t)]` | the genus |
| PrimeTuples/DirGenus.lean:271,293,331 | `DirGenus.dirBadSet`, `mem_dirBadSet_of_not_separable`, `card_dirBadSet_le` | `gᵢ + c·v` inseparable ⊢ `c ∈ dirBadSet`; `# ≤ m(2n − 2)` | `dirBadCount ≤ 2m²n` |
| PrimeTuples/FrobeniusLift.lean | `FrobeniusLift.not_isCoprime_of_common_root` | common root ⊢ not coprime | `v(β) ≠ 0` at a collision |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndo.lean:41 | `AlgebraicCurve.IsFrobeniusEndo.isIntegral` | — | `hψi` |

## From the model `Assembly.lean` (used as they are)

| path:line | name | use |
|---|---|---|
| PrimeTuples/Assembly.lean:44 | `RH.PrimeTuples.primeTupleCount` | the statement's count (not redefined) |
| PrimeTuples/Assembly.lean:385 | `Assembly.card_fullCycles` | `#{n-cycles in S_n} = (n − 1)!` |
| PrimeTuples/Assembly.lean:598 | `Assembly.card_filter_add_right` | not needed: one `Φ`, no recentring |
| PrimeTuples/Assembly.lean:469–595 | proof of `line_bound` | copied with `Kc = 2m²n + 1`, `familyCover` → `dirCover` |
| PrimeTuples/Assembly.lean:311–371 | proof of `badCount_le` | copied for `gᵢ + c·v`: a collision is at `c = −gᵢ(β)/v(β)`, `(gᵢ − gⱼ)(β) = 0` |
| PrimeTuples/Assembly.lean:409–460 | `blockHom_injective`, `blockHom_surjective`, `mem_cycleClass_iff`, `card_cycleClass` | copied for `dirCover`, `dirCycleClass`, `DirMonodromy.blockHom` |

## The split into lines (tree + Mathlib)

| path:line | name | use |
|---|---|---|
| ChowlaAll/Defs.lean:33 | `RH.ChowlaAll.monicOf` | the statement's parametrisation |
| ChowlaAll/Reduce.lean:36,47 | `coeff_monicOf`, `monicOf_injective` | `monicOf n (coeffs of f) = f` for `f` monic of degree `n`; injectivity |
| Mathlib `Fintype.bijective_iff_injective_and_card` | — | `(a, t) ↦ coeffs (dirLine n a + t·v)` is a bijection `F^{n−1} × F → Fⁿ` |
| Mathlib `Equiv.sum_comp`, `Fintype.sum_prod_type` | — | `N = Σ_a dirGoodCount (dirLine n a + hᵢ) v` |

The tree has the split only along `t` (`sum_monicOf_eq`, `fam n a + C t`); the split along `v` is proved here
(`primeTupleCount_eq_dir`).

## The bad lines (Mathlib)

| name | use |
|---|---|
| `MvPolynomial.schwartz_zippel_totalDegree` (Algebra/MvPolynomial/SchwartzZippel.lean) | `#{a : Φ(a) = 0} ≤ 16(m+1)²n² q^{n−2}`, as in `ChowlaMany.bad_card_le_many` |

## Not in the tree (proved in `DirAssembly.lean`)

- `primeTupleCount F n h = Σ_a dirGoodCount (dirLine n a + hᵢ) v` (the split along `v`).
- `dirBadCount g v ≤ 2m²n`.
- `blockHom` bijective on `dirCover`, `#dirCycleClass = ((n − 1)!)ᵐ`.
- `dir_line_bound`: one good line, `|nᵐ A − q| ≤ (2m²n + 1)((n!)ᵐ + nᵐ + 1)√q`.
