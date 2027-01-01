# SignDiscr.lean: what the tree and Mathlib already have (2027-01-01)

Part 2 of `PRODUCT.md`, `RH.PrimeTuples.isSquare_prod_discr`. Searched: `scripts/search_tree.sh 'vandermonde'`, `'discr (∏'`,
`find vandermonde`; grep of `Vendor Ports Theorems Solutions Definitions` for `discr_map`, `IsSquare.*discr`, `Perm.sign`,
`det_permute`, `mem_range_algebraMap_iff_fixed`; grep of `.lake/packages/mathlib/Mathlib`; `lean_local_search`.

## The tree

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Dec30/TwinPrime/Pellet.lean:59 | `RH.TwinPrime.discr_map_of_monic` | `(φ : R →+* S) (hm : f.Monic) : (f.map φ).discr = φ f.discr` | `disc` commutes with `K → L` for the monic `Pᵢ` |
| Vendor/Whole/Dec30/TwinPrime/Pellet.lean:87 | `RH.TwinPrime.discr_prod_X_sub_C` | `(v : Fin n → R) : (∏ i, (X - C (v i))).discr = (Matrix.vandermonde v).det ^ 2` | **the key identity**, already proved (from Stoll's `discr_X_sub_C_mul`); no new resultant computation needed |
| Vendor/Whole/Dec30/TwinPrime/Pellet.lean:178–194 | (inside `quadraticChar_discr_of_irreducible`) | Frobenius on `det (vandermonde v)`: `RingHom.map_det`, `vandermonde (v ∘ π) = (vandermonde v).submatrix π id`, `Matrix.det_permute` | same computation, for every `K`-automorphism instead of Frobenius: `algEquiv_det_vandermonde` |
| Vendor/Whole/Dec19/MordellWeil/Stoll/Mathlib/Polynomial.lean | `Polynomial.discr_X_sub_C_mul` (Stoll) | `((X − C r) * g).discr = g.discr * g.eval r ^ 2`, `g` monic | under `discr_prod_X_sub_C` |
| Vendor/Whole/Jan01/PrimeTuples/Monodromy.lean:38,48 | `ne_zero_of_map_eq_prod`, `mem_rootSet_of_map_eq_prod` | same hypothesis shape `p.map (algebraMap K L) = ∏ i, (X - C (r i))`; roots of `p` in `L` are the `r i` | same pattern for `exists_perm_of_map_eq_prod`; not imported (Monodromy pulls ChowlaMany), the 3-line root argument is redone |
| Vendor/Whole/Jan01/ChowlaAll/Specialize.lean:88 | uses `RH.TwinPrime.discr_map_of_monic` | — | precedent for importing Pellet for it |

Pellet's olean is built (`.lake/build/lib/lean/Vendor/Whole/Dec30/TwinPrime/Pellet.olean`, Dec 30), so the import costs nothing.

## Mathlib

| path:line | name | statement | use |
|---|---|---|---|
| FieldTheory/Galois/Basic.lean:340 | `IsGalois.mem_range_algebraMap_iff_fixed` | `[IsGalois F E] [FiniteDimensional F E] (x : E) : x ∈ Set.range (algebraMap F E) ↔ ∀ f : Gal(E/F), f x = x` | `δ_T` fixed by every `g` lies in `K` |
| LinearAlgebra/Matrix/Determinant/Basic.lean:213 | `Matrix.det_permute` | `(M.submatrix σ id).det = Perm.sign σ * M.det` | `det vandermonde (v ∘ π) = sign π · det vandermonde v` |
| LinearAlgebra/Matrix/Determinant/Basic.lean:330 | `AlgEquiv.map_det` / `RingHom.map_det` (:318) | `f M.det = (f.mapMatrix M).det` | move `g` inside the determinant |
| LinearAlgebra/Vandermonde.lean:218 | `Matrix.det_vandermonde` | `det (vandermonde v) = ∏ i, ∏ j ∈ Ioi i, (v j - v i)` | the docstring's `δᵢ = ∏_{a<b} (ρᵢ b − ρᵢ a)` |
| Algebra/Polynomial/AlgebraMap.lean:413 | `Polynomial.aeval_algHom_apply` | `aeval (f x) p = f (aeval x p)` | `g` sends a root of `Pᵢ` to a root |
| Algebra/Polynomial/AlgebraMap.lean | `Polynomial.eval_map_algebraMap` | `eval x (p.map (algebraMap R A)) = aeval x p` | read `aeval` through `hρ` |
| Algebra/Polynomial/FieldDivision.lean:291 | `Polynomial.monic_map_iff` | `(p.map f).Monic ↔ p.Monic` (field map) | `Pᵢ` monic from `hρ` |
| Data/Fintype/Card.lean:325 | `Finite.surjective_of_injective` | injective self-map of a finite type is surjective | the root map is a permutation |
| Algebra/BigOperators/Group/Finset/Defs.lean:832 | `Units.coe_prod` | `↑(∏ i ∈ s, f i) = ∏ i ∈ s, ↑(f i)` | with `Int.cast_prod`: `∏ (sign πᵢ : L) = 1` from `hT` |
| Algebra/BigOperators/Ring/Finset.lean | `Int.cast_prod` | cast of a product | same |

## Helpers written here, and the patterns that found nothing

* `exists_perm_of_map_eq_prod`: a `K`-automorphism permutes the injectively indexed roots. Patterns: `exists_perm`, `rootSet` +
  `AlgEquiv` + `Perm`, `galActionHom` (Mathlib's `Gal.galAction` acts on `rootSet`, not on an index `Fin n`; Monodromy's `rootEquiv`
  goes the other way). Nothing with an index type.
* `det_vandermonde_comp_perm`, `algEquiv_det_vandermonde`: Pellet has them inline for Frobenius and `finRotate` only; grep
  `vandermonde.*Perm`, `det_vandermonde_comp`, `vandermonde_comp` in Mathlib and the tree: nothing.
* The discriminant identity was not rewritten: `RH.TwinPrime.discr_prod_X_sub_C` is it.
