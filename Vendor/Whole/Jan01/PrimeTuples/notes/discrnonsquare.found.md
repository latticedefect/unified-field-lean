# `not_isSquare_prod_discr` (Part 3 of PRODUCT.md): what the tree and Mathlib already have

Searched: `sh scripts/search_tree.sh find square`, grep over `Vendor/`, `Theorems/`, `Solutions/`, `Ports/` for `IsSquare`,
`IsIntegrallyClosed`, `FractionRing.*IsSquare`, `discr_map`, and the ChowlaAll / ChowlaMany / PrimeTuples folders read whole;
Mathlib by grep over `.lake/packages/mathlib/Mathlib`.

## Found, used by name

path:line | name | statement | use
---|---|---|---
Vendor/Whole/Jan01/ChowlaAll/Defs.lean:42 | `RH.ChowlaAll.famGen` | `Xⁿ + Σ_{i<n−1} C(aᵢ) X^{i+1}` over `MvPolynomial (Fin (n−1)) F` | the target of `c ↦ (t, a)`
Vendor/Whole/Jan01/ChowlaAll/Defs.lean:47 | `RH.ChowlaAll.Dgen` | `discr ((famGen n + h.map C).map C + C X)` | each shifted discriminant, in `R[t]`
Vendor/Whole/Jan01/ChowlaAll/DiscrNonzero.lean:318 | `Dgen_zero_separable` | `1 ≤ natDegree (Dgen n 0) ∧ Res(D₀, D₀') ≠ 0` | `D₀` separable of positive degree over `F̄`
Vendor/Whole/Jan01/ChowlaAll/ResNonzero.lean:374 | `resultant_ne_zero_generic` | `h ≠ 0`, `deg h < n` → `Res(Dgen n 0, Dgen n h) ≠ 0` | `D₀` coprime to each `D_{hᵢ − h_{i₀}}`
Vendor/Whole/Jan01/ChowlaMany/Many.lean:44 | `RH.ChowlaMany.Dgen_ne_zero` | `h ≠ 0` → `Dgen n h ≠ 0` | the other factor is nonzero
Vendor/Whole/Jan01/ChowlaAll/NonSquare.lean:21 | `isCoprime_of_resultant_ne_zero` | `f ≠ 0`, `deg g ≤ k`, `Res_{deg f, k}(f, g) ≠ 0` → `IsCoprime f g` | separability and coprimality over `F̄`, as in `inner_bound_many`
Vendor/Whole/Jan01/ChowlaAll/NonSquare.lean:31 | `not_square_of_separable` | `D₀` separable, `deg ≥ 1`, coprime to `D₁ ≠ 0` → `¬ ∃ g, D₀ D₁ = g²` over alg. closed | the non-square over `F̄[t]`
Vendor/Whole/Jan01/ChowlaMany/Many.lean:133 | `inner_bound_many` | the same non-square at a point `a` | the pattern copied, generic instead of at `a`
Vendor/Whole/Dec30/TwinPrime/Pellet.lean:59 | `RH.TwinPrime.discr_map_of_monic` | `f` monic → `(f.map φ).discr = φ f.discr` | discr commutes with `A → K` and with `A → R[t]`
Vendor/Whole/Jan01/PrimeTuples/Monodromy.lean:89,106,218,234 | `genMonic`, `coeff_genMonic`, `genericPoly`, `shiftMap` | the generic polynomial, its coefficients, the shift `c_j ↦ c_j − h_j` | coefficients of `Pᵢ`; the shift by `h_{i₀}`
Vendor/Nov01/StepanovNonSquare.lean:92 | (inside `stepanov_square_from_eq`) | `IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.of_pow _ isIntegral_algebraMap)` in `FractionRing K[X]` | the pattern for step 5 (a square in `F̄(t)` is one in `F̄[t]`)
Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean:252 | `IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow` | `IsIntegral R (x^n)`, `0 < n` → `∃ y, algebraMap y = x` | step 5
Mathlib/RingTheory/Polynomial/RationalRoot.lean:139 | `UniqueFactorizationMonoid.instIsIntegrallyClosed` | a UFD is integrally closed | `F̄[t]` integrally closed
Mathlib/RingTheory/Localization/FractionRing.lean:389 | `IsFractionRing.lift_algebraMap` | `lift hg (algebraMap A K x) = g x` | `K = Frac A → Frac(F̄[t])`
Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:741 | `Finset.mul_prod_erase` | `f a * ∏_{s.erase a} f = ∏_s f` | split off `i₀`
Mathlib/RingTheory/Coprime/Lemmas.lean:84 | `IsCoprime.prod_right` | coprime to each → coprime to the product | `D₀` against `∏_{i ≠ i₀} Dᵢ`
Mathlib/RingTheory/Polynomial/Resultant/Basic.lean:140 | `Polynomial.resultant_map_map` | `Res(f.map φ, g.map φ) = φ Res(f, g)` | resultants over `F̄`
Mathlib/Algebra/Polynomial/Degree/Lemmas.lean:293 | `natDegree_map_eq_of_injective` | injective map keeps `natDegree` | degrees over `F̄`
Mathlib/Algebra/Polynomial/Degree/Operations.lean:250 | `monic_of_natDegree_le_of_coeff_eq_one` | `natDegree ≤ n`, `coeff n = 1` → monic | `Pᵢ` monic
Mathlib/Algebra/Polynomial/Degree/Lemmas.lean:78 | `natDegree_le_iff_coeff_eq_zero` | | `natDegree Pᵢ ≤ n`
Mathlib/Algebra/MvPolynomial/Basic.lean:436 | `MvPolynomial.algHom_ext` | | the identification `k[c] ≅ R[t]` has a left inverse

## Helpers written here, with the searches that found nothing

- `toLine : k[c₀, …, c_{n−1}] →ₐ[k] R[t]`, `c₀ ↦ t`, `c_{j+1} ↦ aⱼ`, and its left inverse `fromLine` (`toLine_injective`). Searched `finSuccEquiv`, `optionEquivLeft`
  (Mathlib has them, at `Fin (m + 1)` and `Option σ`; with the tree's `Fin (n − 1)` the casts cost more than a direct `aeval` with an inverse),
  grep `Fin (n - 1)` + `aeval` in ChowlaAll, PrimeTuples: nothing.
- `coeff_famGen`: the coefficients of `famGen`. Grep `famGen.*coeff` : only `totalDegree_famGen_coeff` (Count.lean:133, a degree bound) and
  `coeff_fam_succ` (over a field, for `fam`, DiscrNonzero.lean:253). Written for `famGen`.
- `map_line_eq`: `Pᵢ` under the shift by `h_{i₀}` and `toLine` is the tree's `(famGen n + (hᵢ − h_{i₀})).map C + C t`. Nothing in the tree
  (Monodromy's `gal_card_shift` uses the shift but never the line).
- `isSquare_of_isSquare_algebraMap` (a polynomial over `F̄` that is a square in `F̄(t)` is a square): only inline in
  `stepanov_square_from_eq`; written as a lemma here.
- `genericPoly_add_monic` (`Pᵢ` monic), `line_X`, `line_C` (the shifted line map on generators), `discr_line` (`disc Pᵢ ↦ Dgen n (hᵢ − h_{i₀})`):
  grep `genericPoly.*Monic`, `Monic.*genMonic`: nothing (Monodromy never needed monicity).

Built 2027-01-01: `Vendor.Whole.Jan01.PrimeTuples.DiscrNonSquare`, all five `#print axioms` at `propext, Classical.choice, Quot.sound`.
