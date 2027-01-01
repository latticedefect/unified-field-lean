# DirMonodromy.lean: what the tree and Mathlib already have (2027-01-01)

Target `RH.PrimeTuples.dir_line_full` (part E of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`): for the family
`∏ᵢ (gᵢ + t·v)` over `K(t)`, `K = k̄`, `v` separable of degree `n − 1` coprime to every `gᵢ`, with the Morse conditions along `v`
(`hmorse`: at most one collision of roots of each `gᵢ + c·v`; `hone`: at most one block collides at each `c`), every
`π ∈ ∏ᵢ Sym(Fin n)` is the action of a Galois element on the roots `ρ i a`. No condition on the characteristic.

Searched: `lean_tree_search` over every folder for `dirFactor|dirCover` (only DirCover, DirInfinity: no other session's file
on the direction family), `irreducible_C_mul_X_add_C|irreducible_of_degree_eq_one_of_isRelPrime_coeff` (Mathlib only),
`irreducible_iff_irreducible_map_fraction_map` (55 files; the family's own use is LineMonodromy:336), `blockHom|blockPerm|
IsPretransitive.*rootSet|transitive on the roots` (LineMonodromy, Assembly:409, GrhCompact's unrelated GL blocks),
`isRational_of_isAlgClosed`, `t·v|C RatFunc.X \* .*map`; `lean_local_search` for `irreducible_of_degree_eq_one`,
`IsCoprime map`, and each name below.

## The model and the sibling files (built, read whole)

| path | name | statement | use here |
|---|---|---|---|
| Vendor/Whole/Jan01/PrimeTuples/LineMonodromy.lean | `LineMonodromy.perm_eq_one_of_injective`, `perm_eq_one_or_isSwap`, `card_roots_le_card_image`, `surjective_of_blocks` | generic (any `Fin n`, any group) | steps 2, 5, used as they are |
| same | `blockFun`, `blockPerm`, `blockHom`, `blockHom_spec`, `blockFun_eq_iff`, `exists_eq_rho`, `aeval_rho` | stated for `familyCover` | restated generically (`F ⊆ M`, factors `P i` split as `∏ₐ (X − ρᵢₐ)`), then used for `dirFactor`/`dirCover` |
| same | `exists_residues` | residues at `W` over `t = c`: `gᵢ + c = ∏ₐ (X − f a)`, `σ` keeps `f` | redone for `gᵢ + c·v` (`dir_exists_residues`) |
| same | `familyFactor_irreducible` | `gᵢ + t` irreducible over `K(t)`: `Bivariate.swap`, Gauss | redone: `swap(gᵢ(Y) + X·v(Y)) = C v · X + C gᵢ`, irreducible because `v ≠ 0` and `gᵢ, v` coprime (`hcop`) |
| same | `exists_apply_rho_eq` | irreducible ⟹ transitive on each block | redone for `dirFactor` |
| Vendor/Whole/Jan01/PrimeTuples/DirInfinity.lean (built) | `RH.PrimeTuples.closure_stabilizers_eq_top_of_unramified` | `∞` has trivial stabilizers ⟹ the stabilizers over finite points generate `Gal(M/K(t))`, no tameness | step 3 |
| same | `RH.PrimeTuples.dir_stabilizer_infty` | places over `t = ∞` of `dirCover` have trivial stabilizer (`hg`, `hv`, `hvs`) | `hinf` of step 3 |
| same | `DirInfinity.constO`, `subtype_comp_constO` | `k → O_W`, and its composite with `O_W ⊆ M` is `k → K(t) → M` | the lift of `gᵢ + t·v` to `O_W[X]` at a finite place |
| Vendor/Whole/Jan01/PrimeTuples/GenusBound.lean (built) | `GenusBound.apply_mem_and_residue_eq` | `σW = W` keeps `O_W` and residues | step 2 |
| Vendor/Whole/Jan01/PrimeTuples/FrobeniusLift.lean (built) | `FrobeniusLift.eval_prod_X_sub_C_self` | `∏_b (X − r b)` vanishes at `r a` | roots |
| Vendor/Whole/Jan01/PrimeTuples/DirCover.lean (built) | `dirFactor`, `dirPoly`, `dirCover` | `gᵢ.map constMap + C t · v.map constMap`; product; splitting field | the objects |
| Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_isRational_of_isAlgClosed.lean | `AlgebraicCurve.Place.isRational_of_isAlgClosed` | `K → κ(W)` onto (finite-dimensional over `K(t)`) | residues in `K` |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_PlacesOverDVR.lean:58 | `AlgebraicCurve.Place.mem_of_eval_monic_eq_zero` | root of a monic with coefficients in `O_W` lies in `O_W` | the roots lie in `O_W` when `t` does; the monic is `∏ₐ (X − ρᵢₐ)` itself (from `hρ`), so no degree condition is needed |

## Mathlib

| path | name | statement | use |
|---|---|---|---|
| Mathlib/Algebra/Polynomial/RingDivision.lean:265 | `Polynomial.irreducible_C_mul_X_add_C` | `a ≠ 0`, `IsRelPrime a b` ⊢ `C a * X + C b` irreducible (domain) | `v·t + gᵢ` irreducible in `K[X][t]` |
| Mathlib/RingTheory/Coprime/Basic.lean | `IsCoprime.map`, `IsCoprime.isRelPrime` | | `hcop` over `k` to `K`, coprime to rel. prime |
| Mathlib/Algebra/Polynomial/FieldDivision.lean | `Polynomial.isCoprime_map` | `IsCoprime (p.map f) (q.map f) ↔ IsCoprime p q` | same |
| Mathlib/Algebra/Polynomial/Bivariate.lean:249–280 | `Bivariate.swap`, `swap_X` (`C X ↦ Y`), `swap_map_C` (`p.map C ↦ C p`) | | swap the root variable and `t` |
| Mathlib/RingTheory/Polynomial/GaussLemma.lean | `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` | Gauss over `K[t]` | `K[t]` to `K(t)` |
| Mathlib/Algebra/Polynomial/Degree | `natDegree_C_mul_le`, `degree_lt_degree`, `Monic.add_of_left` | | `gᵢ + t·v` monic in `X` (deg `v` < `n`) |
| Mathlib/FieldTheory/Normal/Basic.lean | `Normal.minpoly_eq_iff_mem_orbit`, `minpoly.eq_of_irreducible_of_monic` | | transitivity on each block |
| Mathlib/FieldTheory/Separable.lean | `separable_prod_X_sub_C_iff` | `∏ₐ (X − f a)` separable ↔ `f` injective | `hone` |
| Mathlib/Algebra/Polynomial/Monic | `monic_prod_of_monic`, `monic_X_sub_C` | | `∏ₐ (X − ρᵢₐ)` monic |

## Patterns that found nothing

- Irreducibility of `g + t·v` over `K(t)`, or the monodromy of a family in a direction `v`: none on disk; proved here.
- A generic (not `familyCover`-typed) block homomorphism: none; `LineMonodromy`'s is typed on `familyCover`, so it is restated for
  any field extension with split factors.

## Plan of the file

1. Generic blocks: `F ⊆ M`, `P i` with `(P i).map = ∏ₐ (X − ρᵢₐ)`, `ρ` jointly injective: `blockHom : Aut_F(M) →* (Fin m → Perm (Fin n))`.
2. `dir_exists_residues`: at `W` with `t ∈ O_W`, `c` the residue of `t`, the residues `f` of the `ρᵢₐ` satisfy
   `gᵢ + c·v = ∏ₐ (X − f a)`, kept by the stabilizer; then `perm_eq_one_or_isSwap` (`hmorse`), `perm_eq_one_of_injective` (`hone`).
3. `closure_stabilizers_eq_top_of_unramified … (dir_stabilizer_infty …)`.
4. `dirFactor_irreducible` (swap + `irreducible_C_mul_X_add_C` + Gauss), `dir_exists_apply_rho_eq`.
5. `LineMonodromy.surjective_of_blocks`.

## Done (2027-01-01)

`Vendor/Whole/Jan01/PrimeTuples/DirMonodromy.lean` proves `RH.PrimeTuples.dir_line_full` as fixed; the queue build of
`Vendor.Whole.Jan01.PrimeTuples.DirMonodromy` inside the memory guard succeeded, `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound`. No condition on the characteristic. Helpers in `RH.PrimeTuples.DirMonodromy`: generic `blockFun`, `blockPerm`,
`blockHom` (`blockHom_spec`, `blockFun_eq_iff`, `exists_eq_rho`, `aeval_rho`) for any `M / F` with split factors; `finLift`
(`gᵢ + t·v` over `O_W`), `map_subtype_finLift`, `map_residue_finLift`, `dir_root_mem`, `dir_exists_residues` (step 2);
`dirFactor_irreducible` (monic and irreducible over `K(t)`: `Bivariate.swap`, `irreducible_C_mul_X_add_C` with `hcop`, Gauss),
`dir_exists_apply_rho_eq` (step 4). Steps 3 and 5 are `closure_stabilizers_eq_top_of_unramified` with `dir_stabilizer_infty`, and
`LineMonodromy.surjective_of_blocks`. The hypothesis `hinj` of the fixed statement is not used (the injectivity of `ρ` carries it),
as in `line_full`.
