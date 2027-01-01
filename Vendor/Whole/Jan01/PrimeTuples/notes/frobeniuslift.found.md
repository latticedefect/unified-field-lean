# FrobeniusLift.lean: what the tree and Mathlib already have (2027-01-01)

Step 2b of `dag/plans/2027-01-01_prime_tuples_every_degree.md`: the family cover `M = familyCover k g` (splitting field of
`∏ᵢ (gᵢ(X) + t)` over `L = K(t)`, `K = k̄`) is Galois, a curve over `K`, finitely generated, its roots enumerate as `ρ i a`,
and the geometric Frobenius `t ↦ t^Q` lifts to `ψ` on `M` with `ψ(ρ) = ρ^Q`. Searched with `lean_local_search`
(`isCurveOver_of`, `expand_char`, `frobeniusAlgHom`, `SplittingField.lift`), `lean_loogle`
(`map _ (expand _ _ _) = _ ^ _`), and read the P2M model `Vendor/P2M/Sol/S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.lean`
(namespace `BombieriLower`, lines 135–157, 500–672, 904–1100).

## The tree's definitions and theorems used

| path:line | name | what it gives |
|---|---|---|
| Vendor/Whole/Jan01/PrimeTuples/FamilyCover.lean:26–58 | `RH.PrimeTuples.Kbar`, `constMap`, `familyFactor`, `familyPoly`, `familyCover`, `frobRat`, `frobRat_X` | the objects; `frobRat = RatFunc.mapAlgHom (expand K Q)`, `frobRat X = X^Q` |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndo.lean:16,39 | `AlgebraicCurve.IsFrobeniusEndo`, `IsFrobeniusEndo.isIntegral` | `pow_mem_range : ∀ x, ∃ y, φ y = x^ℓ`, `mem_range_pow : ∀ y, ∃ x, φ y = x^ℓ`; integrality for `ℓ ≠ 0` (gives `frobRat_isIntegral`) |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_IsCurveOver.lean:15 | `AlgebraicCurve.IsCurveOver` | principal divisors of degree 0, finite residue fields, `Ω[F/K]` free of rank 1 |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental.lean:11 | `AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental` | `K` alg. closed, `x` transcendental, `FiniteDimensional K⟮x⟯ F` ⊢ `IsCurveOver K F` (no separability: needed, `familyCover_isCurveOver` has no hypothesis on `g`, and `X^p + t` is inseparable). Olean built; one extra import |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_isCurveOver_of_transcendental.lean:14 | `AlgebraicCurve.isCurveOver_of_transcendental` | same with `Algebra.IsSeparable K⟮x⟯ F`; in the closure of FamilyCover, but asks separability: not used |
| Vendor/P2M/Sol/S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.lean:615 | `BombieriLower.finite_adjoin_xM` | `Module.Finite K⟮x⟯ M` from `Module.Finite L M` by spanning: the argument copied for `K⟮ι t⟯` |
| same:135 | `BombieriLower.exists_finset_adjoin_eq_top` | f.g. from a finite module; here the generators are taken directly: `ι t` and the root set |
| same:912–981 | `ψΩ`, `ψS`, `isFrobeniusEndo_ψS_pow` | the model: `ψ = (Q-th power) ∘ σ`, range conditions checked on a generating set; here checked on the subalgebra `{y : ∃ z, ψ y = z^Q}` |

## Mathlib

| name | what it gives |
|---|---|
| `FiniteField.frobeniusAlgHom k R`, `frobeniusAlgHom_apply` | `x ↦ x^Q` (`Q = #k`) as a `k`-algebra hom on any commutative `k`-algebra: the `Q`-th power on `K[X]`, on `K`, on `M` (additivity for free) |
| `FiniteField.pow_card` | `c^Q = c` for `c ∈ k` |
| `Polynomial.ringHom_ext` | `f^Q = expand Q (f.map (c ↦ c^Q))` on `K[X]`, both ring homs agree on `C` and `X` |
| `RatFunc.map_apply_div`, `RatFunc.num_div_denom` | `frobRat (p/q) = expand p / expand q`; every `y = num/denom` |
| `IsAlgClosed.exists_pow_nat_eq`, `Polynomial.map_surjective` | `c ↦ c^Q` onto on `K`, so onto on `K[X]`: `mem_range_pow` for `frobRat` |
| `RatFunc.transcendental_X`, `transcendental_algebraMap_iff`, `isAlgebraic_algebraMap` | `t` transcendental over `K`, in `M` too; `t + c ≠ 0` for `c ∈ K` |
| `IsAlgClosed.splits`, `Polynomial.Splits.eq_prod_roots`, `Splits.eq_prod_roots_of_monic`, `Splits.of_dvd`, `Splits.natDegree_eq_card_roots` | `H' = c ∏ (X − β)` over `K`; each factor of `familyPoly` is `∏ (X − ρ)` in `M` with `n` roots |
| `Irreducible.coprime_iff_not_dvd`, `Polynomial.irreducible_X_sub_C`, `Polynomial.dvd_iff_isRoot`, `IsCoprime.mul_right`, `IsCoprime.add_mul_left_right`, `IsCoprime.map` | `gᵢ + t` coprime to `gᵢ'` and to `gⱼ − gᵢ`: no root `β ∈ K` since `t ∉ K` |
| `Polynomial.derivative_map`, `Polynomial.separable_prod`, `IsGalois.of_separable_splitting_field` | `familyPoly` separable, its splitting field Galois |
| `Polynomial.nodup_roots`, `Finset.equivFinOfCardEq` | roots of each factor distinct, enumerated by `Fin n` |
| `Polynomial.SplittingField.lift`, `SplittingField.splits`, `SplittingField.adjoin_rootSet` | the lift of `frobRat` (target `M` as `L`-algebra through `ι ∘ frobRat`, a type synonym); `M` generated over `L` by the roots |
| `aeval_mem_adjoin_singleton`, `IntermediateField.algebra_adjoin_le_adjoin`, `RatFunc.aeval_X_left_eq_algebraMap`, `Polynomial.aeval_algHom_apply` | `ι(L) ⊆ K⟮ι t⟯` |
| `Finite.injective_iff_bijective`, `Equiv.ofBijective` | the permutation `σᵢ` with `ψ'(ρ i a) = ρ i (σᵢ a)^Q` |

## Added on the restart (2027-01-01, after the OOM), as used in the proof

| name | where | what it gives |
|---|---|---|
| `BombieriLower.exists_finset_adjoin_eq_top` | Vendor/P2M/Sol/S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.lean:135 | copied as `FrobeniusLift.exists_finset_adjoin_eq_top`: `familyCover_fg` from `Module.Finite K⟮ι t⟯ M` |
| `Polynomial.modByMonic_add_div`, `modByMonic_X_sub_C_eq_C_eval` | Mathlib | `p = p(r) + (X − r) q`, so `IsCoprime p (X − r)` when `p(r) ≠ 0` (`isCoprime_X_sub_C_of_eval_ne_zero`). `Irreducible.coprime_iff_not_dvd` is not usable here: `IsBezout (RatFunc K)[X]` is not synthesized in this import closure |
| `Polynomial.Splits.mem_range_of_isRoot`, `Splits.eq_prod_roots`, `Multiset.prod_induction` | Mathlib | every root in `K(t)` of a polynomial over `K` lies in `K`; coprimality factor by factor (`isCoprime_add_X`) |
| `RatFunc.transcendental_X`, `isAlgebraic_algebraMap` | Mathlib | `t ∉ K` (`X_ne_algebraMap`) |
| `Polynomial.separable_def`, `derivative_map`, `derivative_of_natDegree_zero`, `Monic.add_of_left`, `natDegree_add_C` | Mathlib | separability and monic degree `n` of `gᵢ + t` |
| `Finset.equivFinOfCardEq`, `Fintype.prod_equiv`, `Finset.prod_coe_sort`, `Finset.prod_eq_multiset_prod`, `Multiset.toFinset_val`, `Multiset.Nodup.dedup` | Mathlib | a split monic separable polynomial is `∏_{a : Fin n} (X − rₐ)`, `r` injective (`exists_fin_roots`) |
| `Polynomial.mem_rootSet'`, `eval_map_algebraMap`, `Algebra.adjoin_induction` | Mathlib | `familyCover_induction`: a property of `L`, the roots, sums and products holds on `M` |
| `RingHom.toAlgebra` on the synonym `FrobeniusLift.Twist g := familyCover k g` | this file | `M` as an `L`-algebra through `ι ∘ frobRat`, the target of `SplittingField.lift` |
| `FiniteField.frobeniusAlgHom k M` | Mathlib | `(x + y)^Q = x^Q + y^Q` in `M`; `Algebra k M` is found through `SplittingField`'s derived instance |
