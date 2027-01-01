# TwistedWeil.lean: what the tree and Mathlib already have (2027-01-01)

Step 2e of `dag/plans/2027-01-01_prime_tuples_every_degree.md`, `RH.PrimeTuples.twisted_weil`:
`|N_τ − (Q + 1)| ≤ 2 g_M √Q` for every `Q = #k`. Searched with `lean_local_search` (`natCard_fixedPoints_restrictAlong`,
`isCurveOver_of`, `span_fixedPoints`, `constantFieldDescent`, `frobeniusSubfield`), `lean_tree_search` over every folder
(`IsFrobeniusEndo`, `φ x = x ^`, `twisted model`, `span.*fixedPoints|Galois descent`), and read the two VonKoch files and the
P2M/FLT statements below whole.

## The Weil input: two accepted theorems in the geometric genus, no `ConstantsAreBase`, no genus comparison

The brief's route (`RH.FFAllCurves.lightCone` on the model, `RH.FFCurves.pointCount_eq_fixedPoints`,
`genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed`) needs `ConstantsAreBase k F₀` and `EssFiniteType k F₀` of the
model. The record has the same Weil statement already phrased on the geometric curve, with `genusFF K F` and the fixed points of
`φ` on `F`, from any model `F₀` with `K·F₀ = F` and `φ = x^{#k}` on `F₀`; it needs only `IsCurveOver k F₀` and f.g.:

| path:line | name | what it gives |
|---|---|---|
| Vendor/FLT/Theorems/Thm_AlgebraicCurve_exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension.lean:14 | `AlgebraicCurve.exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension` | `P ∈ ℤ[X]` monic, degree `2·genusFF K F`, `P(0) = q^g`, `#Fix((φ^*)^[n]) = q^n + 1 − Σ_{z ∈ roots P} z^n` (zeta rationality, place language) |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq.lean:14 | `AlgebraicCurve.norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq` | every root of that `P` has `‖z‖ = √q` (RH for the curve) |
| Vendor/Whole/Dec12/VonKoch/FFAllCurves.lean:29 | `RH.FFAllCurves.lightCone` | the same Weil in `pointCount` form on `F₀/k`; not used: needs `ConstantsAreBase k F₀`, `EssFiniteType` |
| Vendor/Whole/Dec12/VonKoch/FFCurves.lean:93 | `RH.FFCurves.pointCount_eq_fixedPoints` | `#Fix((φ^*)^[r]) = pointCount k F₀ r`; not needed once the two above are used |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed.lean:14 | `AlgebraicCurve.genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed` | `genusFF K F = genusFF k F₀` (needs `ConstantsAreBase`); not needed: the two above are in `genusFF K F` |

## The twist

| path:line | name | what it gives |
|---|---|---|
| Vendor/Whole/Jan01/PrimeTuples/ChebotarevTwisted.lean:53 | `RH.PrimeTuples.comp_algEquiv_isIntegral` | `ψ ∘ τ` integral |
| same:59 | `RH.PrimeTuples.fixedPoints_restrictAlong_comp_algEquiv` | `Fix((ψ∘τ)^*) = {W : ψ^*W = τW}`: `twistedCount` is a fixed-point count |
| same:77 | `RH.PrimeTuples.isFrobeniusEndo_comp_algEquiv` | `ψ ∘ τ` is a Frobenius endomorphism: its range is `M^Q`, so `μ = (ψ∘τ)⁻¹ ∘ (·)^Q` is defined |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndo.lean:16 | `AlgebraicCurve.IsFrobeniusEndo` | `pow_mem_range : ∀ x, ∃ y, φ y = x^ℓ` |

## The model `F₀ ⊆ {x : ψ(τx) = x^Q}`

Plan: `μ(x)` = the `y` with `ψ(τ y) = x^Q`; it is additive and `c ↦ c^Q`-semilinear over `K`, and on a root `μ(ρ) = τ⁻¹ρ`
(`ψ(τ τ⁻¹ρ) = ψρ = ρ^Q`), so it preserves `W = span_{k_d}(roots)` (`d = orderOf τ`, `k_d ⊆ K` of degree `d`) with `μ^d = 1` there.
Galois descent for `Gal(k_d/k) = ⟨Frob⟩` acting by powers of `μ` puts every root in the `k_d`-span of finitely many `μ`-fixed
elements `S` of `W`. `F₀ = k(t)(S)`: finite over `k(t)` (every element of `W` is integral over `k(t)`: the roots are roots of
`gᵢ + t`), so a curve over `k`, f.g., and `K·F₀ ∋ t, roots`, so `K·F₀ = M`. (No commuting of `ψ` with `G` is needed.)

| path:line | name | what it gives |
|---|---|---|
| Vendor/FLT/Theorems/Thm_Submodule_span_fixedPoints_semilinear_eq_top.lean:7 | `Submodule.span_fixedPoints_semilinear_eq_top` | Galois descent: `V` an `L`-module with a semilinear action of `Gal(L/K)`, `L/K` finite Galois ⊢ `span_L (V^G) = ⊤` |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField.lean:10 | `AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField` | `k` perfect, `x` transcendental, `F` finite over `k⟮x⟯` ⊢ `IsCurveOver k F` (no separability) |
| Vendor/Whole/Jan01/PrimeTuples/FrobeniusLift.lean:294 | `RH.PrimeTuples.FrobeniusLift.familyCover_induction` | a property of `L`, the roots, sums and products holds on `M` (gives `K·F₀ = M`) |
| same:222 | `RH.PrimeTuples.FrobeniusLift.algebraMap_mem_adjoin_X` | `L ⊆ K⟮t⟯` inside `M` |
| same:264 | `RH.PrimeTuples.FrobeniusLift.exists_finset_adjoin_eq_top` | f.g. of `F₀` over `k` from `Module.Finite k⟮x⟯ F₀` |
| Vendor/Whole/Jan01/PrimeTuples/FamilyCover.lean:54 | `RH.PrimeTuples.frobRat_X` | `ψ t = t^Q`: `t ∈ F₀` |

## Mathlib

| name | what it gives |
|---|---|
| `FiniteField.Extension k p d`, `FiniteField.finrank_extension`, `FiniteField.natCard_extension` (FieldTheory/Finite/Extension.lean) | the field `k_d` of degree `d` over `k`, Galois, `#k_d = Q^d` |
| `FiniteField.frobeniusAlgEquivOfAlgebraic`, `bijective_frobeniusAlgEquivOfAlgebraic_pow`, `orderOf_frobeniusAlgEquivOfAlgebraic` (FieldTheory/Finite/Basic.lean:363–408) | every `g ∈ Gal(k_d/k)` is `Frob^i`, `orderOf Frob = d`: defines the action `g ↦ μ^i` |
| `IsAlgClosed.lift` | `k_d →ₐ[k] K` |
| `FiniteField.frobeniusAlgHom k M`, `FiniteField.pow_card` | `(x+y)^Q = x^Q + y^Q`; `c^{#k_d} = c` |
| `IsOfFinOrder.pow_eq_pow_iff_modEq` (GroupTheory/OrderOfElement.lean:592) | `Frob^i = Frob^j ↔ i ≡ j [MOD d]` |
| `Submodule.span_induction`, `Submodule.mem_span_finite_of_mem_span`, `Submodule.span_image` | spans; finite subsets |
| `IntermediateField.finiteDimensional_adjoin`, `IntermediateField.adjoin_map`, `Module.Finite.of_restrictScalars_finite` | `k(t)(S)` finite over `k(t)`, moved to `k⟮x⟯` inside `F₀` |
| `RingHom.eqLocusField`, `Subfield.toIntermediateField`, `IntermediateField.adjoin_le_iff` | `{x : ψ(τx) = x^Q}` is a field containing `k(t)`, and `F₀` lies in it |
| `IsIntegral.add`, `IsIntegral.mul`, `IsIntegral.tower_top`, `IsAlgebraic.isIntegral`, `IsAlgebraic.extendScalars`, `transcendental_algebraMap_iff` | integrality of `W` over `k(t)`; `t` transcendental over `k` |
| `Polynomial.card_roots'`, `norm_multiset_sum_le`, `Complex.norm_real` | `|Σ z| ≤ #roots · √Q ≤ 2g√Q` |
