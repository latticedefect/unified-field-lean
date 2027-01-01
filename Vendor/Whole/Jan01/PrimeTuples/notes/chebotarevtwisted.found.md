# ChebotarevTwisted.lean: what the tree and Mathlib already have (2027-01-01)

Step 2 of `dag/plans/2027-01-01_prime_tuples_every_degree.md`, `RH.PrimeTuples.chebotarev_twisted`: Chebotarev over `𝔽_{q²}(t)` in
Bombieri's twisted form. Searched: `scripts/search_tree.sh find 'chebotarev'` (no entry), `'twisted fixed'` (nothing),
`'fixedPoints_restrictAlong_comp_algEquiv'`; grep of `Vendor Ports intake docs dag` for the three P2M theorem names, for
`ofAlgAut (τ.restrictScalars K) • W`, `restrictAlong (ψ.comp`, `IsFrobeniusEndo.comp`, `Chebotarev`; grep of
`.lake/packages/mathlib/Mathlib` for the Mathlib lemmas below.

## The three accepted P2M theorems (the inputs)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_RationalFunctionField_finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow.lean:13 | `AlgebraicCurve.RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow` | `K` alg. closed, `1 < Q`, `(Q : K) = 0`, `φ X = X ^ Q` ⊢ `Fix(restrictAlong φ)` finite ∧ `Nat.card = Q + 1` | at `Q = q²`: the line has `q² + 1` points over `𝔽_{q²}` |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.lean:14 | `AlgebraicCurve.finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard` | `M/F'` Galois, `ψ` over `φ`, `Fix φ` finite ⊢ (∀ τ, `N_τ`-set finite) ∧ `finrank F' M * #Fix φ = Σ_τ N_τ` | at `F' = RatFunc K`: `|G| (q² + 1) = Σ_τ N_τ`; its sets are word for word the goal's |
| Vendor/P2M/Theorems/Thm_AlgebraicCurve_natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq.lean:15 | `AlgebraicCurve.natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq` | `K` alg. closed, `IsCurveOver K E`, f.g., `(g+1)² < q`, `ψ` integral, `IsFrobeniusEndo (q^2) ψ` ⊢ `#Fix ψ < q² + 1 + (2g+1) q` | the Weil (Bombieri–Stepanov) upper bound, applied to `ψ ∘ τ` |

## The definitions unfolded

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/FLT/Definitions/Def_AlgebraicCurve_Correspondence.lean:204 | `AlgebraicCurve.Place.restrictAlong` | `w.restrict F` for the algebra `φ.toRingHom.toAlgebra` | membership is `y ∈ restrictAlong φ W ↔ φ y ∈ W` by `Iff.rfl` |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_DivisorPushPull.lean:277,286 | `Place.restrict`, `restrict_toValuationSubring` | `toValuationSubring := w.toValuationSubring.comap (algebraMap F F')` | the comap behind `restrictAlong` |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:66 | `AlgebraicCurve.Place.ext` | `v.toValuationSubring = w.toValuationSubring → v = w` | equality of places |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_BaseChangeGalois.lean:76,88 | `SemilinearAut.ofAlgAut`, `ofAlgAut_smul` | `ofAlgAut σ • x = σ x` | the twist on elements |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_BaseChangeGalois.lean:120,139 | `instSMul (SemilinearAut K F) (Place K F)`, `smul_toValuationSubring` | `(g • v).toValuationSubring = g • v.toValuationSubring` (pointwise image) | the twist on places |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndo.lean:16 | `AlgebraicCurve.IsFrobeniusEndo` | `pow_mem_range : ∀ x, ∃ y, φ y = x ^ ℓ`, `mem_range_pow : ∀ y, ∃ x, φ y = x ^ ℓ` | both range conditions survive `∘ τ` |

## The four helpers: already proved in the tree, in the Sol of `exists_sub_le_sum_divisors_mul_card_places`

Namespace `P2MW.S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.AlgebraicCurve.BombieriLower` (the Sol's olean is built,
Dec 14). That Sol is the finite-field Weil lower bound, and it runs exactly this argument for `Eb/Lb` at line 1197–1239 (`hU`, `hbig`).

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/P2M/Sol/S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.lean:73 | `algEquiv_isIntegral` | `(τ : M →ₐ[K] M).toRingHom.IsIntegral` | — |
| same:76 | `comp_algEquiv_isIntegral` | `ψ` integral ⊢ `(ψ.comp τ).toRingHom.IsIntegral` | integrality of `ψ ∘ τ` (step b) |
| same:80 | `fixedPoints_restrictAlong_comp_algEquiv` | `Fix(restrictAlong (ψ.comp τ)) = {W | W.restrictAlong ψ = ofAlgAut τ • W}` | **the identification (step a)**: `restrictAlong (ψ∘τ) W = (ofAlgAut τ)⁻¹ • restrictAlong ψ W`, then `inv_smul_eq_iff` |
| same:95 | `IsFrobeniusEndo.comp_algEquiv` | `IsFrobeniusEndo Q ψ → IsFrobeniusEndo Q (ψ.comp τ)` | step b |
| same:159 | `lower_of_identity_of_upper` | `card ι · A = Σ N`, `∀ τ, N τ ≤ A + B` ⊢ `A − (card ι − 1) B ≤ N τ₀` | the lower bound (step d) |

The file keeps the three imports of the brief, so these five are restated in `RH.PrimeTuples` with the Sol's proofs (copied by hand,
credited in the docstring), not imported: the Sol imports ten further P2M modules (Repartitions, AdelicIndex, the tensor field lemma,
…) that the statement does not need.

## Mathlib

| path:line | name | statement | use |
|---|---|---|---|
| FieldTheory/Galois/Basic.lean:109 | `IsGalois.card_aut_eq_finrank` | `Nat.card Gal(E/F) = finrank F E` | `Fintype.card (M ≃ₐ[RatFunc K] M) = finrank` |
| RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean:527 | `RingHom.isIntegral_of_surjective` | surjective ⊢ integral | `τ` integral |
| RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean:508 | `RingHom.IsIntegral.trans` | `f`, `g` integral ⊢ `g.comp f` integral | `ψ ∘ τ` integral |
| RingTheory/Valuation/ValuationSubring.lean:835 | `ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem` | `x ∈ g • S ↔ g⁻¹ • x ∈ S` | membership in `τ • W` |
| Algebra/Group/Action/Defs.lean:503 | `inv_smul_eq_iff` | `g⁻¹ • a = b ↔ a = g • b` | last step of the identification |

## Patterns that found nothing

- `chebotarev_twisted`, `twisted fixed`, `Chebotarev` over function fields: the tree's Chebotarev theorems are over number fields
  (OpenAI `Primes.chebotarev`, grh-compact, `ZilberPinkInputFrobenius.ChebotarevBound`); none over `RatFunc K`.
- A two-sided `|N_τ − (q²+1)|` bound: the Sol above proves only the upper `hU` and the averaged lower bound for the curve `F`, not the
  per-`τ` absolute value; that combination is the new statement here.
