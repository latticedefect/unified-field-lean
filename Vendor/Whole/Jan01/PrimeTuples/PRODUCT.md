# The product `S_nᵐ`: the paper proof

Tom, 2027-01-01: "Do the product" (step 1b of `dag/plans/2027-01-01_prime_tuples_every_degree.md`).

Setting: `k` a field, `char k ≠ 2`, `n ≥ 2`, `A = k[c₀, …, c_{n−1}]`, `K = Frac A`, distinct `h₁, …, h_m ∈ k[X]` of degree `< n`,
`Pᵢ = Xⁿ + Σ_{j<n} c_j Xʲ + hᵢ ∈ K[X]` (`RH.PrimeTuples.genericPoly k n + hᵢ`).

**Target** (`gal_card_prod`): `|Gal(∏ᵢ Pᵢ / K)| = (n!)ᵐ`, i.e. the splitting fields of the `Pᵢ` are linearly disjoint and `Gal = S_nᵐ`.

## Part 1, group theory (`SignsForce.lean`, `eq_top_of_signs`)

`G ≤ S_nᵐ` surjecting onto every factor, with `∏_{i∈T} sign(gᵢ)` nontrivial on `G` for every nonempty `T`, is all of `S_nᵐ`.
Induction on `m`, Goursat on `G ≤ S_n^{m−1} × S_n`: the projection `G'` to the first `m − 1` factors satisfies both hypotheses, so
`G' = S_n^{m−1}`; `N = {x : (1, x) ∈ G}` is normal in `S_n` (the last projection is onto), and `G/(N' × N)` is the graph of an isomorphism
`S_n^{m−1}/N' ≅ S_n/N`. If `N ≠ S_n` then `N ≤ A_n` (every proper normal subgroup of `S_n` lies in `A_n`: `n ≥ 5` by
`Equiv.Perm.alternatingGroup_le_of_normal`; `n ≤ 4` by hand), so `sign` factors through `S_n/N`, and `sign ∘ (iso) ∘ (quotient)` is a hom
`S_n^{m−1} → ±1`, hence `∏_{i∈T'} signᵢ` for some `T'` (every hom `S_n → ℤˣ` is trivial or `sign`: `Equiv.Perm.eq_sign_of_surjective_hom`).
On `G` this says `sign(g_m) = ∏_{T'} sign(gᵢ)`: the character of `T' ∪ {m}` is trivial, against the hypothesis. So `N = S_n` and `G = ⊤`.

## Part 2, signs and discriminants (`SignDiscr.lean`, `isSquare_prod_discr`)

`L/K` Galois, `Pᵢ` splitting over `L` as `∏_a (X − ρᵢ(a))` with distinct roots. `δᵢ = ∏_{a<b} (ρᵢ(b) − ρᵢ(a))` (Vandermonde). A `K`-automorphism
`g` acting on the roots of `Pᵢ` by `πᵢ` sends `δᵢ` to `sign(πᵢ) δᵢ` (`Matrix.det_vandermonde`, `Matrix.det_permute`). If
`∏_{i∈T} sign(πᵢ) = 1` for every `g`, then `δ_T = ∏_{i∈T} δᵢ` is fixed, so lies in `K`, and `∏_{i∈T} disc(Pᵢ) = δ_T²` because
`disc(∏_a (X − v_a)) = ∏_{a<b} (v_b − v_a)²` in Mathlib's normalisation (`Polynomial.resultant_deriv`, `resultant_eq_prod_eval`,
`P'(v_a) = ∏_{b≠a} (v_a − v_b)`), and `disc` commutes with `K → L`.

## Part 3, the discriminants are independent (`DiscrNonSquare.lean`, `not_isSquare_prod_discr`)

For nonempty `T`, `∏_{i∈T} disc(Pᵢ)` is not a square in `K`. Shift the coefficients by `h_{i₀}`, `i₀ ∈ T` (`RH.PrimeTuples.shiftMap`):
WLOG `h_{i₀} = 0`, the others nonzero. Identify `A = R[t]`, `R = k[a₀, …, a_{n−2}]`, `c₀ ↦ t`, `c_{j+1} ↦ a_j`: then `Pᵢ` is the tree's
`(famGen n + hᵢ) + t` and `disc Pᵢ = Dgen n hᵢ` (`RH.ChowlaAll.Dgen`). Over `F̄`, `F = Frac R`: `Dgen n 0` is separable of positive degree
in `t` (`RH.ChowlaAll.Dgen_zero_separable`) and coprime to every `Dgen n h`, `h ≠ 0` (`RH.ChowlaAll.resultant_ne_zero_generic`), so it has
a simple root that is a simple root of the product (`RH.ChowlaAll.not_square_of_separable`): the product is not a square in `F̄[t]`, so
not in `F[t]`, so (integrally closed) not in `F(t) = K`. This is the non-square of `RH.ChowlaMany.inner_bound_many`, generic instead of
at a point.

## Part 4, assembly (`Product.lean`, `gal_card_prod`)

Each `Pᵢ` is separable (`disc Pᵢ ≠ 0`, Part 3 at `T = {i}`) with Galois group `S_n` (`RH.PrimeTuples.gal_card_shift`); distinct `Pᵢ, Pⱼ` are
coprime (a common root `ρ` is a root of `hᵢ − hⱼ ≠ 0`, of degree `< n`; `Gal(Pᵢ)` is transitive, so all `n` roots of `Pᵢ` would be). So
`∏ Pᵢ` is separable, `L` its splitting field is Galois, and `Gal(L/K) → S_nᵐ` (action on each root set) is injective with image `G`
surjecting onto each factor (`Gal.restrict_surjective` and step 1). Parts 2 and 3 give the sign hypothesis of Part 1, so `G = S_nᵐ`.
