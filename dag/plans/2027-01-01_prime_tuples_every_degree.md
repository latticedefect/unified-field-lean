# Prime k-tuples over `𝔽_q[t]` in every degree (Bary-Soroker): the route and its inputs, 2027-01-01

Tom, 2027-01-01: "Build it" (the `𝔽_q[t]` prime-tuple count, after "we should have solved Prime k-tuples Conjecture", "tripple").

## Target

For `n ≥ 2`, distinct `h₁, …, h_k ∈ 𝔽_q[t]` of degree `< n`, `q` odd and large against `n, k`:
`N = #{c : Fin n → F | ∀ i, Irreducible (monicOf n c + h i)}` satisfies `|nᵏ N − qⁿ| ≤ C(n, k) q^{n − 1/2}`
(Bary-Soroker, "Hardy–Littlewood tuple conjecture over large finite fields", IMRN 2014).

## Done

- `n = 2`, every `k`, every set of distinct shifts `αᵢX + βᵢ` (join 850, `Vendor/Whole/Jan01/PrimeTuples/`):
  `RH.PrimeTuples.prime_tuples_quadratic`, `prime_tuples_quadratic_limit`; exactly for constant shifts `tupleCount_const`; three constant
  shifts through Legendre's curve `prime_triples_quadratic`. Degree 2 needs no Galois theory: irreducible ⟺ the discriminant is a non-square.
- Fixed `q ≥ 7`, constant shifts, some `f` of every large degree (join 848, `RH.TwinFq.tuples_of_odd_prime`): existence, no density.
- The Möbius side at every `n` and `k` (join 839, `RH.ChowlaMany.chowla_many_point`): the sign of the Frobenius permutation only.

- Step 1, each factor (join 857, `Vendor/Whole/Jan01/PrimeTuples/Monodromy.lean`): over `k(c₀, …, c_{n−1})`, every field `k`, every shift
  `Xⁿ + Σ c_j Xʲ + h` has Galois group of order `n!` (`RH.PrimeTuples.gal_card_shift`). Done through the generic polynomial, not inertia: the renamings of
  `k(x₁, …, x_n)` realise every permutation of the roots and fix the symmetric coefficients (`gal_card_of_symmetric`).

- Step 1, the product (join 863, `Product.lean`, with `SignsForce.lean`, `SignDiscr.lean`, `DiscrNonSquare.lean`): for `char k ≠ 2` and distinct
  shifts, `|Gal(∏ᵢ (f + hᵢ) / k(c))| = (n!)ᵐ` (`RH.PrimeTuples.gal_card_prod`). Step 1 is complete.

## Route for `n ≥ 3`

1. **Monodromy `S_nᵏ`.** Over `K = 𝔽̄_q(a₀, …, a_{n−2}, t)` the splitting field of `∏ᵢ (f_a + hᵢ + t)` has Galois group `S_nᵏ`.
   - Each factor: **done** (join 857, `RH.PrimeTuples.gal_card_shift`). `f_a + h + t` has all its lower coefficients free, so it is the generic
     polynomial shifted, with Galois group `S_n` over every field; no inertia groups were needed.
   - The product: **done** (join 863, `RH.PrimeTuples.gal_card_prod`, `char k ≠ 2`). Not by ramification: given each factor is `S_n`, linear
     disjointness is the independence of the sign characters (`eq_top_of_signs`), the signs are the square roots of the discriminants
     (`isSquare_prod_discr`), and no product of discriminants is a square (`not_isSquare_prod_discr`, from `Dgen_zero_separable` and
     `resultant_ne_zero_generic`).
   So the generic nonvanishing the tree already proved for Chowla is exactly the input the monodromy needs.
2. **Chebotarev over `𝔽_q(t)`, explicit.** For a geometric Galois cover of the `t`-line with group `G` and genus `g`,
   `#{t ∈ 𝔽_q : Frob_t ∈ C} = (|C|/|G|) q + O(|C|(g + deg) √q)` (Fried–Jarden, Prop. 6.4.8). Needs the Weil bound for the Galois
   closure curve and Riemann–Hurwitz for `g`. In the tree: `RH.WeilDischarge.weilConjectures` and `RH.WeilRH.langWeil` (smooth proper
   schemes over `Spec 𝔽_q`), Stepanov for hyperelliptic curves (`P2MW.S_WeilStepanov_weil_stepanov.solution`). Missing: the bridge from a
   finite Galois extension of `𝔽_q(t)` to a smooth proper curve in Mathlib's scheme language, and the point count by Frobenius class.
   The tree's Chebotarev is over number fields (`RH.InputJoins.ZilberPinkInputFrobenius`, `ChebotarevOfBundle`), not this one.
3. **Assembly**, as in `RH.ChowlaAll`: on each line `f_a + t` with `Φ(a) ≠ 0` apply 2 with `C = {n-cycles}ᵏ`, `|C|/|G| = n^{−k}`; Schwartz–Zippel on
   the bad `a` (`bad_card_le_many`).

## Order of work

1 (each factor: join 857; the product `S_nᵐ`: join 863; done), then 2, then 3. Step 2 is the large one and is next.
