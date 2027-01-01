# Prime k-tuples over `𝔽_q[t]` in every degree (Bary-Soroker): the route and its inputs, 2027-01-01

Tom, 2027-01-01: "Build it" (the `𝔽_q[t]` prime-tuple count, after "we should have solved Prime k-tuples Conjecture", "tripple").

## Target (proved for `p > n`, join 883: `RH.PrimeTuples.prime_tuples_every_degree`)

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

## Step 2 and 3: what the tree has (whole-disk search with lean_tree_search / lean_local_search, 2027-01-01)

Chebotarev over `𝔽_q(t)` is stated nowhere in the tree (every `chebotarev` hit is over number fields: grh-compact
`Lib/ClassField/Chebotarev`, OpenAI `Primes.Chebotarev`, Alpöge `ChebotarevDegreeOne`). Its ingredients are all here:

| piece | in the tree | library |
|---|---|---|
| twisted counts over a Galois cover, `[M:F]·#Fix φ = Σ_τ N_τ` | `AlgebraicCurve.finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard` | P2M (function fields, places) |
| upper bound for a Frobenius-type endomorphism, `Q = q²` | `AlgebraicCurve.natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq` | P2M |
| the line: `Q + 1` fixed places of `t ↦ t^Q` | `RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow` | P2M |
| zeta rationality for Frobenius fixed points | `AlgebraicCurve.exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension` | FLT's P2M |
| twisted Frobenius zeta, every `q = p^f` | `Stacks.Zeta.exists_zeta_roots_of_twistedFrobenius` (`Curves/ZetaFunction/CurveZetaRoots.lean`) | AxiomWeil (schemes) |
| twisted Bombieri–Stepanov (σ), every `q` | `Stacks.BombieriStepanov.mul_sum_deg_le` (`NumberTheory/BombieriStepanov/UpperBound.lean`) | AxiomWeil |
| RH from point counts | `Stacks.TraceFormula.norm_eq_sqrt_of_pointCount`, `norm_eq_sqrt_of_upper_lower` | AxiomWeil |
| trace formula for Galois covers, deck twists (Stacks 03UG) | `EtaleCohomology/Trace/CoverDeckStepEight`, `TwistedFrobeniusCurveWeil`, `ComponentWeilCount` | AxiomWeil |
| Riemann–Hurwitz (tame) | `AlgebraicCurve.hurwitzCanonicalDecomposition_of_tameLocalDifferent`, `two_mul_genus_sub_two_eq_of_degree_canonical` | FLT's P2M |
| Frobenius at a prime ↔ action on roots (Dedekind) | `RH.DedekindGalois.dedekind_frobenius` (over `ℤ`), Mathlib `IsArithFrobAt.exists_of_isInvariant` (any Dedekind domain) | tree, Mathlib |
| Morse polynomials have group `S_n` (inertia transpositions) | `Polynomial.Splits.surjective_toPermHom_of_iSup_inertia_eq_top` (`RingTheory/Polynomial/Morse.lean`) | Mathlib |
| Bertini–Noether | `MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure` | FLT's P2M |
| the generic group `S_nᵐ` | `RH.PrimeTuples.gal_card_prod` (join 863) | tree |

- **2a. Twisted counts: done** (join 872, `RH.PrimeTuples.chebotarev_twisted`): `|N_τ − (q² + 1)| ≤ [M : K(t)] (2g_M + 1) q`. P2M's own lower-bound file
  (`S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places`, namespace `BombieriLower`, lines ~1150–1240) also builds the Galois closure `Eb` of `k̄ ⊗ F`
  over `k̄(x)` with Frobenius lifts `ψL, ψF, ψE` for any function field `F` over a finite `k`: the model for 2b.
- **2b. The cover of the family and its Frobenius lift**: splitting field `M` of `∏(gᵢ + t)` over `K(t)`, `K = 𝔽̄_p`; `ψ` over `t ↦ t^Q`.
- **2c. Twisted counts are Frobenius classes**: at `t = c` unramified, `N_τ = |C_G(τ)| #{c : Frob_c ∼ τ} + O(|G| deg disc)`; the pattern of
  `dedekind_frobenius` with Mathlib's `IsArithFrobAt` over `𝔽_q[t]`.
- **2d. Genus**: FLT's P2M Riemann–Hurwitz for the tame cover (`p > n`).
- **2e. Every `q`**: AxiomWeil's twisted zeta and RH (scheme form) in place of the `q²` bound; needs the bridge from P2M's function field to
  AxiomWeil's curve.
- **3a. Lines keep the group**: Mathlib's Morse theorem, with generation by inertia from Riemann–Hurwitz (no unramified tame covers of `𝔸¹`).
- **3b. Assembly** on lines, Schwartz–Zippel for the bad ones (`RH.ChowlaMany.bad_card_le_many` pattern).

## The fixed statements, all parts at once (2027-01-01, after "sandbag")

Shared definitions, built: `FamilyCover.lean` (`familyCover k g` = splitting field of `∏ᵢ(gᵢ + t)` over `𝔽̄_q(t)`, `frobRat`, `cycleClass`,
`twistedCount`, `classCount`, `goodCount`, `badCount`). One agent per file, all running in parallel:

| part | file | main theorem | rests on |
|---|---|---|---|
| 2b | `FrobeniusLift.lean` | `frobenius_lift` (ψ over `t ↦ t^Q` with `ψ(ρ) = ρ^Q`), `familyCover_isGalois`, `familyCover_isCurveOver`, `familyCover_fg`, `exists_roots` | splitting-field lift; P2M `BombieriLower` Frobenius lifts |
| 2c | `FrobeniusClasses.lean` | `frobenius_class_count`: `|G|·goodCount ≤ Σ_{τ∈C} N_τ ≤ |G|·(goodCount + badCount + 1)` | residues at `t = c`, transitivity on fibers, Frobenius on roots |
| 2d | `LineCover.lean`, `GenusBound.lean` | `closure_stabilizers_eq_top` (a tame cover of the line is generated by inertia over finite points); `genus_familyCover_le`: `2g ≤ (m²n + 1)|G|` | FLT P2M Riemann–Hurwitz `two_mul_genus_sub_two_eq_of_degree_canonical` |
| 2e | `TwistedWeil.lean` | `twisted_weil`: `|N_τ − (Q + 1)| ≤ 2g√Q`, every `Q` | the tree's Weil for every curve over every finite field `RH.FFAllCurves.lightCone` (Dec12 VonKoch), `RH.FFCurves.pointCount_eq_fixedPoints`, descent FLT `Submodule.span_fixedPoints_semilinear_eq_top` for the twisted model `{x : ψ(τx) = x^Q}` |
| 3a | `LineMonodromy.lean` | `line_full`: Morse blocks and one collision at a time give every `π ∈ S_nᵐ` | `closure_stabilizers_eq_top`, Mathlib Morse (`toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia`), `ClosureSwap` |
| 3b | `Assembly.lean` | `prime_tuples_every_degree`: for `p > n`, distinct `hᵢ` of degree `< n`, `|nᵐ N − qⁿ| ≤ C(n, m) q^{n−1}√q` with `C = (m²n+1)((n!)ᵐ + nᵐ + 1) + 10m²n^{m+2}` | all of the above; ChowlaMany's `PhiMany` recentred at each shift for the bad lines |

2e needs no bridge to AxiomWeil's schemes: the tree already has Weil for every curve over every finite field in P2M's place language
(`lightCone`, Dec12), so the twisted count is the point count of the twisted model. AxiomWeil's `Stacks.Zeta.exists_zeta_roots_of_twistedFrobenius`
is the scheme form of the same statement.

## Order of work

1 (each factor: join 857; the product `S_nᵐ`: join 863; done), 2a (join 872, done); 2b–3b against the fixed statements above.
The six parallel agents were killed ~14:20 by an out-of-memory crash (found-tables for 2b, 2d, 3a, 3b and drafts of
`FrobeniusLift`, `LineCover`, `LineMonodromy` survived in `notes/` and the folder). Restarted two at a time: 2d (`LineCover` first) and 2b;
then 2c, 3a, 2e, 3b as slots free.
- **2b done** (14:51): `FrobeniusLift.lean`, all seven theorems (`frobenius_lift`, `familyCover_isGalois`, `familyCover_isCurveOver`,
  `familyCover_fg`, `exists_roots`, `frobRat_isFrobeniusEndo`, `frobRat_isIntegral`), standard axioms. 2c started in its slot.
- **2d done** (LineCover 14:47, GenusBound 15:03): `closure_stabilizers_eq_top` (a tame Galois cover of the line is generated by
  the stabilizers over finite points; Riemann–Hurwitz forces the fixed field of their closure to be `K(t)`) and `genus_familyCover_le`
  (`2g ≤ (m²n + 1)|G|`; tame because `p > n` kills every element of order `p`; unramified wherever each `gᵢ + c` is separable).
  Standard axioms. 3a started in its slot.
- **3a done** (15:17): `LineMonodromy.lean`, `line_full`: per-block Morse (`hmorse`) and at most one inseparable block per point
  (`hone`) make every stabilizer the identity or one transposition inside one block; `closure_stabilizers_eq_top` generates `G` by them;
  each `gᵢ + t` is irreducible over `K(t)` (Gauss), so each block is the full `S_n` and `G = S_nᵐ`. Standard axioms. 2e started in its slot.
- **2c done**: `FrobeniusClasses.lean`, `frobenius_class_count`: over each of the `Q + 1` fixed places of `t ↦ t^Q`, a Galois element `τ`
  with `ψ^*W = τW` acts on the residues of the roots as the inverse Frobenius, so it is an `n`-cycle on every block iff every `gᵢ + c` is
  irreducible over `k`; good points give `|G|`, separable non-good points `0`, inseparable points and the leftover place at most `|G|`.
  Standard axioms. 3b started, with `twisted_weil` pending until 2e lands.
- **2e done**: `TwistedWeil.lean`, `twisted_weil`: `|N_τ − (Q + 1)| ≤ 2g√Q` for every `Q`. The twisted model `F₀ = k⟮t⟯(S)` is built by
  Galois descent (`descent`, FLT `Submodule.span_fixedPoints_semilinear_eq_top`, with `μ = (ψτ)⁻¹ ∘ (·)^Q` permuting the roots); Weil on it is
  FLT's zeta rationality `exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension` with P2M's
  `norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq`, in the geometric genus. Standard axioms.
- **3b done** (15:41): `Assembly.lean`, **`RH.PrimeTuples.prime_tuples_every_degree`**: for `p > n ≥ 2` and distinct shifts of degree `< n`,
  `|nᵐ N − qⁿ| ≤ ((m²n+1)((n!)ᵐ + nᵐ + 1) + 10m²n^{m+2}) q^{n−1} √q`, every `q`. Standard axioms. **The target is proved** (join 883).
  Left open: characteristic `p ≤ n` (wild ramification).
