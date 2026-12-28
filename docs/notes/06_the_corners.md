# 6. The corners: where the quadratic is a symmetry

Written 2026-12-27. Tom: "should this solve the hodge conjecture", "how would we use it torus,", "Prove the Hodge locus",
"did you look for z", "yeah should write up and wire those connections".

## Where it sits

At the first of the four things that recur in the picture, the quadratic `X² − λX + q`. Its two roots are the Frobenius
pair and the two horizons of a hole. When `λ² < 4q` the hole is over-extremal and the roots are complex. This note says
what those complex roots are on a torus: symmetries of it. A symmetry of a torus is a new algebraic class on the square of
the torus.

## What it does for the picture

The tree has had the corners `ρ` and `i` since the 14th, each as a special point of a different body of work: the elliptic
terms of Eichler's trace formula, Turok's two special universes, the SU(3) Yang–Mills torus at `ρ`, the corners of the
billiard. Here they become one thing, read three ways.

1. **A hole.** An over-extremal hole with integer trace `t` and norm `d` has a Frobenius root `τ` in the upper half plane,
   the tree's attractor.
2. **A symmetry.** Take the torus whose shape is that root, `E_τ = ℂ/(ℤτ + ℤ)`. Multiplication by `τ` carries its periods
   into its periods, `τ(aτ + b) = (ta + b)τ − da`: the root is an endomorphism of its own torus, and its matrix on the
   periods has the hole's horizon function as its characteristic polynomial. Conversely, every endomorphism of every
   torus satisfies an integer quadratic `α² − tα + d = 0`, and if it is not real then `t² < 4d`: it is the Frobenius root of
   an integral over-extremal hole.
3. **A Hodge class.** On `E_τ × E_τ` the rational `(1, 1)` classes are the two fibres and the graphs of the endomorphisms.
   A torus whose only endomorphisms are the integers has three; a torus with one more has four. The rank is 3 for every
   shape and jumps to 4 exactly at the imaginary quadratic shapes, which are the roots of the integral over-extremal
   holes. Through the FLT body's uniformization these endomorphisms are the algebraic endomorphisms of the Weierstrass
   curve of `τ`, not only of the lattice.

So "the hole is over-extremal", "the torus has complex multiplication" and "`E × E` has an extra algebraic class" are one
statement. On that surface the hypothesis the tree carries for Spec ℤ, `HodgeHyp`, is a theorem, and Weil's route to the
bound runs with complex multiplication in the place of Frobenius: the Hodge index on `E × E` is the statement that no
such hole is sub-extremal. A real quadratic multiplication breaks the hypothesis and gives a sub-extremal hole.

## The corners in each body of work

- **Eichler.** Every term `(s, n)`, `s² < 4n`, of the trace formula is such a point: its CM point is an endomorphism of its
  torus and `NS` of that torus has rank 4. At `n = 1` the terms are `i`, `e^{2πi/3}` and `e^{iπ/3}`.
- **Turok.** His `x = 0` universe (`m = −1`) has `j = 1728`, the `j` of `E_i`; his `x = 3` universe (`m = ρ`) has
  `j = 0`, the `j` of `E_ρ`. The two values were cited in `RH.CMCorners` because Mathlib has no `j` on `ℍ`; the FLT
  body's lattice `j` makes them theorems, from the symmetry alone: a unit `u` of the lattice with `uⁿ ≠ 1` kills the
  Eisenstein sum `G_n`, so `i⁶ = −1` kills `g₃` and `ρ⁴ = −ρ` kills `g₂`.
- **The SU(3) torus.** At `ρ` every period is an endomorphism, of degree `m² + mn + n²`. So the lattice sum of the SU(3)
  torus is the sum of `deg(α)^{−s}` over the endomorphisms of `E_ρ`, `6 ζ_{ℚ(ζ₃)}(s)`, and the area transform of the
  SU(3) Yang–Mills torus is the Dedekind zeta function of the endomorphism field of the curve, less its edge.
- **The Gowdy space-time.** The symmetry torus at each point has shape `Q + ie^{−P}`. Its `NS` has rank 4 exactly where
  that shape is imaginary quadratic, and the constant vacua at `ρ` and `i` are on that locus.

## The proofs

All in `Vendor/Whole/Dec27/CMTorus/`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for every theorem,
printed by `Axioms.lean`, `AxiomsHodgeLocus.lean`, `AxiomsAlgebraicEnd.lean`, `AxiomsCornerJoins.lean`.

| statement | Lean |
|---|---|
| over-extremal ⟺ root in `ℍ`, an endomorphism of its torus, `NS` of rank 4 | `RH.CMTorus.HodgeLocus.overExtremal_iff_hodge_locus` |
| every endomorphism is an integer quadratic; a non-real one is an over-extremal hole | `endo_quadratic`, `endo_hole`, `endo_overExtremal` |
| the root is an endomorphism, its matrix is the hole | `attractor_mem_endSet`, `attractor_mul`, `charpoly_holeMat` |
| rank 3, and 4 exactly at the imaginary quadratic shapes | `hodge_locus`, `endRank_of_isCM`, `endRank_of_not_isCM` |
| the endomorphisms are those of the algebraic curve | `mem_endSet_iff_algebraic`, `nsRank_eq_four_iff_algEnd` |
| `HodgeHyp` and Castelnuovo–Severi on `E × E` at `ρ`, `i`; at every `τ` | `RH.CMTorus.hodgeHyp_rho`, `castelnuovo_severi_rho`, `hodgeHyp_tau` |
| the Weil bound with a CM element as Frobenius | `RH.CMTorus.weil_ns`, `trace_sq_le_rho`, `weil_tau` |
| Eichler's terms on the locus | `eichler_terms_on_locus`, `eichler_one_corners_on_locus` |
| `j(i) = 1728`, `j(ρ) = 0`, Turok's universes | `jLattice_I`, `jLattice_rho`, `G_eq_zero_of_unit`, `turok_corners` |
| the SU(3) torus is the zeta function of `End(E_ρ)` | `su3_end_zeta`, `su3_torus_end_zeta` |
| the Gowdy family's locus | `gowdy_hodge_locus`, `corners_on_locus` |
| the hypothesis fails off the CM forms | `RH.CMTorus.not_hodgeHyp_indefinite`, `not_weil_indefinite`, `nsRank_sqrt` |
| the stabilizer of `τ` in `SL₂(ℤ)` is the automorphism group of `E_τ`, at every `τ` | `stabEquivAut`, `smul_eq_self_iff`, `normSq_denom_of_fix` |
| `|Aut(E_i)| = 4`, `|Aut(E_ρ)| = 6`; the Brandt weights are `|Aut|/2`, Eichler's terms `2/|Aut|` | `card_aut_I`, `card_aut_ρ`, `corner_weights_aut`, `eichler_weights_aut` |
| Turok's Legendre curves are the CM curves, as curves | `turok_three_iso`, `turok_zero_iso`, `turok_nine_halves_iso`, `iso_of_j_eq` |
| `j` is a complete invariant of lattices up to scaling | `jLattice_eq_iff`, `jLattice_scale`, `G_scale`, `jLattice_eq_zero_iff`, `jLattice_eq_1728_iff` |
| the locus is countable and dense, also on the Gowdy family | `hodge_locus_countable`, `hodge_locus_dense`, `gowdy_locus_dense`, `isCM_gaussian` |
| Tom's Frobenius graphs on `C × C` are the CM graphs on `E × E`; his positivity is the Hodge index | `ns_prim_tau`, `graph_powers_numbers`, `graphPositive_of_end`, `ramanujan_of_end` |

## Added the same evening

Tom: "prove as much as you can". Three of the items left open above are closed.

- **The stabilizers are the automorphism groups.** An element `g` of `SL₂(ℤ)` fixes `τ` exactly when `cτ + d` multiplies
  the periods of `E_τ` with matrix `g`, and then `|cτ + d|² = det g = 1`; this is a bijection from the stabilizer of `τ`
  to the automorphisms of `E_τ`, at every `τ`. With Mathlib's stabilizers, `|Aut(E_i)| = 4` and `|Aut(E_ρ)| = 6`, so the
  Brandt class weights of `RH.CMCorners.corner_weights` are `|Aut(E)|/2` and Eichler's elliptic terms at 167 are
  `H(4) = 2/|Aut(E_i)|`, `H(3) = 2/|Aut(E_ρ)|`. What `RH.CMCorners` cited from Deuring for the corners is now read off the
  torus.
- **`j` classifies.** Mathlib's `j` of the curve of a lattice is the FLT body's lattice `j`, and over `ℂ` two elliptic
  curves with the same `j` differ by a change of variables (Mathlib). So the Legendre curve of every Turok universe with
  `x = 3` is the curve of `ℤρ + ℤ`, and with `x = 0` or `x = 9/2` the curve of `ℤi + ℤ`: the universes are the CM curves,
  not only curves with their `j`. For lattices, `G_n(αL) = α^{−n}G_n(L)`, so `j` is invariant under scaling, and with the FLT
  body's `lattice_eq_of_g2_eq_of_g3_eq` two lattices have the same `j` exactly when one is a scaling of the other.
- **The locus is countable and dense.** Every Gaussian rational `a + it` is on it, so it is dense in `ℍ`; each of its
  points is a root of one of countably many integer quadratics, so it is countable. On the Gowdy family, every shape of the
  symmetry torus is a limit of shapes with `NS` of rank 4.

## The surface was already in the tree

Tom: "we have done this", to an earlier version of the list below, which said no body in the tree builds divisors on a
product of curves. Three do.

- **Tom's `C × C`** (`Vendor/Whole/Dec20/BsdRank`): the graphs `Γ_i` of the powers of Frobenius, their normalized
  intersections `graphNum` (`2, t, t² − 2, …`), and Weil's positivity `GraphPositive t ↔ t² ≤ 4`. `TomSurface.lean`
  reads the lattice of this note on it: on primitive classes the intersection form is minus the trace form
  (`ns_prim_tau`), the graphs of the powers of a CM element have exactly Tom's numbers (`graph_powers_numbers`), and
  Tom's positivity holds for every endomorphism of every torus from the Hodge route (`graphPositive_of_end`,
  `ramanujan_of_end`). The Frobenius graphs on `C × C` and the CM graphs on `E × E` are one lattice.
- **The Hodge index on Pic of a surface** (`Vendor/Nov01/Hodge.lean` §3), from the intersection pairing of OpenAI's
  Seshadri development on a smooth projective complex surface, taken there as named facts.
- **Divisors on `E × E` and `Eⁿ`** in the ported rank proof (`OAI.NumberTheory.BSD.RADCOM.EC`): line bundles, `Space.Pic`,
  Cartier and relative graph divisors (`Ell/Cartier.lean`, `divisor_graph`), the theorem of the square, the four-wall
  identity on `E³`, Künneth on products, and the concentration of line-bundle cohomology on `Eⁿ`.

## `Eⁿ`: at a corner every Hodge class is a product of divisors

`HodgeRing.lean` models `H^*(Eⁿ_τ, ℂ)` as the exterior algebra `⋀ℂ^{2n}` on `dx₁ … dxₙ dy₁ … dyₙ`. The rational structure
is spanned by wedges of these, and `H^{p,q}` is spanned by `dz_I ∧ dz̄_J` with `dzᵢ = τ dxᵢ + dyᵢ`.

- **The divisor classes.** `Dᵢⱼ = dxᵢdyⱼ − dyᵢdxⱼ` is rational and of type `(1,1)` at every shape.
  `Sᵢⱼ = 2|τ|² dxᵢdxⱼ + (τ + τ̄)(dxᵢdyⱼ + dyᵢdxⱼ) + 2dyᵢdyⱼ` is of type `(1,1)` at every shape. It is rational exactly when
  the trace and norm of `τ` are, that is at a CM shape (`cm_trace_norm`, `S_mem_Hdg`). Since
  `dzᵢdz̄ⱼ = ½Sᵢⱼ + ½(τ − τ̄)Dᵢⱼ`, at a corner these classes span `H^{1,1}` (`pair_mem_span_Hdg`). On `E × E`,
  `D₁₁, D₂₂, D₁₂` are the three classes of every shape and `S₁₂` is the fourth class at the corners: this is the jump 3 → 4 above.
- **Every degree.** `H^{p,p} = (H^{1,1})^p` (`Hpq_eq_pow`), and a rational class in the complex span of rational
  classes is in their rational span (`descent`). So at a CM shape every Hodge class of degree `2p` is a rational
  combination of products of `p` divisor classes (`hodge_classes_generated_by_divisors`).
- **The point class.** `∏ᵢ dxᵢdyᵢ` is a product of `n` divisor classes. It is a Hodge class at every shape, it is not
  zero, and it is ± the top wedge (`pointClass_eq_prod`, `pointClass_mem_Hdg`, `pointClass_ne_zero`,
  `pointClass_eq_sign_top`).
- **grh-compact's point classes.** grh-compact's Hodge cohomology has coefficient `(A, A^ι) ↦ ⋀_A A^ι`, with the cup
  product its multiplication. At the test `(ℂ, ℂ²ⁿ)` that coefficient is this ring, and its `formBasis` is this wedge
  basis (`exteriorAlg_test`, `formBasis_test`, in `HodgeRingGrh.lean`). The point class of `Eⁿ` is ± the top `formBasis`
  element, the coefficient that `volumeForm` gives the symbol class `[dT/T]` (`pointClass_eq_formBasis`). It is
  multiplied out by the product rule `formBasis_mul_disjoint`, the Künneth step behind grh-compact's
  `cl(z) × cl(w) = cl(z, w)` (`IsPointSum.cup_pointClass`).

## The divisor classes are grh-compact's Riemann forms

grh-compact's complex abelian varieties (`Lib/Shimura/Uniformisation`) carry line bundles as Appell–Humbert data: a
form `B`, real-linear in the first variable and complex-linear in the second, with `Re B` symmetric, and a semicharacter
`χ`. The class is the Riemann form `E = Im(B(u, v) − B(v, u))/2π`. `HodgeRingTheta.lean` reads `E` in the coordinates
`dx, dy` of `Eⁿ_τ`.

- `Re B` symmetric makes `E` invariant under `i`, and the class is `Σ ¼E(eᵢ, eⱼ)Sᵢⱼ + ½ Im τ E(ieᵢ, eⱼ)Dᵢⱼ`
  (`riemannClass_eq`). So it has type `(1,1)` at every shape.
- `χ(l + m) = χ(m + l)` gives `exp(2πiE) = 1` on the lattice, so `E` is integral and every Appell–Humbert datum has a
  Hodge class (`riemannClass_mem_Hdg_of_isAppellHumbert`).
- The Hermitian pair `w ūₖvₗ + w̄ ūₗvₖ` has class `(Im w/2π)Sₖₗ − (Im τ Re w/π)Dₖₗ`. So the `Dₖₗ` are real pairs and
  the `Sₖₗ` imaginary ones, and at a CM shape the Hodge classes of degree 2 are exactly the rational classes of forms
  (`Hdg_one_eq_formClasses`). Every Hodge class of `Eⁿ` at a corner is then generated by line-bundle classes
  (`hodge_classes_generated_by_line_bundles`).

## Off the corners: `sl₂` and the first fundamental theorem

Away from the corners the rational `(1,1)` classes are the `Dᵢⱼ` alone, and they do not span `H^{1,1}`, so the argument
above does not apply. What replaces it is the `sl₂` acting on `H¹(E) = ℂ²`: `E: α ↦ β`, `F: β ↦ α`, `H: α ↦ α, β ↦ −β`,
extended to `Λ` as derivations (`HodgeDer.lean`).

- **The complex structure.** `Re τ · H + E − |τ|² F` is `Im τ` times the complex structure. It kills every class of type
  `(p, p)` (`der_K_Hpq`).
- **The reduction** (`sl2_kills`). For a rational class `x` the vectors `Hx, Ex, Fx` are rational and satisfy one real
  relation with coefficients `Re τ, 1, −|τ|²`. Off the corners `Re τ` and `|τ|²` are not both rational. In each of the
  three cases left, irrationality and the brackets `[F, E] = H`, `[H, E] = −2E`, `[H, F] = 2F` give `Hx = Ex = Fx = 0`.
  The one factor that could vanish is `4q₀ + q₁²`, the discriminant of a quadratic that is positive at `Re τ` because it
  equals `(Im τ)²` there.
- **The first fundamental theorem** (`fft`). Every `sl₂`-invariant of `⋀(ℂ² ⊗ ℂⁿ)` is a polynomial in the `Dᵢⱼ`. The
  proof is by induction on `n` through the highest-weight vectors, splitting off the new pair `αₙ, βₙ`, with the identity
  `αₙE(α_J) − |J|βₙα_J = Σ ± α_{J∖j}D_{jn}` (`pol`).
- **The result** (`hodge_classes_generated_by_divisors_all`). At every shape `τ ∉ ℝ`, every Hodge class of `Eⁿ_τ` is a
  rational combination of products of divisor classes. Off the corners `Hdg¹` is the `ℚ`-span of the `Dᵢⱼ`, which on
  `E × E` is rank 3. Each `Dₖₗ` is a real Hermitian pair's Riemann form at every shape, so the generators are
  grh-compact's line-bundle classes (`hodge_classes_generated_by_line_bundles_all`).

## What is not proved

- The identification of this note's `ℤ² ⊕ End` with `Pic(E × E)` modulo numerical equivalence of the rank proof's
  space: a search of `RADCOM` found the divisors and their cohomology but no intersection pairing on them to compare with.
- That `Λ` with `Hpq` is the cohomology of the complex manifold `Eⁿ_τ` with its Hodge decomposition (cited). grh-compact's
  point classes in Hodge cohomology (`IsPointSum.cup_pointClass`, Künneth in `Ports/GrhCompact/Lib/Cohomology/Hodge/Kunneth.lean`)
  meet the model at the coefficient algebra, its basis and its product rule, not as cohomologies. On a simple CM
  abelian variety of dimension at least four the statement is OpenAI's result 032, whose Lean is at openai/math
  `0364b3e0`, not on disk.
- That each form is a line bundle with sections: a semicharacter for each `B`, and positivity. At a CM shape the
  rational `(1,1)` classes are the Riemann forms of grh-compact's Appell–Humbert theory (below), and a semicharacter
  forces integrality, but none was constructed here.

**How hard it is.** As inequalities everything here is elementary: Castelnuovo–Severi on `End ⊕ U` is `deg ≥ 0`, and
`4q − t² = 3m²` at `ρ`. The content is that three objects defined in different files are one object (the hole's root, the
torus's symmetry, the extra class), that two cited `j` values are theorems, and that the SU(3) torus's spectrum is the
zeta function of an endomorphism ring.
