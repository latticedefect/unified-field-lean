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

## What is not proved

- That the lattice `ℤ² ⊕ End(E)` is the Néron–Severi lattice of the algebraic surface `E × E`: cited
  (`NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`, with Lefschetz `(1, 1)`). No scheme `E × E` is built.
- That `j` is a complete invariant; the FLT body has the converse, `PeriodPair.lattice_eq_of_g2_eq_of_g3_eq`, not used.
- The stabilizer orders 4 and 6 of the corners as the unit groups of `End(E_i)` and `End(E_ρ)`.
- Anything in codimension two or more. On powers of these curves the Hodge classes are generated by divisors (classical);
  on a simple CM abelian variety of dimension at least four it is OpenAI's result 032, whose Lean is not on disk.

**How hard it is.** As inequalities everything here is elementary: Castelnuovo–Severi on `End ⊕ U` is `deg ≥ 0`, and
`4q − t² = 3m²` at `ρ`. The content is that three objects defined in different files are one object (the hole's root, the
torus's symmetry, the extra class), that two cited `j` values are theorems, and that the SU(3) torus's spectrum is the
zeta function of an endomorphism ring.
