# Two, three, five and the silent primes

The derivation chain builds everything from `2, 3, 5`. Here that reduction is made exact: one Frobenius pair, the primes of rank 8 and rank 24, the five
prime levels that carry light and nothing else, and the one curve at each of them, counted by its quaternions.

[The record](README.md) · [The front page](../../README.md) · Lean: `Vendor/Whole/Dec31/RootTriangle/` (`RH.RootTriangle`), joins 648 to 708 in
[the joins record](../../dag/plans/2026-12-23_missing_joins.md)

**On this page**

- [The picture in one paragraph](#the-picture-in-one-paragraph)
- [What rests on what](#what-rests-on-what)
- [The triangle is a pair, and what Frobenius does to it](#the-triangle-is-a-pair-and-what-frobenius-does-to-it)
- [The primes at 8 and at 24](#the-primes-at-8-and-at-24)
- [The silent levels](#the-silent-levels)
- [The first wave is light modulo five](#the-first-wave-is-light-modulo-five)
- [The one node, its curve and its turns](#the-one-node-its-curve-and-its-turns)
- [Triality is a turn of two hexagonal planes](#triality-is-a-turn-of-two-hexagonal-planes)
- [The derivation chain's numbers, read](#the-derivation-chains-numbers-read)
- [Readings from the literature, not proved here](#readings-from-the-literature-not-proved-here)
- [What is open](#what-is-open)

## The picture in one paragraph

The triangle `2² + (√5)² = 3²` of the derivation chain is the pair `φ²`, `φ⁻²`: `3` is its sum, `2²` four times its product, `5` its gap squared, and
`5` is the least gap a pair of product `1` can have. The primes `p` with `p − 1` dividing half a rank are the ways a lattice of that rank can be turned
with nothing fixed: `2, 3, 5` at rank 8, where E₈ is a lattice over the cyclotomic integers, and `2, 3, 5, 7, 13` at rank 24. Those five are exactly the
prime levels whose network of supersingular curves has one node and no wave, the prime Coxeter numbers of the Niemeier lattices, and the primes whose
definite quaternion algebra has one maximal order. At each of them the one node is a known curve, and its ring of endomorphisms, by Deuring, is a
quaternion order with `24/(p − 1)` units: `24, 12, 6, 4, 2`. The first prime with a wave is `11`, the first prime with a fifth root of unity, and its one
wave is congruent to light modulo `5`.

## What rests on what

```
φ², φ⁻²  (sum 3, product 1, gap² 5)          triangle, smallest_gap
   │
p − 1 | 4 ↔ p ∈ {2,3,5}    p − 1 | 12 ↔ p ∈ {2,3,5,7,13}      eight, twentyfour, vonStaudt_twelve
   │                                │
E₈ over ℤ[ζ_p], p = 2,3,5        one node, no wave  ⟷  p ∈ {2,3,5,7,13}      e8_cyclotomic, one_node_tfae
   │                                │
triality (1,1,ω,ω) on A₂⁴         = prime Niemeier Coxeter number              triality_on_planes, niemeier_silent
   │                                │
colour charges kept               Deuring: the node's ring is the order      triC_keeps_charge, deuring_five…
                                    │
                                  24, 12, 6, 4, 2 units                       all_turns
```

## The triangle is a pair, and what Frobenius does to it

- `triangle`: `φ² + φ⁻² = 3`, `φ² · φ⁻² = 1`, `(φ² − φ⁻²)² = 3² − 2² = 5`. `smallest_gap`: two distinct reals of product `1` and whole sum have gap
  squared at least `5`, with equality only at sum `±3`. `triangle_hole`: it is the tree's hole of `λ = 3`, `q = 1`, horizons `φ²/2` and `φ⁻²/2`.
- `powers`, `chain_numbers`, `doubling`: the pair's powers give the chain's sums `3, 7, 11, 18, 47` and, over `√5`, its `5, 13, 55, 89, 144`;
  `3, 7, 47` is the tree's doubling run `cheb 3`.
- The pair has product `1`, so it is no prime's Frobenius pair (`not_on_circle`). What Frobenius `x ↦ x^p` does to it: `x^p = F(p) x + F(p − 1)`
  (`frobenius_is_fib`); it fixes `φ` or swaps it with `1 − φ`, and the images still add to `1` (`frobenius_adds`); it swaps them at `2` and `3`, the two
  meet at `5`, and it fixes them at `11` (`two_swaps`, `three_swaps`, `five_meets`, `eleven_fixes`).
- `three_forms`, `splits_and_adds`: every odd prime is `x² + y²`, `x² + 2y²` or `x² − 2y²`: it splits over `−1`, `−2` or `2`, and the split writes it as a
  sum. `signs_mod_120`: the signs of `√−1, √2, √3, √5` at `p` depend only on `p mod 120`.

## The primes at 8 and at 24

- `eight`: the primes with `p − 1 ∣ 4` are `2, 3, 5`, and `240` is the largest number dividing `p⁴ − 1` for every other prime. `twentyfour`: with
  `p − 1 ∣ 12` they are `2, 3, 5, 7, 13`, and the number is `65520`, a third of Leech's `196560`.
- `e8_cyclotomic`, `e8_fixes_nothing`: the powers `C¹⁵, C¹⁰, C⁶` of E₈'s Coxeter element have orders `2, 3, 5` and an integer matrix `M` with
  `M (C^(30/p) − 1) = p · 1`: they fix no vector, so E₈ is a lattice over `ℤ[ζ_p]` of rank `8, 4, 2`.
- `casimir_is_zeta`, `casimir_is_e8`, `casimir_is_two_three_five`: the chain's Casimir `240 = 2⁴ · 3 · 5` is `2/ζ(−3)`, the number of E₈'s roots, the
  coefficient of `E₄`, and the number above.

## The silent levels

- `waves_add_one`: at every prime `p` the cusp forms of weight 2 and level `p`, plus one, are as many as the nodes of the supersingular network.
- `one_node_tfae`: for a prime `p` these are the same: one node; no wave; `p − 1 ∣ 12`; `p − 1 ∣ 24`; `p ∈ {2, 3, 5, 7, 13}`. `first_wave`: every other
  prime is at least `11`, where there are two nodes and one wave.
- `prime_coxeter`, `prime_coxeter_classes`, `niemeier_silent`: the prime Coxeter numbers of the 24 even unimodular lattices of rank 24 are exactly these
  five, each the lattice `A_{p−1}^{24/(p−1)}` (`A₁²⁴, A₂¹², A₄⁶, A₆⁴, A₁₂²`, glue orders `|M₂₄|, 190080, 240, 24, 4`).
- `silent_in_ogg`: the five lie among Ogg's fifteen (`RH.OggTheorem.ogg`: every node fixed by Frobenius exactly at the Monster's primes).
- The five class-number-one definite quaternion algebras, `(−1, −1), (−1, −3), (−3, −5), (−1, −7), (−2, −13)`, are ramified exactly at these five primes
  (`RH.CdData.isDefiniteRamifiedExactlyAt_*`).

## The first wave is light modulo five

- `eisen_num`, `silent_iff_eisen_one`: Mazur's number `n(p) = numerator((p − 1)/12)` is `1` exactly at the silent primes: nothing ties light to a wave there.
- `five_dvd_eisen_iff`, `fifth_turn_iff`, `fifth_turn_has_wave`: `5 ∣ n(p)` exactly when `𝔽_p` has a fifth root of unity, and then there is a wave.
  `golden_has_wave`: where `φ ∈ 𝔽_p` (`p ≠ 5`) there is a wave.
- `first_wave_is_light_mod_five`: at `11` the step is `[[0, 3], [2, 1]]`, eigenvalues `3` (light) and `−2` (the wave), and the congruence vector is the
  wave itself; `−2 ≡ 3 mod 5 = n(11)`. `golden_congruence`: the same modulo `5` at every certified level `p ≡ 1 mod 5`.
- `silent_above_five`, `twins_round_six`, `twins_round_twelve`, `phase_closure`: the chain's `7 = Z_B + 1` and `13 = Z_A + 1` are the silent levels
  above `5`; round `6` both twins are silent, round `12` the upper twin is silent and the lower carries the first wave; `143 = 11 · 13 = 12² − 1`.
  `mass_is_zeta`: the network's mass `(p − 1)/12` is `(1 − p) ζ(−1)`.

## The one node, its curve and its turns

| `p` | the one supersingular curve | its ring (Deuring) | norm-one elements |
|---|---|---|---|
| 2 | `j = 0` (`ss_j_zero_two`) | the Hurwitz order (`deuring_two_j`) | 24 (`RH.TwinLink.hurwitz_length`) |
| 3 | `j = 0` (`ss_j_zero_three`) | `Lam1 0 ⊂ ℍ(−1, −3)` (`deuring_three_j`) | 12 (`units_three`) |
| 5 | `j = 0`, `y² = x³ + 1`, third turn (`node_five`) | `Lam0 1 ⊂ ℍ(−3, −5)` (`deuring_five`) | 6 (`units_five`) |
| 7 | `j = 1728`, `y² = x³ − x`, quarter turn (`node_seven`) | `Lam1 1 ⊂ ℍ(−1, −7)` (`deuring_seven`) | 4 (`units_seven`) |
| 13 | `j = 5`, a plain point (`node_thirteen`, `node_thirteen_j`) | Pizer's `O13 ⊂ ℍ(−2, −13)` (`deuring_thirteen`) | 2 (`units_thirteen`) |

`all_turns`: `24, 12, 6, 4, 2 = 24/(p − 1)`, the number of blocks of the Niemeier lattice at `p`. Deuring is the FLT tree's theorem with no hypothesis
(`RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`); at `5, 7, 13` the curve is proved to be the network's node.

## Triality is a turn of two hexagonal planes

- `four_planes`, `triality_on_planes`, `omega_fixes_nothing`: eight roots of E₈ span four orthogonal hexagonal planes `A₂⁴`; Lisi's triality fixes two of
  them and turns the other two by `ω` with nothing fixed. It is the turn behind E₈'s `ℤ[ω]` structure at `3`, on half the lattice.
- `fixed_planes_are_time`, `turned_planes_are_charge`: the fixed planes are `ColourTime`'s time, each spanned by a node and `(time + white)/2`; the turned
  planes are its colour charge.
- `frame_map`, `triC_colours`, `triC_keeps_charge`, `charged_moves`: an isometry of E₈ carries the planes onto `ColourGlue`'s colour planes; there triality
  fixes two colour planes, turns two, and keeps every tetracode charge (`ω` acts trivially on `A₂*/A₂`), moving every charged root.

## The derivation chain's numbers, read

What the chain got right, and why: `240 = 2⁴ × 3 × 5` (the primes at 8); `7` and `13` (the silent levels above `5`); the twin pairs `(5, 7)`, `(11, 13)`
(silent and first wave); `143`; the `12` of `ζ(−1) = −1/12`. What stays a fit: `240 = (5/3) · 144`, `Δ = 1728 MeV` (`1728 = 12³` is also the `j` of the node
at `7` and Klein's constant, a coincidence of the number `12³`), and that every number reduces to `2, 3, 5` (with one sum or difference almost every small
number does; the first prime missed is `823`, computed).

## Readings from the literature, not proved here

`k = 24/(p − 1)` at a silent prime is also Leech's rank over `ℤ[ζ_p]`, the exponent of the eta quotient `(η(z)/η(pz))^k` that is the coordinate of the
genus-zero `X₀(p)`, and the `k` in the centraliser `p^(1+k)` of the Monster's class `pB` (`2^(1+24)·Co₁`, `3^(1+12)·2Suz`, `5^(1+6)·2J₂`, `7^(1+4)·2A₇`,
`13^(1+2)`). The tree has no Leech automorphisms, eta quotients as coordinates, or Monster centralisers.

## What is open

- That a norm-one endomorphism is an automorphism (degree `1`): the FLT theorem gives the ring map, not the degree in characteristic `p`.
- The place-level node at `2` and `3` (`exists_ssPlace` needs `p ≥ 5`); there the curve is pinned by its `j`.
- That `p − 1 ∣ n` is needed for a fixed-point-free turn of prime order on a rank-`n` lattice; Leech's turns of orders `7` and `13`.
- Mazur's congruence at every prime (the tree has the certified levels up to `293`).
