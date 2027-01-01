# Meet the integers, and what Langlands gives the lattice

The integers as a flow whose loops are the primes and whose notes are the zeros; the length where two pieces of them meet; the colour group `SU(3)` from one
number at the prime 2; several waves as a sheet of plaquettes.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Meet the integers](https://latticedefect.github.io/unified-field-lean/integers.html)

**On this page**

- [The picture in one paragraph](#the-picture-in-one-paragraph)
- [What rests on what](#what-rests-on-what)
- [The primes are loops, the zeros are notes](#the-primes-are-loops-the-zeros-are-notes)
- [Where two pieces of the integers meet](#where-two-pieces-of-the-integers-meet)
- [A leg of the shtuka is one turn round a loop](#a-leg-of-the-shtuka-is-one-turn-round-a-loop)
- [The colour group from one number at the prime 2](#the-colour-group-from-one-number-at-the-prime-2)
- [Several waves are a sheet of plaquettes](#several-waves-are-a-sheet-of-plaquettes)
- [Langlands at every rank, and every elliptic curve](#langlands-at-every-rank-and-every-elliptic-curve)
- [What is open](#what-is-open)

## The picture in one paragraph

The integers can be built as a space that flows. Each prime `p`, from some point on, is one closed loop of the flow, `log p` long. The notes the flow can sound are the zeros of
`ζ`, and they are the tones of the modular surface, the billiard of the universe near a singularity. Cut two pieces out of the integers and let them meet: they
touch through the primes, at distances `log n`, and through the infinite place, at every distance; and the length of what they span is exactly what the Euler
characteristic of the tree's own surface gains when the two pieces are put together. The primes also carry the gauge field. A form over a number field gives each prime a
matrix, and the group those matrices fill is the gauge group whose plaquette the primes sample. For the form that lives on Klein's quartic the group is `SU(3)`, and one
number at the prime 2 decides it.

## What rests on what

Three kinds of input occur below. Every theorem prints only `propext`, `Classical.choice` and `Quot.sound`.

| input | where it enters |
|---|---|
| none | the crossing form and the explicit formula with the prime measure; the shtuka's degree as a prime measure; the characters of `ℚ(√−7)`; the density step |
| constantterm/gln's theorems, accepted on 30 December by Andrew Sutherland's comparator, named here and not built | `SU(3)`, the sheet of plaquettes, reciprocity, elliptic curves; that the zeros are the eigenvalues of the flow |
| a published theorem, not in Lean | Loeffler's form and its lift to `GL₃` (arXiv:0801.3176; Rogawski) |
| a theorem of constantterm/gln's repository that is not one of the 29 checked statements | that the closed orbits are the primes (`fieldOfIntegers`), and that the crossing length has the formula below (`Curve.Zeros.crossing`) |

## The primes are loops, the zeros are notes

**In words.** Slide along the line by `log p`. Almost everything changes, except what can be seen at the prime `p`. So at `p` the line closes up into a loop of length `log p`.
constantterm/gln make this a geometry: a curve `A(t)` that hardly moves at `p` under `t ↦ t + log p`. Their theorem says that these are the only closed loops, one for each large prime, that
two points with the same period meet, and that the only symmetries of the integers are the slides.

**Proved here** (`Vendor/Whole/Dec31/MeetIntegers/Orbits.lean`), with the closed orbits as a hypothesis `OrbitSystem`:

- `OrbitSystem.orbit_product`: for `Re s > 1` the product over the closed orbits `∏ (1 − e^{−sℓ})⁻¹` is `ζ(s)` without finitely many Euler factors. It has the shape of Selberg's zeta function: one factor to a loop.
- `orbits_and_tones`: one flow read twice. Its loops give that product; `μ` is a tone of the modular surface exactly when `2μ + 1` is an eigenvalue of the flow, exactly when `μ = −¼ + it/2` for an eigenvalue `t` of the tree's self-adjoint operator
  (the last equivalence is `RH.GLnRoots.surface_isEigen_iff_operator`, no hypothesis).

**Why `log p`.** It is the same number that the tree already had as a speed: going to a `p`-neighbour of a lattice is a boost of rapidity `log p` (`RH.D16Rung.map_nbrIso`).

## Where two pieces of the integers meet

**In words.** Take two bumps on the line, `ψ` on the left and `ψ'` on the right. Each cuts out a piece of the integers. They overlap once you slide one towards the other, and the overlap at distance `ξ` is `∫ e^σ ψ(σ) ψ'(σ + ξ) dσ`.
How much each distance counts is the *prime measure*

`(1 − e^{−2ξ})⁻¹ dξ + Σ_n Λ(n) δ_{log n}`, `ξ > 0`:

at the distance `log n`, `n` a power of `p`, the prime counts with weight `log p`; at every distance the infinite place counts, with a weight that tends to `1` far away.

**Proved, with no hypothesis** (`PrimeMeasure.lean`, `Crossing.lean`):

- `IsPos.archTerm_eq`: the infinite place. The tree wrote it with the digamma function, `Re ψ(¼ + ir/2) − log π`; on a test function supported in `ξ > 0` it is the density above. The weight was in the tree as the Lévy weight `levyW u = 2e^{−u/2}/(1 − e^{−2u})`, for squares of even windows only.
- `explicit_primeMeasure`: `Σ_ρ m_ρ ∫ A e^{ρξ} = ∫ A + ∫ e^ξ A − ∫ A d(prime measure)`.
- **`meetLen_eq_polar_unconditional`**: with `χ(p) = P(0) P(1) − ½ Σ_ρ m_ρ |P(ρ)|²`, the Euler characteristic of OpenAI's cohomology on the tree's surface, the length where the pieces meet is `χ(ψ + ψ') − χ(ψ) − χ(ψ')`. On an even window `χ = M₀² − ½ W`, with `W` the tree's Weil form.
- `meetLen_eq_places`, `turn_weight`: one term for each place, and `log p` for each turn round the loop of `p`.

**What it says.** Two constructions of "the geometry of the integers", made by different people from different material, keep the same account: length in one is Euler characteristic in the other.

**Computed, not proved.** For two bumps `e^{−1/(1−t²)}` centred at `0` and `3`, the infinite place gives `0.2144421592`, the prime powers `4.2800091556`, together `4.4944513148`; the poles minus the first thirty zeros give `4.4944513147`.

## A leg of the shtuka is one turn round a loop

**In words.** The tree's shtuka changes a lattice at a prime and is balanced at infinity. It can carry a leg at every prime of a finite set at once. Its degree is `log p` for each leg.

**Proved, with no hypothesis on the shtuka's side** (`Legs.lean`): `degree_eq_length`: a leg at each prime of a finite set of closed orbits gives degree the total length of the orbits, at every rank `8(k + 1)`; `index_eq_exp`: and index `e^{length}`. `primeMeasure_at_prime`, `degree_eq_measure`: the
degree is also the prime measure of the distances `log p`. It is an equality of degrees; the motion behind it is in [the map](the-map.md): the leg goes once round the loop.

## The colour group from one number at the prime 2

**In words.** Klein's quartic has 168 symmetries and is, up to isogeny, three copies of the elliptic curve of `ℚ(√−7)`. David Loeffler found a form there that gives each prime of `ℚ(√−7)` a `3 × 3` unitary matrix of determinant one, up to conjugation. Which group do they fill? By
constantterm/gln's classification there are three possibilities:

1. every matrix permutes three lines;
2. every matrix keeps a quadratic form, up to a factor;
3. they fill `SU(3)`.

At a prime over `2` the trace is `t = (−7 + √−259)/16`. That settles it.

- **Not 2.** Keeping a quadratic form forces `t³` to be real (`not_quadratic`). It is not (`loeffler_cube`).
- **Not 1.** Permuting three lines gives a character of `ℚ(√−7)` of order 2 or 3 that is ramified at `√−7` only. There is none of order 2, and one of order 3 is always visible at `2`: the field has class number one, a generator of a prime over `2` is `4` modulo `√−7`, and `4` has order `3` in `(ℤ/7)ˣ`
  (`eq_one_of_two`, `eq_one_of_sq`, no hypothesis). So the matrix at `2` would move all three lines, and its trace would be `0`. It is not.

**Proved** (`Vendor/Whole/Dec31/SU3Form/`), on constantterm/gln's theorems and Loeffler's published form: `loeffler_image`: the group is exactly the matrices of determinant one. `loeffler_equidistributed`: over the primes, their eigenvalues are distributed as for a random element of `SU(3)`.
**`loeffler_wilson`**, `loeffler_energy`: weighted by Wilson's `e^{−β(1 − Re tr U/3)}` they sample the plaquette of the `SU(3)` lattice theory at every coupling `β`, and its energy is a limit of the form's eigenvalues alone.

One clause taken from constantterm/gln, `SpectralClauses.named`, is adapted and not word for word: it is stated there for a second presentation of their group, which they identify with the first.

## Several waves are a sheet of plaquettes

**In words.** One wave of the billiard gives each prime an element of `SU(2)`: one plaquette. Take several different waves. Their plaquettes are independent, and each prime is one configuration of the whole sheet.

**Proved** (`Vendor/Whole/Dec31/GLnLanglands/`), on the same theorems: `waves_independent`, `waves_wilson`; and **`waves_area_law`**: the spin-`k/2` Wilson loop round `n + 1` plaquettes, `W_k(β)^{n+1}`, is the average over the primes of `∏ χ_k(θ_i(p))/(k + 1)` over `n + 1` waves. The area is the number of waves. On the way,
with no hypothesis: a bounded function with a natural mean over the primes has the same mean weighted by `p^{−σ}`, `σ → 1⁺` (`dirichlet_of_mean`).

**A prime is a plaquette too, and needs no coupling** (`RH.PrimePlaquette`, no hypothesis, join 692). Weigh `u ∈ SU(2)` by `(1 − r²)/det(1 − r u)²`, `r = q^(−1/2)`. Glue `n` such plaquettes and you have the one of the `n`-th return to the prime, `r = q^(−n/2)` (`returns_are_area`): going round the prime `n` times is a loop round `n` plaquettes,
and the string tension is `½log q` for each half unit of spin (`exact_tension`). OpenAI's weight for a return, `1/det(1 − r u)`, is the mean of these (`return_is_mean_of_exact`) and pays `log(k + 1)` more. Averaged with its flip by the centre it is the angle law of the network of degree `q + 1` (`network_is_even_half`). All in two dimensions.

**Different waves are independent** (`Vendor/Whole/Dec31/DistinctWaves/`). constantterm/gln's law asks that `|a_p|` differ at infinitely many primes for any two of the waves. That is now a theorem for any two waves that are not multiples of each other (`apart_of_not_proportional`):

**Every symmetric power of a wave is one wave** (`RH.WavePowers.wave_powers`, join 729), on constantterm/gln's named theorems. For every wave of the billiard and every `m` there is one cusp form on `GL_{m+1}` over `ℚ`, unramified at every prime, with the roots `e^{iθ_p(2k − m)}`. That it is one form and not a sum of smaller ones is `sym_simple`, which has no hypothesis. Two different waves also multiply to one: `Sym^m` of the first times `Sym^n` of the second is one cusp form on `GL_{(m+1)(n+1)}`, with all products of the roots (`wave_products`, join 734, on the same theorems). It is because the two waves are independent over the primes.

1. If `|a_p| = |b_p|` at almost every prime, the traces of the two representations have the same square everywhere, not only at the primes (`sq_lift`, `chi_congr`).
2. So they differ by a sign, and the sign is a character (`exists_sign`, no hypothesis).
3. The waves are ramified nowhere, so neither is the sign; and `ℚ` has no such character but the trivial one (`rat_trivial`, no hypothesis).
4. So `a_p = b_p` at every prime, and the two waves are one, by the tree's multiplicity one.

It is the argument that gave `SU(3)`: arithmetic leaves no room for a character. **`area_law_from_the_billiard`**: one sequence of waves gives the area law for every area, at every coupling and every spin.

It is the lattice theory in two dimensions. In four the plaquettes are tied together round every cube, and a prime gives a conjugacy class for each wave, not a matrix; the gap does not move.

## Langlands at every rank, and every elliptic curve

**Proved**, on constantterm/gln's theorems: `reciprocity`: one group whose representations are the automorphic forms of every rank over every number field, irreducible exactly when cuspidal, with Galois representations for every `ℓ` where the weight allows. `curve_symPow_automorphic`: every symmetric power of a representation
with the Frobenius data of an elliptic curve is automorphic, over every number field. `waves_lift`: any observable of the links of any number of waves is, at every prime, the Hecke eigenvalue of one automorphic form that is unramified everywhere.

## What is open

- A map from the whole of constantterm/gln's integers to the tree's surface or its lattices. On the closed orbits there is one, and a leg of the shtuka is one turn: [the map between two geometries](the-map.md).
- A form with group `SU(N)`, `N ≥ 4`.
- Four dimensions: nothing here is about the gap at weak coupling.

**The Hecke polynomial as one area form, and the photon as a Kummer extension** (joins 799, 800, 1 January 2027; from OpenAI's tensor curve series). Moving one leg of an area form at a time multiplies it by the trace, moving all of them by `det(1 + uZ)`: the Hecke equations at a prime (`RH.HeckeLegs.one_leg`, `all_legs`). The prime's two readings fit no `SL₂` matrix, so its `SU(2)` keeps its centre (`prime_is_not_weil`). The photon times one factor for each of `|S|` primes has order `|S| − 1` at the centre (`RH.KummerPhoton.kummer_order`): the photon is the split extension, each prime of monodromy adds one. Also 21 as a congruent number from OpenAI's point on the Schwarzschild epoch (`RH.EpochTwist.isCongruent_twentyOne`), and `8φ(m)` rational points of height `m` on `P¹`, whose series has the zeros of `ζ` as its poles (`RH.BoundaryPoisson.edge_card`, `poles_on_line`).
