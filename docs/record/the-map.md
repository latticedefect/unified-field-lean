# The map between two geometries of the integers

constantterm/gln build the integers as a space that flows. The tree builds a shtuka: lattices, changed at one prime at a time. The map takes the loops of the first to a flow on groups of numbers, and gives every lattice a place on each loop. A leg of the shtuka is one turn.

[The record](README.md) · [Meet the integers](integers.md) · [The front page](../../README.md)

Drawn on the site: [The map between two geometries](https://latticedefect.github.io/unified-field-lean/themap.html)

**On this page**

- [In one paragraph](#in-one-paragraph)
- [A flow whose loops are the primes](#a-flow-whose-loops-are-the-primes)
- [The map](#the-map)
- [Where a lattice sits](#where-a-lattice-sits)
- [A leg is one turn](#a-leg-is-one-turn)
- [What it connects](#what-it-connects)
- [What is assumed, and what is missing](#what-is-assumed-and-what-is-missing)

## In one paragraph

Take the numbers whose denominators are powers of `p`, the group `ℤ[1/p]`, and stretch it steadily. After the time `log p` it has been multiplied by `p`, and it is the same group again: it has gone round a loop of length `log p`. The groups of this kind, stretched like this, are a flow, and its closed loops are exactly the
primes. constantterm/gln's flow has loops of the same lengths, so their loops go into this flow, and there is only one way to do it. A lattice in `ℝⁿ` has a volume, and the volume, seen modulo powers of `p`, is a place on the loop of `p`. When the shtuka makes a leg at `p`, the lattice the two sides share has `p` times the volume: the
place goes once round the loop, and comes back.

## A flow whose loops are the primes

**Proved, no hypothesis** (`Vendor/Whole/Dec31/MeetIntegers/Scaling.lean`). A point is a subgroup `x R` of `ℝ`, `x ≠ 0`, with `R` any subring of `ℚ`; time `t` multiplies by `e^t`. No prime is mentioned.

- `mem_per`: the times at which `x R` returns are the logarithms of the positive units of `R`.
- **`closed_iff`**: it returns after a shortest time `ℓ > 0`, and at the multiples of `ℓ` only, exactly when `R = ℤ[1/p]` and `ℓ = log p` for a prime `p`.
- **`scaling_product`** (`Map.lean`): the product over the closed loops, `∏ (1 − e^{−sℓ})⁻¹`, is `ζ(s)` for `Re s > 1`. Every prime is there.

`ℤ` itself never returns: nothing but `1` is a positive unit. `ℤ[1/6]` returns at `log 2` and at `log 3`, which have no common measure, so it comes back as close as you like at arbitrarily small times and has no loop. One prime is what it takes to close.

The picture is Connes and Consani's: these are the points of their scaling site. What is here is its closed orbits, in Lean.

## The map

**Proved** (`Map.lean`), with constantterm/gln's loops as the hypothesis `OrbitSystem`:

- **`map`**: the point at time `t` on their loop of `p` goes to `e^t ℤ[1/p]`.
- `map_flow`: it keeps time. `map_injective`: it is one to one. `mem_range_map`: it reaches every point whose loop has the length of one of theirs. `finite_missed`: only finitely many loops are missed, those of the primes below their `p₀`.
- **`map_unique`**: any other one-to-one map that keeps time is this one, but for where each loop starts.

## Where a lattice sits

`seat`: a lattice `L ⊂ ℝⁿ`, of any rank, sits on the loop of `p` at `covol(L) ℤ[1/p]`. `map_seat`: on their loop that is the time `log covol L`. So one lattice has a place on every loop at once.

## A leg is one turn

**Proved** at every rank `8(k + 1)`, for the tree's shtuka (`RH.EveryLeg.rungAll`):

- `common_seat`: from `L` to what `L` and `L'` share, the seat moves by the time `log [L : L ∩ L']`, on every loop.
- **`leg_is_one_turn`**: with one leg, at the prime of a loop, that is once round: the seat is back where it was, and it is there at no earlier time.
- **`legs_turn`**: with several legs, the seat on the loop of `p` makes its own full turn, and is moved by the lengths of the others.

- `balanced_seat`: from `L ∩ L'` up to `L'` the seat goes back by the same time, so `L` and `L'` have the same seat on every loop: that is the balance at `∞`.

The degree of a leg was known here to be `log p`, the length of the loop (`degree_eq_length`). An equality of two numbers is now a motion: the leg goes round.

## What it connects

| | what the prime `p` is there | where `log p` appears | Lean |
|---|---|---|---|
| the flow | a closed loop | its length | `closed_iff` |
| the zeta function | one factor | `e^{−s log p}` | `scaling_product` |
| two pieces of the integers | a distance at which they meet | the distance, and the weight | `turn_weight`, `primeMeasure_at_prime` |
| the shtuka | a leg | its degree, now a turn | `leg_is_one_turn` |
| lattices | what the volume does not see | the period of the seat | `seat_closed` |
| the tones of the modular surface | nothing of its own: the tones are the other reading of the flow | | `orbits_and_tones` |
| a wave of the billiard | an element of `SU(2)`, up to conjugation: one plaquette | | `distinct_waves_independent` |

The last two rows are readings, not consequences of the map. The theorems named there are proved, but none of them uses the map.

## What is assumed, and what is missing

- **Assumed:** that the closed loops of constantterm/gln's flow are the primes (`OrbitSystem`). It is a theorem of their repository (`fieldOfIntegers`) and not one of the 29 statements that were checked. Everything about the scaling flow, the seats and the turns holds without it, with the primes themselves as the loops.
- **Easy, given the lengths:** two loops of the same length always have a map that keeps time. What had to be proved is that the scaling flow has these loops and no others, that the map is forced, and that a leg is a turn.
- **Missing: the rest of their curve.** Their `A(t)` lives in a continuous geometry and has more in it than its loops. The map starts from the loops, and says nothing of the rest.
- **Missing: the points on no loop.** `x ℤ` and `x ℤ[1/6]` are points of the scaling flow. What they are on the other side is not known here. Between the loops of different primes there is nothing yet, and that is where the zeros would have to be seen.
- **Missing: the waves.** The map does not carry a wave from the surface to the loops.
- It says nothing about the mass gap.
