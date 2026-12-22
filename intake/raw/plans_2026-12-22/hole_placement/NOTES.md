# hole_placement (2026-12-22): the holes placed in OpenAI's geometry

Tom, 2026-12-22: "Place the holes" (after "spactime is tiny blackholes" and "we have some links in our lean").

The Lean is in the tree: `Vendor/Whole/Dec22/HolePlacement/HolePlacement.lean`, namespace `RH.HolePlacement`, 18 theorems.
`Axioms.lean` prints the axioms of each into `axioms.out`: all `[propext, Classical.choice, Quot.sound]`.

## What it joins

OpenAI's ERH proof measures a prime `q` by a `Band` (`OAI...Primes.Band`): finitely many intervals of positive reals that
meet every orbit of the dilation by `q`, of total log-length `log q` (`Band.Fundamental q`). Their tensor geometry prices a
bit shared by sites in a Euclidean space by the mean width `W` of the sites (`TensorRate.W_pair`, `W_triangle`, `W_add`).
On our side, the hole of the rung `q + 1` has horizons `1/2` and `q/2` (`RH.OpenAIERH.Tensor.rung_horizons`), and
`RH.TensorPhysics.band_eq_horizon_ratio` had a fundamental band's log-length equal to its horizon ratio.

1. **A hole is a band** (`holeBand_fundamental`, `holeBand_horizons`, `holeBand_logLength`). The radii between the two
   horizons, `[1/2, q/2]`, are a fundamental band for `q`. Gluing the outer horizon to the inner one by `r ↦ q r` closes the
   hole into a loop of length `log q`, the length of the prime's orbit in `RH.KnotsPrimes.orbit_weight`.
2. **Holes stack** (`stackBand_fundamental`, `stackBand_logLength`). The hole of `m` followed by the hole of `n` dilated by
   `m` is a fundamental band for `m n`; log-lengths add.
3. **Two primes cannot share one line** (`not_cyclic_two_primes`, `dense_two_primes`, `covers_two_primes`,
   `band_covers_two_primes`, `short_band_two_primes`). For distinct primes, `ℤ log p + ℤ log q` is dense in `ℝ`
   (Mathlib's `AddSubgroup.dense_or_cyclic`; not cyclic since `pᵃ = qᵇ` forces `p = q`). So the dilations by `p` and `q`
   together carry every `x > 0` into any interval of positive length: a band of every log-length `ε > 0` covers modulo
   both, and the line closes into no circle for two primes.
4. **What the costs see** (`width_product`, `width_product_holes`, `width_shared_bit`, `dist_of_shared_bit`,
   `shared_bit_bounds`). Two segments from one point, of lengths `log p` and `log q`, have a Minkowski sum of mean width
   `log (p q)` along any two directions. A bit shared by the common point and the two far ends costs
   `(log p + log q + d)/2`, `d` the distance between the far ends, and lies between `max (log p) (log q)` and
   `log p + log q`.
5. `place_holes`: 1–3 in one statement.

## What it says, and does not

- Along one line the distance between the outer horizons of `p` and `q` is `|log (p/q)|`; by 3 that line cannot carry
  both primes as loops, so each prime needs its own direction. This is the geometric form of the independence of the
  `log p` (`RH.PrimeDimensions.log_primes_independent`, in the tree at `Vendor/Whole/Nov21/PrimeDimensions/`).
- The angle between two primes' directions is not fixed by anything here. Products are blind to it (4); the three-site
  cost fixes it, and no arithmetic value of that cost is in the record. Orthogonal directions would give
  `d = √((log p)² + (log q)²)`: a choice, not a theorem.
- Every hole's inner horizon is `1/2`, so all the holes, stacked or in separate directions, share that one point.

`scratch/two_primes_check.py`, `.out`: quick test, not a receipt. The hole's log-length is `log q` at 2, 3, 7, 167;
modulo 2 and 3 together an interval of log-length 0.01 covered all 300 radii tried, needing powers of 2 up to 116.

Searched before writing (`git grep` over `*.lean`, the notes, `dag/STATE.md`, `paper/`): band / Fundamental with horizon /
kerrRp / rung_horizons; mean width / W_pair / W_triangle in our own modules; dense / closure_pair with log of primes. Found
`band_eq_horizon_ratio` and `band_logLength` (TensorPhysics), `tension_band` (TensorLoops), no module of ours using
OpenAI's mean width.
