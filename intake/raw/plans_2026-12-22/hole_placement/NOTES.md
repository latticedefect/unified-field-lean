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

## With rotation (`HoleRotation.lean`)

Tom, 2026-12-22: "isn't the stretchign just dilation", "Redo with rotation", "wick rotation".
`Vendor/Whole/Dec22/HolePlacement/HoleRotation.lean`, namespace `RH.HoleRotation`, 19 theorems; `AxiomsRotation.lean` →
`axioms_rotation.out`, all `[propext, Classical.choice, Quot.sound]`.

The placement above uses only dilation, `r ↦ q r`. Here a hole is glued by its Frobenius root `α = √q e^δ`, dilation and
rotation together.

1. **One rapidity, Wick-rotated** (`root_quadratic`, `photon_root`, `matter_root`). For every complex `δ`, `√q e^δ` is a root of
   `X² − 2√q cosh δ · X + q`. The photon is `δ = ½ log q` real (root `q`, value `q + 1`: `RH.BoostRotation.vacuum_eq`), matter is
   `δ = −iθ` (root `√q e^{−iθ}`, value `2√q cos θ`).
2. **One hole is a torus** (`one_hole_torus`): when the root is off the unit circle, `2πi` and `log α` span a discrete subgroup;
   `ℂˣ/αᶻ = ℂ/(2πiℤ + log α ℤ)`.
3. **Its shape** (`shape`, `matter_shape`, `edge_shape`, `photon_shape`): `τ = i log α/(2π)`; for matter
   `τ = θ/(2π) + i log q/(4π)`. The Satake angle is the twist `Re τ`; the edge (`θ = 0`) and the photon are untwisted, the photon
   twice as tall.
4. **The angle's ambiguities are the table's symmetries** (`shape_log_choice`, `shape_turn`, `shape_swap`): another logarithm of
   the root, or a full turn of `θ`, is `τ ↦ τ − n`; the other root is `τ ↦ −τ̄`. These are moves of `PGL₂(ℤ)`, whose quotient of
   the upper half-plane is Hartnoll–Yang's table (`RH.BilliardBound.table`). So a hole's shape is a well-defined point of the
   table.
5. **Two primes still need two tori** (`periods_independent`, `no_common_torus`): for distinct primes and any angles, `2πi`,
   `log α_p`, `log α_q` are independent over `ℤ` (`RH.PrimeDimensions.log_primes_independent`), so they span no discrete
   subgroup of the plane (Mathlib's `Real.finrank_eq_int_finrank_of_discrete`).
6. **The distance between two holes** (`cosh_dist_holes`): in the hyperbolic metric of the upper half-plane,
   `cosh d = 1 + (4(θ_a − θ_b)² + (log a − log b)²)/(2 log a log b)`.
7. `rotate_holes`: 1–5 in one statement.

### What it says, and does not

- The angle between two primes, left free by the dilation-only placement, is replaced here: each hole is a torus, tori are
  compared by shape, and the space of shapes carries a metric fixed by its symmetry (the hyperbolic metric, unique up to
  scale under `SL₂(ℝ)`). Comparing holes by shape is a choice of what "distance between holes" means.
- On the table, the distance is the least over the images of one hole under `PGL₂(ℤ)`. `cosh_dist_holes` is the distance on the
  upper half-plane before that quotient; the table distance is computed in the quick test, not in Lean.
- Matter of `Δ` (`q = p¹¹`) sits high on the table (`Im τ = 11 log p/(4π)`); weight-2 matter has `Im τ = log p/(4π)`, thin tori,
  carried up the cusp by `τ ↦ −1/τ`.
- **Reading, not theorem.** The torus is the shape a Euclidean rotating black hole closes into: the dilation period plays inverse
  temperature and the twist the angular potential, as for the Euclidean BTZ hole. The record's Wick pieces: in complex time the
  Kerr boost is a rotation of period `2π/κ` (`RH.KerrComplexTime.rotation_periodic`, `wick_lapse_norm`); the golden Wick pair
  `log φ`, `θ₅` (`RH.GoldenWick`); `τ = i` as the BTZ threshold of the modular bootstrap (`quarterTurnC_I`,
  `Vendor/Whole/Nov16/ModularBootstrap/Paper.lean`).

`scratch/rotation_shapes.py`, `.out`: quick test, not a receipt. `Δ` at `p = 2, 3, 5, 7, 11, 13` placed on the table; table
distances between them from 0.087 (11, 13) to 0.814 (3, 13); the two roots of one hole and a full turn give distance 0.
`cosh_dist_holes` gives `d = 0.1978` for `Δ` at 5 and 7, the table distance there.
