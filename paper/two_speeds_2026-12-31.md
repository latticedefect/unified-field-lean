# The two speeds of light round a spinning black hole (2026-12-31)

*Every circle round a Kerr hole is a flat strip, boosted by the spin, with its clock slowed by the mass. The two speeds of light on it, the
horizon, the ergosphere, the delay between two flashes and the frame dragging are read off that one sentence. So is the plaquette that this
tree reads for a plane of spin, and what the flip does to it.*

That light's two speeds, its orbits, the ergosphere and the lattice's holonomy are one relativistic fact is Tom's claim (2026-12-31). This note makes it exact.

Each statement is marked **Lean** (a theorem here, on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`) or **reading**
(an interpretation no proof checks). §9 says what was known before. Lean `v4.33.1`, Mathlib `0df444a`.

---

## 1. The statement

Kerr's hole has mass `M` and spin `a`, `J = Ma`, `Σ = r² + a² cos²θ`, `Δ = r² − 2Mr + a²`, in units `G = c = 1`. Fix a circle round the axis at
radius `r > 0` and latitude `θ`. Let

- `R = √(r² + a²) sin θ`, the radius of its rim, and `X = Rφ`, the length along it;
- `η`, the rapidity with `sinh η = a sin θ/√Σ`. The same thing is `tanh η = a sin θ/√(r² + a²)`.

**Theorem 1** (Lean, `boosted_circle`). On `(t, φ)` Kerr's metric is

```
ds² = dX′² − (Δ/(r² + a²)) dT′²,     dT′ = cosh η dt − sinh η dX,   dX′ = cosh η dX − sinh η dt.
```

This holds at every latitude, for every mass and spin, on both sides of the horizons.

*Proof.* Carter's form of the metric on `(t, φ)` is

```
−(Δ/Σ)(dt − a sin²θ dφ)² + (sin²θ/Σ)((r² + a²) dφ − a dt)².
```

Since `Σ = (r² + a²) − a² sin²θ`, we have `cosh η = √(r² + a²)/√Σ`. Then `(sin θ/√Σ)((r² + a²) dφ − a dt) = cosh η dX − sinh η dt`, and
`(√(r² + a²)/√Σ)(dt − a sin²θ dφ) = cosh η dt − sinh η dX`. ∎

**What it says.** The spin is in the boost and the mass is in the clock: `η` and `R` do not contain `M`. If `M = 0` then `Δ = r² + a²`, the strip
is Minkowski's, and a boost of it cannot be seen. The mass slows the clock of the boosted frame, and then the boost shows. That is frame
dragging. The mean of light's two rates is `ω = 2Mra/((r² + a²)² − a²Δ sin²θ)`, nothing when `Ma = 0` (Lean, `light_every_latitude`; `KerrTorus.drag`).

**Waves see the same frame.** The frame of the strip turns at `a/(r² + a²)`, the same at every latitude (Lean, `frame_rate`). That is the rate in the hole's scalar
wave equation: for `e^{i(mφ − ωt)}` the radial part is `u″ + ((ω − ma/(r² + a²))² − V)u = 0` (Lean, `kerr_mode`).

## 2. The two speeds

Let `ζ ≥ 0` be the rapidity with `tanh ζ = √Δ/√(r² + a²)`. It is the rate of the strip's clock, the same at every latitude.

**Theorem 2** (Lean, `light_on_circle`; in the equator `two_boosts`). Where `Δ ≥ 0`, light led round the circle at the rate `w = dφ/dt` has

```
R w = tanh(η + ζ)     or     R w = tanh(η − ζ),
```

and no other rate is light's.

*Proof.* In the frame of the strip light runs at `±tanh ζ`. Boost back by `η` and add speeds. ∎

So light's two speeds are the spin's speed with light's own added to it, forward and backward, by Einstein's rule. Far out `ζ → ∞` and both are the
speed of light.

| place | condition | Lean |
|---|---|---|
| outer horizon | `ζ = 0`: light adds nothing, and both speeds are the hole's own `Ω₊` | `horizon_iff`, `rates_meet` |
| edge of the ergosphere | `ζ = η`: the backward flash stands still, at every latitude | `edge_iff`, `shell_iff`, `bwd_sign` |
| outside it | `ζ > η`: the two run opposite ways (equator) | `outside_iff` |
| light's inner orbit | the forward rate is stationary in `r` (equator) | `orbit_iff_peak_fwd` |
| light's outer orbit | the backward rate is stationary in `r` (equator) | `orbit_iff_peak_bwd` |

For `a = 0.9 M`, in the equator (`ψ` is defined in §6):

| | `r/M` | `η` | `ζ` | forward `Mw` | backward `Mw` | `ψ` |
|---|---|---|---|---|---|---|
| horizon | 1.4359 | 0.5917 | 0 | 0.3134 | 0.3134 | 32.08° |
| inner orbit | 1.5579 | 0.5496 | 0.1960 | 0.3516 | 0.1888 | 30.02° |
| ergosphere | 2 | 0.4360 | 0.4360 | 0.3203 | 0 | 24.23° |
| outer orbit | 3.9103 | 0.2282 | 0.9017 | 0.2021 | −0.1464 | 12.96° |
| far | 10 | 0.0899 | 1.4481 | 0.0908 | −0.0872 | 5.14° |

**The orbits.** On a circle that keeps its place light needs mirrors. It needs none where the circle is a geodesic. Write the null condition as
`N(r, w) = 0`. The radial force on the circle is `∂N/∂r` up to a factor, and along `w = w(r)` we have `∂N/∂r + w′ ∂N/∂w = 0` with `∂N/∂w ≠ 0` outside the
horizon. So the force vanishes exactly where `w′ = 0`. The orbit that goes with the spin lies inside `3M` and the other outside (Lean,
`bulk_splits_the_hands`).

## 3. Energy, and Carter's constant

A flash at a turning point in the equator has `E = wL`: its energy, for its angular momentum, is its rate (Lean, `flash_rate`). So it can owe energy
exactly where the backward rate has turned forward, inside the ergosphere, and among flashes that go forward in time only the backward one can (Lean, `debt_iff`, `debt_runs_back`).
The backward rate is never above `Ω₊` outside the horizon, so when the hole swallows such a flash its area does not shrink (Lean, `wedge`,
`debt_is_paid`). That is Penrose's process: its debt is `η > ζ`.

A body falling freely keeps its energy `E`, its angular momentum `L`, its mass `μ`, and a fourth number that Carter found, `K = p_θ² + (aE sin θ − L/sin θ)² + μ²a² cos²θ`
(Lean, `carter_const`). In the frame of the strip it is a speed.

**Theorem 3** (Lean, `carter_is_strip_speed`, `energy_is_strip_clock`). Along any path, with a dot for its own time,

```
K = Σ (Σ θ̇² + Ẋ′²) + μ² a² cos²θ,        E(r² + a²) − aL = Δ √Σ/√(r² + a²) · Ṫ′.
```

So for light `K` is `Σ` times the square of its speed along the sphere, as the running frame sees it. For `a = 0` it is the square of the total angular momentum. The two brackets
that make the motion separate, `aE sin θ − L/sin θ` and `E(r² + a²) − aL`, are the step along the strip and the tick of its clock.

## 4. Once round, time does not close

`φ ↦ φ + 2π` at fixed `t` is, in the frame of the strip, the step `(−2πR sinh η, 2πR cosh η)`. It moves the clock, so the clocks of that frame close up round the
ring exactly when `a = 0` (Lean, `lap_slips`).

For clocks at rest the same thing is the gap `2π g_tφ/g_tt`. In the equator, outside `2M`, it is `4πJ/(r − 2M)` in far-off time, and two flashes sent off
together both ways round come home apart by twice that (Lean, `clock_does_not_close`, `home_first`):

```
T₋ − T₊ = 8πJ/(r − 2M).
```

The one that goes with the spin is first. On the clock at rest beside the mirror this is `8πJ/(r√(1 − 2M/r))`, Tartaglia's formula (arithmetic, not in Lean).

## 5. Between the horizons a boost becomes a turn

Between the horizons `Δ < 0`, and no light goes round. The sheet of `t` and `φ` is a space, a torus once `t` is closed, with a shape `z` in the upper half-plane
whose real part is `−ω` (Lean, `KerrTorus.kerr_interior_torus`). The two rates are now `−z` and `−z̄` (Lean, `light_is_the_shape`).

**Theorem 4** (Lean, `inside_is_a_turn`). With `tan χ = √(−Δ)/√(r² + a²)`,

```
−R z = tanh(η − iχ).
```

Only light's part has changed: `ζ` has become `iχ`. Outside, light's own share is a boost; inside, it is a turn; at the horizon it is nothing. So crossing
the horizon is the Wick rotation of `ζ`, with `η` untouched. The shape `z` is the variable of this tree's quantum lattice (`gowdyPt`), and where the
torus's area is a time the hole's `z` solves the classical equations that the lattice quantises (Lean, `kerr_interior_fieldEquations`). So what the lattice carries at a point is, for a
hole, the pair of light's two speeds.

## 6. The mean is a holonomy

Half the sum of light's two rapidities is `η`. Its Wick turn, the Gudermannian `ψ = gd η`, has `cos ψ = 1/cosh η` and `sin ψ = tanh η`.

**Theorem 5** (Lean, `mean_is_plaquette`). In the equator the SU(2) element `U = (r + ia)/√(r² + a²)` has the angle `ψ = gd η`.

`U` is the plaquette that `RH.SharedLink` reads for a plane of spin. At a horizon, for any number `n` of planes with spins `aᵢ`, the surface gravity is
`κr + ½ = ∑ (½ tr Uᵢ)²`, and every set of plaquettes with positive trace is the planes of some Myers–Perry hole (Lean, `temperature_is_plaquettes`,
`every_glue_is_a_hole`). Theorem 5 gives this plaquette a meaning at every radius: it is the part of light's two speeds that does not depend on the way
round.

**Reading.** That a plane of spin *is* a plaquette is the tree's dictionary (Tom, 2026-11-16: "the number of spin axes is its holonomy"). The numbers agree
exactly. No theorem says that a hole turns the links of a lattice.

## 7. The flip

The flip `z ↦ −1/z` exchanges the points `i r₊/a` and `i r₋/a` of the two horizons (Lean, `flip_swaps_horizons`). On the boosts it does this.

**Theorem 6** (Lean, `flip_swaps_the_boosts`). For `0 < a ≤ M`, in the equator, `sinh η₊ · sinh η₋ = 1`, and `ψ₊ + ψ₋ = π/2`.

*Proof.* `sinh η = a/r` and `r₊r₋ = a²`. The rest is the involution `sinh x* = 1/sinh x`, under which `gd x* = π/2 − gd x`. ∎

For the hole that this tree attaches to a prime `q`, with `M = (q + 1)/4`, `a = √q/2` and horizons `q/2` and `½`, the boosts are `sinh η₊ = 1/√q` and
`sinh η₋ = √q` (Lean, `prime_boosts`).

The flip is also a spin: the matrix `(0, −1; 1, 0)` is `−i · 2J` with `J = ±½`, and `h/2 = 2πJ` (Lean, `flip_is_J`, `round_is_half_h`). A quantum ring of springs with the
flip in one link closes with a sign. Each of its quanta has a half spin, and its lowest pair goes one each way round, with spins `½` and, up to a full lap, `−½`, and one energy (Lean,
`quanta_spin`, `two_hands`, `lowest_pair`). Give a wave of winding `m` the frequency `mw`, as `e^{im(φ − wt)}` has. Then round the hole the pair is split by exactly the
drag `ω`, which in energy is `h/2` for every half turn of the dragged space (Lean, `lowest_pair_split`, `split_is_flips`).

## 8. The picture

A spinning hole gives every circle round it a boost. Light adds its own to it, one way or the other, and what light can add shrinks on the way in: past the spin's
at the ergosphere, to nothing at the horizon, and into a turn beyond it. What is left when light's part is taken out is the spin's boost, and its turn is the holonomy. The
flip exchanges that boost between the two horizons.

## 9. What was known

- **Carter's form** of the metric and his constant are of 1968. Theorem 1 is two lines from the form, and Theorem 3 is the constant written in the frame that belongs to it.
- **The two rates** are the null directions of the metric on a circle, a textbook formula. Ziaie, Moradpour, Bezerra and Jawad write them in Carter's two brackets for
  a related metric.
- **The orbits.** That light's circular orbits are the critical points of the two rates holds for every stationary axisymmetric metric: they are the potentials
  `H±` of Cunha, Berti and Herdeiro.
- **The delay** is Sagnac's effect in Kerr's field, computed by Tartaglia in 1998.
- **Frame dragging, the ergosphere and Penrose's process** are classical.
- **Boost to turn:** that a horizon is where a time direction becomes a space direction is textbook. Theorem 4 says which rapidity turns.

We have not found Theorem 1 stated as a boost, nor Theorems 4 and 5, in the few papers looked at. That was a short search, not a survey, and no priority is claimed.
What is new here is the arrangement: one pair of rapidities in place of separate facts, its join to the tree's plaquette, shape and flip, and proofs in Lean from the metric.

## 10. What is not shown

- **A hole that acts on a lattice.** §6 is an equality, not a mechanism.
- **The quantum lattice on a hole.** As `ħ → 0`, states of bounded energy follow every periodic Gowdy solution whose points stay in one copy of the table, and nothing that does not solve
  the two field equations for `z` (Lean, `rootIIJoint`). The momentum constraint is not among them: some of what is followed is no vacuum metric (Lean, `followed_not_vacuum`). A piece of a hole's interior has not been extended to such a solution, so this does not yet apply to a hole.
- **A prediction.** At a fixed `ħ` the lattice should shift `z`, and with it light's two speeds. That shift has not been computed.
- **Off the equator** the orbits, the delay and the energy statements above are proved in the equator only.
- **A second reader.** No one has checked these files independently.

## 11. The Lean

All in `Vendor/Whole/`. `Dec30/ShannonGravity/Axioms.lean` prints the axioms of the folder's cited theorems: 380 of 380 are standard.

| file | theorems used here |
|---|---|
| `Dec30/ShannonGravity/BoostedCircle.lean` | `boosted_circle`, `light_on_circle`, `frame_rate`, `edge_iff`, `carter_is_strip_speed`, `energy_is_strip_clock`, `inside_is_a_turn`, `lap_slips`, `flip_swaps_the_boosts`, `prime_boosts` |
| `Dec30/ShannonGravity/TwoBoosts.lean` | `two_boosts`, `mean_is_plaquette`, `horizon_iff`, `shell_iff`, `outside_iff`, `orbit_iff_peak_fwd`, `orbit_iff_peak_bwd`, `clock_does_not_close` |
| `Dec30/ShannonGravity/MirrorRing.lean` | `light_every_latitude`, `light_is_the_shape`, `bwd_sign`, `rates_meet`, `home_first`, `flash_rate`, `debt_iff`, `debt_runs_back`, `wedge`, `debt_is_paid`, `lowest_pair_split`, `split_is_flips` |
| `Dec30/ShannonGravity/Hands.lean`, `FlipIsJ.lean` | `quanta_spin`, `two_hands`, `lowest_pair`, `bulk_splits_the_hands`; `flip_is_J`, `round_is_half_h` |
| `Dec24/GravityLaw/KerrTorus.lean`, `KerrInterior.lean`, `Bogoliubov/Modes.lean`, `KerrGeodesic/Carter.lean` | `drag`, `kerr_interior_torus`; `kerr_interior_fieldEquations`; `kerr_mode`; `carter_const` |
| `Dec25/WeakCoupling/GluedHole.lean`, `Dec25/HoleComplexTime/TwoHorizons.lean` | `temperature_is_plaquettes`, `every_glue_is_a_hole`; `flip_swaps_horizons` |
| `Dec30/EinsteinLimit/Only.lean`, `OnlyCheck.lean` | `rootIIJoint`; `followed_not_vacuum` |

The pictures, live: `dag/viewer/flip.html`. The joins: 608, 609, 612, 613 in `dag/plans/2026-12-23_missing_joins.md`.

## References

- B. Carter, Global structure of the Kerr family of gravitational fields, *Phys. Rev.* 174 (1968) 1559.
- A. Tartaglia, General relativistic corrections to the Sagnac effect, *Phys. Rev. D* 58 (1998) 064009, [gr-qc/9806019](https://arxiv.org/abs/gr-qc/9806019), eq. (9).
- P. V. P. Cunha, E. Berti, C. A. R. Herdeiro, Light ring stability in ultra-compact objects, *Phys. Rev. Lett.* 119 (2017) 251102, [arXiv:1708.04211](https://arxiv.org/abs/1708.04211), eq. (7).
- A. H. Ziaie, H. Moradpour, V. B. Bezerra, A. Jawad, On some applications of the Sagnac effect, [arXiv:2202.11710](https://arxiv.org/abs/2202.11710), §III.
- R. C. Myers, M. J. Perry, Black holes in higher dimensional space-times, *Ann. Phys.* 172 (1986) 304.
