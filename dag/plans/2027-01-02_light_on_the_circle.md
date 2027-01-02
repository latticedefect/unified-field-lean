# Light on the circle (2027-01-02)

Tom, 2027-01-02: "Light on the circle". The third rung, after joins 1115 (colour at one point) and 1124 (gravity and colour at one point).

## On paper, checked in Sage against the tree's own metric

Gowdy's metric with one polarisation, `gowdy P 0 λ`, and light with the potential `ψ(τ, θ) dσ`, `κ = 2`, `e = 1`. Einstein's equations with the stress of light and Maxwell's hold
exactly if `((τ − P)/2, ψ, (λ + τ − 2P)/4)` is a **vacuum** Gowdy metric. The coefficient of `ψ` is 1. This is Bonnor's transformation: **light is gravity's second polarisation**.

- The table for gravity with one polarisation and light is the same hyperbolic plane, `z = ψ + i e^((P − τ)/2)`. My guess of 2 January that it becomes the complex hyperbolic
  plane is for the general case, both polarisations and both potentials; this plane lies in it, totally geodesic. The general case is not done.
- `x ↦ −x` on the table is the conjugation of charge; `x ↦ x + 1` is a shift of the potential, a large gauge transformation if the unit of the holonomy round `σ` is 1 (put in).
  The inversion is not a relabelling of the torus's sides: it mixes the metric and light.

## Fixed statements (`Vendor/Whole/Jan02/LightCircle/`, `RH.LightCircle`)

1. `lit_iff_vacuum`: the dictionary, for every open set of space-time and all `C²` functions.
2. `rootIILight`: the quantum circle of tables follows every such metric with light, and what its states follow, without ripples and with momentum zero, is one.
3. `one_state`: one and the same states follow a vacuum metric and its partner with light.
4. An example with light in it that changes in time.

## Log

| Statement | Status | Lean |
|---|---|---|
| 1 the dictionary | proved | `Dictionary.lean`, `lit_iff_vacuum`, `combine` |
| 2 Root II with light | proved | `Quantum.lean`, `rootIILight` |
| 3 one state | proved | `one_state`, `partner_lit` |
| 4 an example | proved | `flight_lit`, `flight_shines`, `light_is_followed` |

Recorded as join 1129. Next: both polarisations with light (on paper, the complex hyperbolic plane: a new table and a new lattice), then colour on the circle.
