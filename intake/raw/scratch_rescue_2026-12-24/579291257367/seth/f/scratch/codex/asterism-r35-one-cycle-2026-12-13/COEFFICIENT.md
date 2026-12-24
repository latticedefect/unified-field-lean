# The Wilson coefficient tail

For one bare SU(2) face, fix any β > 0. Let k be twice the spin and d = k + 1.
The variable uₖ is the canonical `YMCentre.Toy2D.cHat β k` from
`lean/src/YMCentre/Toy2D/BesselAngle.lean`. With the angle law proportional
to exp(β cos θ) sin² θ dθ on [0, π], the normalization is

    uₖ = ∫ exp(β cos θ) sin θ sin(dθ) dθ / (d ∫ exp(β cos θ) sin² θ dθ)
       = J(β, k+1) / J(β, 1),
    J(β, k) = ∫ exp(β cos θ) cos(kθ) dθ.

The real coefficient d uₖ thus has squared mass (d uₖ)². The second d
in the absolute evaluation bound pays for character evaluation.

## Full series in WilsonCoefficient.lean

The canonical recursion `J_sub_two`, positivity `J_pos` and monotonicity
`J_succ_le` give `R35.wilson_ratio_bounds` at every k ≥ 0,

    β / (β + 2(k+2)) ≤ uₖ₊₁ / uₖ ≤ β / (2(k+2)).

All following sums start at k = n + 3 with n ≥ 0.

* **Exponential weight.** For every s > 0, put gₖ = exp(s k(k+2)/2).
  Once k+2 ≥ 128(1+2/β)/s², the lower ratio bound and (1+x)² ≤ exp(2x)
  for x ≥ 0 give gₖ₊₁ uₖ₊₁² ≥ 4 gₖ uₖ². These terms are strictly positive.
  Both ∑ gₖ uₖ² and ∑ gₖ (d uₖ)² diverge by
  `R35.wilson_gross_diverges` and `R35.wilson_gross_mass_diverges`.
* **Polynomial weight.** Put wₙ = (n+4)²(n+1)(n+2).
  Once n ≥ 8β the upper ratio bound is at most 1/16. The polynomial
  factor wₙ d² grows by at most 64 per step. The resulting energy terms
  shrink by at least a factor of four. `R35.wilson_poly_summable` gives
  E = ∑ wₙ (d uₖ)² < ∞. `R35.wilson_poly_evaluation` uses the
  `WeightedTail` Cauchy–Schwarz estimate with ∑ d²/wₙ = 1 to give
  absolute summability and ∑ d² uₖ ≤ √E.

## Scope of the change

Experiment 46B, lines 109–118, distinguishes the heat-kernel coefficients
exp(−t k(k+2)/4) from the Wilson ratio Iₖ₊₁(β)/I₁(β). Lines 976–993
use a shifted heat-kernel time t−s with a finite cutoff of 24.
For the squared heat-kernel coefficients this shift multiplies by gₖ.
The two divergent series rule out directly charging the same exponential
weight to the full bare Wilson coefficient sequence. A finite cutoff
cannot test that requirement.

The polynomial estimate uses a different energy and needs its own budget.
It gives no uniform bound in β, no verdict on possible extra damping
after graph contraction, and no identification of the graph coefficients.
Neither a full lattice estimate nor a physical mass gap follows here.
The Lean proof uses the exact angle integrals. It requires no special-function
library identity or floating-point evaluation.
