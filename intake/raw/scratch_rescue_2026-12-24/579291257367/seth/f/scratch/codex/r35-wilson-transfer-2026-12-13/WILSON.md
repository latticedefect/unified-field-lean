# Six spatial links in the four-dimensional Wilson law

For periodic SU(2) with side length L ≥ 2, fix a site x and take direction 3 as time. Write `U[g]` for `refill U x g`. This inserts six outward-oriented spatial links, inverting the three stored incoming links. In `R35.Spokes.integral_refill`, averaging over the configuration Haar law and then those six Haar coordinates gives the original configuration Haar integral.

## Action and observables

Let `O(U)` be the Wilson factor of all plaquettes outside the 24 incident ones. The twelve mixed plaquettes contribute `M(g) = exp(−12β + βs(g))`, where `s` is their sum of real half-traces. For the twelve spatial plaquettes, `P(g)` is the product of normalized Wilson densities `Dβ(gₐ zₐᵦ gᵦ⁻¹)` on the octahedron. Each `zₐᵦ` uses only the exterior links. With `C = (exp(−β) Zβ(β))¹²`, [SpokeLaw.lean](SpokeLaw.lean) proves

    exp(−wilsonAction(U[g])) = C O(U) M(g) P(g)
    inner(F,U) = ∫ F(U[g]) M(g) P(g) dg
    reduced(F) = ∫ O(U) inner(F,U) dU
    numerator(F) = C reduced(F)
    wilsonPartitionFunction = C reduced(1)
    wilsonExpectation(F) = reduced(F) / reduced(1).

These identities hold for every real β and continuous signed observable F. The denominator is strictly positive. For any anchor c fixed during the g integral, [SpokeResidual.lean](SpokeResidual.lean) writes the inner integral as

    c (1 + K) + ∫ (F(U[g]) M(g) − c) P(g) dg,    K = ∫ P(g) dg − 1.

The theorem `expectation_anchor` retains both remainders in the Wilson quotient. Anchors may depend on U.

## Relative error with the mixed plaquettes retained

For each time orientation the six translated fundamental characters sum to a function of Haar second moment 6. Distinct spatial coordinates have zero cross moment. The two sums share the same six spokes. Their average is s, so convexity gives `∫ s² ≤ 6` in [SpokeMoment.lean](SpokeMoment.lean). Simultaneous central negation flips s and preserves P. For any continuous invariant f, [SpokeTilt.lean](SpokeTilt.lean) replaces the weight M in the normalized integral by `cosh(βs)` exactly.

When `0 ≤ β ≤ 3/50`, the inequalities `|s| ≤ 12` and `cosh(βs) − 1 ≤ (53/100) β²s²` apply. Taking `f = P − 1`, the absolute value of its Haar mean is at most 1/160 and its absolute value at most 6/5. With `T = ∫ M(g) dg > 0`, [SpokeRatio.lean](SpokeRatio.lean) proves

    |inner(1,U) / T − 1| ≤ 1/160 + (6/5)(53/100) β² · 6 ≤ 1/40.

Theorem `ratio_contraction` divides the absolute error by `dst d` for `d ≥ 6` and gives 2/5. This is a one-site estimate, uniform in exterior links, site and volume. A contraction for an entire time step would require control of how such local operations combine.
