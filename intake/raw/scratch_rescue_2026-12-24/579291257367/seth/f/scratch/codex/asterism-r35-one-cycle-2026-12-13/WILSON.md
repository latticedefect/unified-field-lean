# Finite Wilson moments of the decomposed operator

Write Aₚ = g.mainLp p + g.remOff p, S = wilsonAction N L β and Z(β) = wilsonPartitionFunction N L β. Every result in WilsonMainOff.lean bounds the canonical StatementsV3.wilsonExpectation and proves integrability of its numerator. All estimates concern a fixed finite periodic lattice.

* For β ≥ 0 and N > 0, wilson_mainOff_le gives Eβ ‖T‖ᵖ ≤ Aₚᵖ / Z(β), p = 3 or 4. The unitary trace bound gives S ≥ 0 plaquette by plaquette.
* For any real β, wilson_cubic_mainOff_le gives Eβ ‖T‖³ ≤ A₄³ Z(4β)^(1/4) / Z(β). Hölder pairs ‖T‖³ with exp(−S) under latticeHaar. The fourth power of the density integrates to exactly Z(4β).
* For any real β, wilson_weighted_mainOff_le gives Eβ ‖T‖ᵖ ≤ Aₚᵖ / Z(β) if the decomposition instead holds for exp(−S/p) T. The Haar numerator is exactly the p-th moment of this tilted norm by wilson_moment_eq_weighted in Gibbs.lean. These readings must cover the tilted operator.

All three statements require Haar-measurable norm up to null sets, an almost-everywhere OperatorSplit, and two OneCycleInput witnesses on latticeHaar for the leading corner and off-corner remainder with their stated graph data. The first two use the same untilted operator. No specific graph or truncated heat kernel has been certified to supply these inputs on the lattice. The Z factors can carry volume dependence. Neither a uniform physical bound nor a gap assertion follows here.
