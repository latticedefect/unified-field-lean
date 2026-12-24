# The centered operator between periodic Wilson rows

## Finite volume

Use the normalized periodic SU(2) Wilson law on the four-dimensional box of side L > 0. A row records the three spatial links at each site of a fixed time. In `R35.Spokes`, [CenterRows.lean](CenterRows.lean) restricts the physical row operator from time t to time s to the closed subspaces orthogonal to the constant vector. Its norm equals that of the full operator with the rank-one constant term removed. By [row_criterion](CenterCriterion.lean), for c ≥ 0 the norm is at most c exactly when every pair of centered continuous real row functions F at s and J at t satisfies

    |E[FJ]| ≤ c √E[F²] √E[J²].

Density in both Hilbert spaces gives the converse. All expectations use the same Wilson law.

Set m to the shorter periodic distance from s to t. The m nested slabs around s have disjoint crossing face sets, each with 6L³ faces across the two arcs. For time axis 0 and every real β, [row_finite](CenterFinite.lean) gives

    ‖rowTransfer 0 β s t‖ ≤ arcCap = tanh(12 |β| L³)^m.

For distinct times this is strict and the operator vanishes at β = 0. For equal times the bound is one. [arcCap_deficit](CenterCap.lean) gives 24 |β| L² (1 − arcCap) ≤ 1. Thus the bound tends to one whenever |β| L² tends to infinity, even with varying times. This leaves the limit of the actual norm open.

## A sufficient test using only F

For independent Wilson configurations U, V, Z let W be the product of signed [exchange contrasts](BRIDGE.md) for these slabs. Put f(U,V) = W(U,V)(F(U) − F(V)) and R(U) = E_V f(U,V). [predictor_identity](CenterSigned.lean) gives Cov(F,J) = E[RJ]. The [orthogonal residual](CenterProjection.lean) f − R(U) + R(V) pairs to zero against every one-copy difference. Its [cycle identity](CenterCycle.lean) yields

    retained = E[f²]/2
    score = retained − E[(f(U,V) + f(V,Z) + f(Z,U))²]/6 = E[R²].

`SourceTest` asks for score ≤ c² E[F²] for every centered continuous F on row s. It suffices by `row_signed`. Yet [predictor_self](CenterOverlap.lean) gives E[RF] = retained, so this test requires retained ≤ c E[F²]. For F with oscillation at most D, `necessary_overlap` consequently requires

    2(1 − c) E[F²] ≤ D² ∑ᵢ Hᵢ,

where Hᵢ is the Hellinger affinity of the two-copy law with its exchange on slab i. This restriction concerns the sufficient test. No decay of Hᵢ is assumed.

## Volume before refinement

[physical_stride](CenterScale.lean) takes arbitrary couplings b(k), natural strides p(k), a(k)p(k) → τ > 0 and positive side lengths N(k,v) → ∞ in v for each k. Assume a common 0 ≤ c < 1 satisfies `SourceTest` at times 0 and p(k) modulo N(k,v) for every sufficiently large k and then every sufficiently large v depending on k. The theorem gives

    limsupₖ limsupᵥ ‖rowTransfer 0 (b k) 0 (p k)‖ ≤ c < 1.

For every ε > 0 the same eventual quantifiers give positive lag m, |a(k)m − τ| < ε and norm ≤ c. The uniform interacting SU(2) estimate remains open. At any fixed nonzero b(k), `cap_obstruction` rules out obtaining it from the displayed finite-volume bound alone. These are periodic two-row statements without a semigroup or reconstruction claim.
