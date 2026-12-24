# A one-site change in the two-slice Wilson operator

For periodic SU(2), side length L ≥ 2 and 0 ≤ β ≤ 3/50, [SpokeEndpoint.lean](SpokeEndpoint.lean) compares two operators between the same Hilbert spaces. The full operator has norm **one**. The change caused by removing the twelve normalized spatial densities at a single site x satisfies

    ‖T − B‖ ≤ 1/39
    ‖T − B‖ / dst n ≤ 2/5                 for n ≥ 6.

Here `dst n` is the existing `D_ST(n, 18, 39/500)`. The estimates hold uniformly in the lattice size and the exterior links in the underlying local calculation.

## Physical boundary states

A slice observable is any continuous real function of all spatial links at the specified time. [SpokeAxis.lean](SpokeAxis.lean) proves that interchanging the designated time direction with axis 3 preserves the Wilson expectation. This includes axis 0 used by the site reflection convention. In these coordinates a state is its observable multiplied by the square root of the normalized Wilson density, in L² of configuration Haar measure. Thus its squared norm equals the Wilson expectation of the observable squared.

[SpokeBoundary.lean](SpokeBoundary.lean) takes the closed linear span of these states at each time. From input time t to output time s, T is the inclusion of the input space followed by orthogonal projection to the output space. For probes F at s and J at t,

    ⟨F, T J⟩ = Eβ[F J].

Take s and t different from the time of x. In the notation of [WILSON.md](WILSON.md), write H(U) = inner(1,U) and M₀(U) = ∫ M(g) dg. The comparison operator B compresses multiplication by M₀/H to the same boundary spaces. Its physical entry is

    ⟨F, B J⟩ = C ∫ F(U) J(U) weightβ(bulk x, U) dU / ZWilson.

The bulk includes all twelve incident mixed temporal plaquettes and every other plaquette outside the spatial star. The prefactor C and the original partition function are retained. The theorem `past_future` uses axis 0 and times x₀−1 and x₀+1. Periodicity identifies these two slices when L = 2.

## Exact expansion and bounds

[SpokeMasks.lean](SpokeMasks.lean) turns each conditional correction a into multiplication by a M₀/H. For the patch with every edge crossed and all coefficients one, the sum over subsets equals multiplication by 1 − M₀/H. Consequently `boundary_sum` expresses T − B as the sum of the compressed operators over all 4,096 subsets of the twelve spatial edges. The empty term vanishes. Each support appears once, including nontriangular subgraphs.

The pointwise bound H ≥ (39/40) M₀ costs at most 40/39 in operator norm. [PatchMargin.lean](PatchMargin.lean) supplies the factor 39/100 before this conversion. Orthogonal compression costs at most one. Together these give the factor 2/5 for the sum of the operator norms, including the separate placement estimates at their respective values of n. The theorem `boundary_signed` also allows continuous real weights bounded by one on each mask.

The constant probes attain norm one for T. The local estimates control the change at x. They give no bound below one for the full operator on a vacuum complement, no composition law for time steps and no identification with a reflection-positive quotient.
