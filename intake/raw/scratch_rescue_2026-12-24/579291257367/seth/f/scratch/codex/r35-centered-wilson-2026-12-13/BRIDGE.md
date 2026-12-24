# Centered Wilson correlations by exchanging two copies

All statements here use the finite periodic four-dimensional SU(2) Wilson law at any real β. The key identity is [CutCovariance.lean](CutCovariance.lean), theorem `R35.Cut.signed_product`.

Take two independent whole configurations U and V under that law. For each chosen link set A, exchange the two copies on exactly those links. The Haar integral is invariant by [CutExchange.lean](CutExchange.lean). Write a for minus the sum of the two Wilson actions, σ for that exchange, and ΔF for F(U) − F(V). The signed contrast is

    r_A = tanh((a − a∘σ)/2) = (exp(a) − exp(a∘σ)) / (exp(a) + exp(a∘σ)).

[CutOdd.lean](CutOdd.lean) proves that multiplying an odd integrand by this contrast preserves its integral against exp(a). For F supported inside A and J supported outside A, the product ΔF ΔJ is odd. Only plaquettes having links on both sides of A contribute to a − a∘σ. Whenever two cuts have disjoint sets of crossing plaquettes, each contrast is invariant under the other exchange. This follows from the plaquette action in [CutBoundary.lean](CutBoundary.lean) and requires no probabilistic independence of the cuts.

For n such cuts separating the same two observables, write W = ∏ᵢ r_{Aᵢ}. Iterating the odd integral identity gives

    Covβ(F,J) = (1/2) Eβ⊗β [ W ΔF ΔJ ].

This equality retains the signs and both periodic interfaces for a slab. At n = 0 the product is one. [CutWeighted.lean](CutWeighted.lean) bounds the centered correlation by the square root of `retained` times the Wilson L² norm of J, where `retained` is (1/2) Eβ⊗β [(W ΔF)²]. [CutAnti.lean](CutAnti.lean) proves that W is symmetric under interchanging the complete copies. [CutTriple.lean](CutTriple.lean) proves cyclic invariance for the three-copy integral with the same factor 1/2.

If the number of crossing plaquettes of cut i is at most Mᵢ, each contributes at most 4|β| to the difference of pair actions. Thus [CutEstimate.lean](CutEstimate.lean) gives a centered correlation bound, relative to the two L² norms, of

    ∏ᵢ tanh(2 |β| Mᵢ).

For periodic slabs Mᵢ = 6L³ and n is the shorter periodic distance. The bound is strict for positive separation and fixed volume. For fixed nonzero β and fixed separation it approaches one as L increases. It supplies no volume-uniform physical gap. Localized cuts can have costs independent of the ambient volume for fixed source support and fixed lag.

## Does the contrast retain information?

Let P be the normalized joint density of the two Wilson copies. The overlap of P with its exchange on A is the Hellinger affinity

    H_A = ∫ √(P · (P∘σ_A)) d(Haar ⊗ Haar).

Theorems `affinity_single` and `affinity_product` in [CutAffinity.lean](CutAffinity.lean) bound E[1 − r_A] by H_A and E[1 − W] by ∑ᵢ H_{Aᵢ}. The expectations in this paragraph use the two-copy Wilson law, so E[f] equals twice the Lean expression `average β f`. [CutLoss.lean](CutLoss.lean) allows both signs in every factor. No independence among the exchanges is used. For arbitrary cuts the second moment E[(1 − W)²] is at most 2∑ᵢ H_{Aᵢ}.

When crossing face sets are disjoint, W is odd under each exchange. Reapplying the exchange identity to W yields E[W] = E[W²]. Thus E[(1 − W)²] = E[1 − W] ≤ ∑ᵢ H_{Aᵢ} by `affinity_square_sharp`. For a source F supported inside each cut, [CutSign.lean](CutSign.lean) proves the corresponding identity E[W(ΔF)²] = E[W²(ΔF)²].

These estimates test how much can be lost by discarding the signs. If the sum of the affinities tends to zero, W approaches one in this two-copy mean-square sense. No decay of the affinities is assumed or proved here. A physical-scale contraction still needs a strict bound that persists through the volume limit and refinement, for the required class of centered tests.
