# Conditional decay for reflected SU(2) Wilson products

Local draft for the November YM checkout at 4b716a3c. It continues [the spatial boundary test](PINNED.md) without changing that hypothesis. All theorem names below are in R35.Block or R35.Block.Reflected.

## 1. What was proved

Let Wₖ = 2^rₖ Hₖ, with Hₖ ≥ 2, and use even lattices of side Lₖᵥ = 2Mₖᵥ = nₖᵥ Hₖ with Mₖᵥ → ∞ at fixed k. Take real continuous probes Fₖᵥ on the full configuration space supported on time coordinates below sₖ Hₖ. The probes can include finite products. At each sufficiently late k assume the following for all sufficiently large v.

* The pinned test holds in the time direction at cₖ = 1/[2(1+δ/4^rₖ)], with the **same δ > 0** for all k.
* The Wilson standard deviation of the probe is at most Cₖ, finite at fixed cutoff. No uniform upper bound on Cₖ is required.

Let Gₖᵥ(m) be the centered reflected Wilson Gram entry for Fₖᵥ at separation 2(m+1)Wₖ and write Aₖ(m) = limsupᵥ Gₖᵥ(m). Put q = (1+√δ)⁻². Then [reflected_volume](WTLimit.lean#L229) gives 0 ≤ Aₖ(m) ≤ qᵐ Aₖ(0) for each m at sufficiently late k. If Aₖ(0) is eventually bounded above independently of k, [reflected_refinement](WTLimit.lean#L279) proves for every natural m

    0 ≤ limsupₖ Aₖ(m) ≤ qᵐ limsupₖ Aₖ(0).

The first term is at 2Wₖ, never zero separation. This is a comparison of iterated upper limits. In the schedule with lattice spacing τ/(4Wₖ) for τ > 0, the separations are (m+1)τ/2. If Wₖ tends to infinity this is a refining lattice with rate 4 log(1+√δ)/τ on that time grid. The distinct [row theorem](WTLimit.lean#L76) includes the spacing limit and physical volume growth for Lₖᵥ = (v+8)Wₖ. It bounds the iterated upper limit of the centered row operator norm at (m+1)Wₖ by √2 (1+√δ)⁻ᵐ.

### Derivation and evidence

1. For Dᵢ the orthogonal loss projection and A = ∑ Dᵢ, the signed estimate on the orthogonal complement of ker A implies closed range. Solve Ax = f there by [gen_preimage](WTInverse.lean#L11). Put uᵢ = Dᵢx. Give each block weight wᵢ = (1+t)^dᵢ, where t = √δ/2^r and the clipped distance dᵢ changes by at most one per edge of the cycle. Its values on the blocks touching the source and target are 0 and ℓ, respectively.
2. The difference 2⟨∑uᵢ,∑wᵢ²uᵢ⟩ − ‖∑wᵢuᵢ‖² expands to the sum of (wᵢ²+wⱼ²−wᵢwⱼ)⟨uᵢ,uⱼ⟩ over all ordered pairs. The coefficients are nonnegative. For neighbors the coefficient is at most (1+t²)wᵢwⱼ. Under the pinned bound, each unordered edge costs at most half the sum of its two weighted diagonal terms. Every vertex meets two edges. The remaining distinct pairs contribute nonnegatively by the separated projection identity. This proves [weighted_cycle](WTCycle.lean#L10) and its [Wilson application](WTWilson.lean#L17).
3. The source pairing equals ‖f‖². Pairing the weighted sum with g multiplies ⟨f,g⟩ by (1+t)^ℓ. Cauchy–Schwarz gives (1+t)^ℓ |⟨f,g⟩| ≤ √2 ‖f‖ ‖g‖, with no count of the source or target blocks. Since (1+t)^(2^r) ≥ 1+√δ, this yields the [window and product estimates](WTProducts.lean). No composition law for finite periodic row operators is assumed.
4. Translation and reflection place the two time supports in the required windows, including the one-link shift for reflected temporal links. For fixed m there is room on both arcs eventually in volume. [gram_upper](WTLimit.lean#L192) gives the preliminary bound √2 Cₖ² qᵐ. Reflection positivity supplies eventual nonnegativity and the three-point log-convexity inequality. [profile_lc](WTLimit.lean#L117) passes it to the volume upper limit, even if different lags approach it on different subsequences.
5. For a nonnegative log-convex profile G with G(j) ≤ C qʲ, the existing ratio theorem applied to each translate gives G(j+1) ≤ qG(j). A larger ratio at any positive term would force faster geometric growth than the upper bound permits. The [formal proof](WTLimit.lean#L142) also handles zero values without dividing. Induction removes Cₖ before the outer limit. Eventual boundedness of the first separated values justifies the last real limsup estimate.

The public ASTERISM graph record for [limsup_mul_le](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Topology/Algebra/Order/LiminfLimsup.lean) is `checked:e813f8de370097bb46ac36afcab5da10e122d6c07b05b1d6db3a45a096e633d7`. Along a filter, both real functions must be bounded above, the first frequently nonnegative, the second eventually nonnegative. The limsup of their product is at most the product of their limsups. The record marks verification local, Lean 4.34.1, propext, Classical.choice and Quot.sound. This supplies the product step, not a Wilson estimate.

The [offline replay](weighted-replay.txt) passed 9 kernel replays, 86 axiom reports and 3 [typed applications](WTAudit.lean#L94) on Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The reports include the two supporting declarations limsup_mul_le and YMCentre.LogConvexGap.seq_ratio_le. No dependencies outside propext, Classical.choice and Quot.sound were reported as axioms. All ten source files match the [manifest](weighted-modules.sha256) with SHA-256 de0a182baccf8cc7d65f428769ddc5260997fd1da7ec97687b62ee1ac89b0eb1. Separate source reviews covered the fixed-volume-to-limsup argument and the refinement quantifiers. The [replay script](weighted_replay.py) depends on the local pinned cache and predecessor files. The audit is local only.

## 2. Which obligation this removes

Given the pinned test, the previous single-lag result now extends to arbitrary fixed integer lags on a physical time grid. For the reflected products a uniform bound on the zero-separation variance is unnecessary. Only a cutoff-dependent bound in volume and a uniform bound at one positive separation enter the estimate. No unique volume limit is needed for the inequality.

## 3. What remains unproved

The signed test is open. For each fixed exterior collar and all allowed centered gauge-invariant spatial rim functions U,V it requires 2 Eₓ(UV) ≤ cₖ [Eₓ(U²)+Eₓ(V²)] under the actual conditional Wilson measure. The theorem also does not supply the first-separation bound, positivity of its limit, the calibrated trajectory, convergence and identification of all renormalized products, continuum reconstruction, the Hamiltonian gap or an extension beyond SU(2). It does not prove a finite-volume ratio bound uniform over growing lags.

## 4. Next smallest decisive question

At stride two, can admissible centered spatial plaquette probes at a fixed collar exceed the proposed bound? A single violating pair rejects the test at that choice of parameters. Excluding a whole schedule requires violations arbitrarily far along the relevant cutoff and volume tails. If no such pair is found, the full supremum still needs an upper bound. Separately the continuum estimate to seek for each renormalized product is boundedness of its reflected Gram entry at τ/2 in the same volume-first schedule.
