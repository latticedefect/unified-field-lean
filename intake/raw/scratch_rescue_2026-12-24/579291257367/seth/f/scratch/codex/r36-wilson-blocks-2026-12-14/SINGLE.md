# Wilson correlations and the scale of the local bound

Private, local Lean draft · Track A · Yang–Mills checkout 4b716a3c3c. The proof uses the full four-dimensional periodic SU(2) Wilson measure. It does not assert a continuum mass gap.

## 1. What was proved

**Local to global at small |β|.** In [small_masks](SCMerge.lean#L46), let A,B be any two finite sets of links, including overlapping sets. Continuous real U,V depend only on the complements of A,B respectively. U has zero conditional expectation given the exterior of A∪B. For every lattice side L > 0 and every |β| ≤ 1/32768,

    Eβ[UV] ≤ (15/34) ‖U‖₂ ‖V‖₂.

The norms and inner product use normalized Wilson weights. The theorem is one-sided. [small_pinned](SCMerge.lean#L63) gives the spatial test for every allowed adjacent pair, every pinned collar and every block stride h ≥ 2. Its test functions carry the support, gauge and centering conditions in [SpatialTest](FPMain.lean#L21).

* [Incidence](SCDegree.lean#L29) bounds the number of action faces meeting a link by 16 and the number of links sharing such a face by 64, including possible repetitions before taking the union. These bounds are deliberately loose.
* [Density](SCBound.lean#L14) factors the complete weight M = R a. R omits exactly the faces incident to e. Each face contributes between zero and two. Hence |log a| ≤ 32|β| ≤ 1/1024 and |a−1| ≤ 1/512.
* [Cancellation](SCIntegral.lean#L44) takes N to be the Haar refresh of V at e. For U independent of the e coordinate, both R U (V−N) and R N (V−N) integrate to zero. The pointwise inequality in [density_pair](SCBound.lean#L41) retains these two signed terms. Integration gives 2 Eβ[U(V−N)] ≤ (Eβ[U²]+Eβ[V²])/256. V need not be centered.
* [Exterior spaces](SCExterior.lean#L92) use closure and rescaling. When V ignores f, N ignores both e and f, so pairing against the first exterior orthogonal to the intersection removes N. Each resulting angle is at most 1/256. [Single-link losses](SCMerge.lean#L26) inherit the corresponding negative bound, and [separated losses](SCLocal.lean#L45) have a nonnegative inner product by commutation.
* [Restricted kernel](SCKernel.lean) uses Haar refresh on A∪B only. [The signed sum](SCGraph.lean) for the generator T of these losses gives ‖Tx‖² ≥ (3/4)∑ᵢ ‖Dᵢx‖². Solve Tx=U. Split the sum as P+Q with P over A and Q over B∖A. Then ⟨P,U⟩=⟨Q,V⟩=0. Each endpoint in the rectangular cross sum is charged at most 64/512. Thus ‖P‖²=−⟨P,Q⟩ ≤ ‖U‖²/6, and 1/√6 ≤ 15/34.
* [Physical decay](SCPhysical.lean#L25) follows on the indicated grid. More decisively, [small_vanish_even](SCPhysical.lean#L79) gives zero iterated upper limit of the centered row norm for every diverging lattice lag when |β| is eventually in this range and even torus sizes grow at each cutoff. It uses fixed stride two with successively larger test lags. It does not interchange limits.

**Necessary scale at arbitrary β.** Write G(j) for the volume limsup of the reflected connected Gram entry of a continuous real probe at lag 2(j+1)h. The volume sequence has 2Mᵥ=nᵥh, h ≥ 2, Mᵥ → ∞. At fixed cutoff the probe has time support below sh and bounded Wilson standard deviation for all sufficiently large volumes. The bound may diverge with the cutoff. For t>0 suppose that all sufficiently large volumes satisfy the pinned test at c=1/[2(1+t²)].

1. [shifted_volume](SCPhysical.lean#L126) applied at dyadic exponent zero gives 0 ≤ G(j+m) ≤ (1+t)^(−2m) G(j). The shifted profile obeys the same reflection log-convexity and exponential envelope. Applying the profile comparison to it cancels the cutoff-dependent prefactor.
2. [pin_budget](SCPhysical.lean#L184) uses Bernoulli's inequality. If G(j) ≤ B and G(j+m) ≥ η > 0, then η(1+mt)² ≤ B. For m>0 the permitted t is at most (√(B/η)−1)/m. [pin_violation](SCPhysical.lean#L209) proves that strict violation forces a failed spatial test on a neighboring pair at arbitrarily large volumes. The statement is existential.
3. [loss_of_signal](SCPhysical.lean#L233) lets j,m,h and t vary by cutoff k. With one uniform upper bound on Gₖ(jₖ), if mₖ tₖ tends to infinity, Gₖ(jₖ+mₖ) tends to zero. [small_loss_of_signal](SCPhysical.lean#L274) needs only mₖ → ∞ in the small-|β| range, in addition to the support, baseline, variance and volume conditions. This leaves open observables outside these hypotheses.

### Verification and public leads

[Typed applications](SCAudit.lean) · [module hashes](single-modules.sha256) · [replay](single-replay.txt). Project Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The local worker used the project manifest and imports, verified upstream object hashes and treated warnings as errors. Nine module replays, 31 axiom reports and five typed applications passed. All dependencies listed by the axiom audit were among propext, Classical.choice and Quot.sound. Other subagents reviewed the proof sources. The new packet manifest is 0c48758b587a508e3514c93158beea8ac2b717cb1ee62b66d87421eba8131da7.

The authorized ASTERISM client exposed 12 tools, with no agent_guide. Public search and inspection were read-only. No private material went to the service.

* [Wu–Dobrushin Poincaré estimate](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StatisticalMechanics/DobrushinPoincare.lean#L781), source:4ec9ff7a401b49722978ef1b9c248bfa:61. Finite discrete product, nonempty index type, normalized full-support probability, real f. Its coefficient is one minus the Perron root of the influence matrix. This is a source record only. No kernel certificate from that record was assumed or used.
* [Real.add_one_le_exp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean), checked:902e8bc68d554eb12a3a02c1e4d78edf7efe0663a38d4abec3966a41fe11b75b. All real x. Used at x and −x.
* [one_add_mul_le_pow](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Ring/Pow.lean), checked:9dbf7dec23cd16128f850e98b7429de1e9b64da81e7f6a09982e87089775f1c7. In a linearly ordered strict ordered ring for a ≥ −2 and natural m, 1+ma ≤ (1+a)^m. Used over the reals for t>0. Both checked records report local verification under Lean 4.34.1. Project replay independently checks the applications with 4.33.1.

## 2. Which hypothesis was removed

The pinned estimate and the resulting physical correlation bound now follow from the actual Wilson weight throughout the stated small-|β| range. The scale restriction at general β supplies a test that can falsify proposals for a uniform microscopic contraction using a surviving separated signal.

## 3. What remains unproved

The trajectory βₖ → ∞ eventually leaves that range. There is no unconditional positive lower signal η on that trajectory in this argument. No convergence of the Schwinger functions, nontrivial interacting continuum construction, reconstruction, Hamiltonian gap or extension to every compact simple group follows from these results.

## 4. Next smallest decisive question

On a calibrated family with mₖ=2^rₖ further microscopic steps to reach the desired physical lag, can the actual signed spatial estimate hold at tₖ=λ/mₖ for one fixed λ>0? The test must survive all sufficiently large volumes at each late cutoff. For any proposed λ, an earlier envelope bounded by B and a later envelope bounded below by η require η(1+λ)² ≤ B. Test that restriction on the same probe and volume sequence before trying to strengthen the contraction. No assertion of a lower bound on λ has been made.
