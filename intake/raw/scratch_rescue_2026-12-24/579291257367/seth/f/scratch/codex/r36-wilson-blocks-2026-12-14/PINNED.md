# A spatial boundary test for the SU(2) Wilson measure

Private local draft at the November Yang–Mills checkout 4b716a3c. This continues the [dyadic estimate](DYADIC.md). Theorem names are in R35.Block.

## 1. What was proved

For a periodic lattice of side nh ≠ 0, stride h ≥ 2, any real β, any coordinate direction d and any c ≥ 0, [pinned_iff](FPMain.lean#L84) proves that PinnedTest and the original InterfaceTest are equivalent with **the same c**. This includes the seam. For two masks A and B of width 2h−1, put S = A ∪ B. A facing link on the first side is in B outside A and shares a plaquette with A. Interchange the masks on the other side. The exterior collar consists of the exterior links that share a plaquette with S.

At each fixed collar x let Eₓ denote the normalized conditional Wilson expectation integrating **every** link in S. The [test](FPMain.lean#L21) asks for the following inequality for every pair U,V of real continuous functions supported on the spatial facing links with EₓU = EₓV = 0. U is invariant under gauge transformations fixing every link outside B, and V under the corresponding transformations for A.

    2 Eₓ(UV) ≤ c [Eₓ(U²) + Eₓ(V²)].

**Proof.** Given a test pair centered at a single x, subtract each conditional mean over S to center it for every exterior, without changing its values at x. Multiply both centered functions by the same continuous exterior weight J. The full correlation bound implies the integral of J²D is nonpositive, where D is the unnormalized signed difference between the two sides. If D is positive anywhere, J = max(D,0) produces a continuous nonnegative integrand positive there. Haar measure has full support, a contradiction. See [local_le](FPDetect.lean#L23), [deficit_integral](FPQuadratic.lean#L31) and [frozen_necessary](FPFiber.lean#L64). Thus a single violating assignment suffices to rule out this bound at the specified parameters.

For the converse, the two conditional averages needed in the [projection argument](FPFixed.lean#L80) inherit the indicated gauge symmetries. After the exterior is fixed, a temporal link of the internal rim starts in B outside A and ends in A. Its endpoint is still inside B because otherwise 2h−1 would be divisible by h. At every such endpoint z choose g(z) = Y(z−e_d,d)⁻¹ X(z−e_d,d), with identity elsewhere. On these links X transforms to Y. Spatial rim links and the entire exterior of B remain fixed. Thus two fields agreeing on the spatial rim give the same observable value. See [time_cross](FPLocal.lean#L126), [hits_next](FPLocal.lean#L172) and [spatial_support](FPLocal.lean#L226). The proof treats the second side with the masks exchanged.

Plaquettes wholly outside S cancel in the normalized conditional means. [collar_deficit](FPLocal.lean#L298) factors the signed difference as the normalized collar difference times the strictly positive conditional mass. Integrate back and rescale the two test functions by the opposite norms to recover the original constant. Separately [odd_cancel](FPLocal.lean#L50) gives zero cross integral at every exterior when one input changes sign under a gauge transformation supported inside B and the other depends only on links outside B.

### Verification

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The [audit](FPAudit.lean#L63) exercises the periodic seam, a conditional implication from 8/17 to 3/4, and the iterated limit. Two independent source reviews covered localization and the gauge/limit argument. [Source manifest](pinned-modules.sha256) SHA-256 99bebc832df67deb8f3685e61ce1f80453e076deff013bed137452ead1273d32. [Local replay](pin-replay.txt) passed all nine modules with 55 axiom reports and three typed examples. No axiom outside propext, Classical.choice and Quot.sound occurred.

Public ASTERISM record checked:36e838c9fa404fcccc4cb673188afa4243f9409f45d2c78dce233afa2837fa01, [MeasureTheory.integral_pos_of_integrable_nonneg_nonzero](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean). For a measure positive on nonempty open sets, a continuous integrable nonnegative real function nonzero at one point has positive integral. Its record is marked local with Lean 4.34.1 and propext, Classical.choice, Quot.sound. The [application](FPDetect.lean#L13) was checked against the project's own pin.

## 2. Which obligation this removes

The proof eliminates the need to control arbitrary dependence on far exterior fields or temporal-link arguments of the test functions. Gauge symmetry is proved for the necessary projection witnesses. Neither the Hamiltonian nor the Wilson action has been truncated. There is no loss in c.

## 3. What remains unproved

[pinned_stride](FPMain.lean#L100) still assumes one δ > 0 such that at every sufficiently fine cutoff k, in every sufficiently large compatible volume v ≥ v₀(k), the new spatial test holds at cₖ = 1/[2(1+δ/4^rₖ)]. With Hₖ ≥ 2 and Wₖ = 2^rₖ Hₖ → ∞, it would imply

    limsupₖ limsupᵥ ‖rowTransfer(bₖ, 0, 4Wₖ)‖ ≤ 1 − δ/[2(1+δ)] < 1

for Lₖᵥ = (v+8)Wₖ and spacing aₖ = τ/(4Wₖ). The collar grows in transverse extent. No uniform numerical estimate, calibrated trajectory, continuum construction, long-time gap or general-group extension follows unconditionally.

## 4. Next decisive question

Can a gauge-invariant spatial observable retain more than half its normalized correlation on a particular collar? Start with the periodic stride-two case and a centered spatial plaquette pair. For each proposed fixed margin, failures at arbitrarily fine cutoffs and arbitrarily large volumes there would rule out that stride schedule. A single finite-volume failure alone does not settle the limiting claim. Passing a plaquette test alone cannot certify the full supremum.
