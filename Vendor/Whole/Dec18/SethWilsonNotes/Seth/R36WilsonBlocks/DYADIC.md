# From a shrinking interface bound to a fixed physical contraction

Local proof draft in the pinned November Yang–Mills environment. All names below are in `R35.Block`. The [previous checkpoint](RESULT.md) defines the finite-volume Wilson spaces and the two facing supports.

## 1. What Lean proved

For each cutoff k choose a starting stride Hₖ ≥ 2 and a nonnegative integer number rₖ of doublings, with Wₖ = 2^rₖ Hₖ tending to infinity. Set Lₖᵥ = (v+8)Wₖ, aₖ = τ/(4Wₖ) with τ positive, and βₖ = b(k). The gauge group is SU(2). The bound in [flexible_stride](BCPhysical.lean#L174) is conditional on one positive δ and the following precise estimate. For every sufficiently large k and for all v ≥ v₀(k), the actual Wilson interface test holds on the fine cycle with 2^rₖ(v+8) blocks at stride Hₖ and coefficient

    cₖ = 1/[2(1+δ/4^rₖ)] = 1/2 − δ/[2(4^rₖ + δ)].

Each pair of real continuous interface functions includes its entire common exterior. Both functions are orthogonal in Wilson expectation to all continuous functions of that exterior. The test is their upper correlation bound cₖ. See [RimTest](BCInterface.lean#L22) and [InterfaceTest](BCInterface.lean#L124). Under this hypothesis the result is

    limsupₖ limsupᵥ ‖rowTransfer(βₖ, 0, 4Wₖ)‖ ≤ 1 − δ/[2(1+δ)] < 1.

The proof also gives exact physical separation aₖ·4Wₖ = τ, refinement aₖ → 0 and aₖLₖᵥ → ∞ as v → ∞ for each fixed k. The [three-layer case](BCPhysical.lean#L145) takes Hₖ = 2 and rₖ = k. Here the required deficit has order 4⁻ᵏ. The δ = 1 example at k = 2 uses a threshold 8/17 and yields a row bound 3/4. Those numbers illustrate the implication. They are not measurements of the Wilson law.

### Derivation

1. For closed subspaces U,V write Dᵤ for projection onto U⊥. Edge(U,V,c) bounds their cosine after removing the common space. [edge_product](BCProduct.lean#L41) proves ⟨Dᵤx,Dᵥx⟩ ≥ −c ‖Dᵤx‖ ‖Dᵥx‖. Subtract the projection onto the intersection to form y, and write y = p+a = q+b for the two orthogonal splittings. Set P=‖p‖‖q‖ and B=‖a‖‖b‖. Cauchy–Schwarz after removing the component along y gives P(P−B) ≤ ‖y‖²⟨p,q⟩ and B(B−P) ≤ ‖y‖²⟨a,b⟩. Apply the angle bound to the first inequality, then substitute in the second. Zero factors are handled separately.
2. For three consecutive subspaces X,Y,Z put T=Dₓ+Dᵧ+D𝓏. The far pair has nonnegative loss pairing. With a,b,z the three loss norms, completing squares in a²+b²+z²−2cab−2cbz gives ‖Tx‖² ≥ (1−c²/(1−c²))z². For u in X∩Y orthogonal to the triple, ⟨u,Tx⟩=⟨D𝓏u,D𝓏x⟩. A vector orthogonal to the range has zero energy in all three losses. Consequently u belongs to the closure of the range. Extending the square bound by continuity gives [edge_attach](BCTriple.lean#L64) with new coefficient d = √(c²/(1−c²)).
3. For five consecutive spaces A,B,C,D,E, combine the first pair into A∩B and the last into E∩D. Both have angle bound d against C. The outer pairs commute across the separation. Applying the three-space estimate from each end gives coefficient e = √(d²/(1−d²)) on each side. Projecting through the opposite outer space multiplies these two bounds. Thus [edge_five](BCJoin.lean#L54) gives the update c′=e²=c²/(1−2c²) on A∩B∩C and C∩D∩E. All four adjacent angles and all six separated pairs enter the proof.
4. Write c=1/[2(1+s)]. The exact output of the bound is 1/[2(1+4s+2s²)]. [The scalar argument](BCFlow.lean#L26) keeps at least 4s in the denominator parameter. Iterating from s=δ/4^r therefore reaches at least δ. At c=1/2 this update has no gain.
5. [Strip.squeeze_step](BCNesting.lean#L24) verifies periodicity and all new separated pairs. [slab_sub](BCLift.lean#L30) proves inclusion of the doubled Wilson exterior in the triple intersection. The proof needs only this direction. Every vector in all the new spaces belongs to all the old spaces, preserving vacuum orthogonality. [family_norm](BCRows.lean#L53) applies the signed comparison directly to the actual centered row transfer operator. The resulting row bound is 1/2 + 1/[2(1+δ)]. [The final proof](BCPhysical.lean#L104) takes the specified limsups in order.

### Verification

[Lean audit](BCStepAudit.lean) includes the fixed point, a strictly improving example, a finite centered row application, and both volume-first conclusions. [Local replay](step-replay.txt) uses the [source manifest](step-modules.sha256), the previously replayed 24 objects and 151 pinned project prerequisites. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Independent source review covered the signed estimate, update, periodic seam, inclusion, vacuum propagation and both volume-limit statements.

ASTERISM's [double orthogonal complement result](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/InnerProductSpace/Projection/Submodule.lean) has ID `checked:041c4de4c459f2790cde38a7d1045f4f82a2c3fc45f588fe6d3e913cb71c918a`. For a submodule of a complete inner product space over an RCLike field, the double orthogonal complement is the closure. ASTERISM gives local verification on Lean 4.34.1 with propext, Classical.choice and Quot.sound. [The project proof](BCTriple.lean#L42) uses its own pinned version.

## 2. What this removes

This route does not require postulating a fixed margin at each starting scale or a separate estimate for every doubled block. A specified shrinking margin on the starting interfaces suffices. This is a sufficient implication, not a proof of a numerical Wilson estimate or of necessity.

## 3. What remains unproved

The initial interface test on the calibrated physical coupling trajectory is open. So are the continuum construction, nontriviality, reconstruction, the long-time Hamiltonian gap and extension to all compact simple gauge groups. The result concerns compatible periodic volumes and an iterated limsup. It does not establish existence of a continuum transfer semigroup.

## 4. Next decisive question

For the true Wilson conditional law at starting stride Hₖ, can the worst centered interface correlation be bounded by 1/2 − δ/[2(4^rₖ+δ)] uniformly in sufficiently large compatible volumes? A test on rare common-exterior data could disprove this particular choice of Hₖ. Failure of this sufficient condition would leave open the full signed estimate, which retains positive separated terms.
