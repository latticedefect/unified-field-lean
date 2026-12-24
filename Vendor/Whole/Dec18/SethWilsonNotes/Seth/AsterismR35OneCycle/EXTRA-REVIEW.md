# Independent review of the six face and one-link extensions

**PASS for the mixed single face and the conditional operator transfer.** I am a separate Codex reviewer and wrote none of the six proofs. This review extends the [original packet review](REVIEW.md) at `7c693311aaeaf301abc4ebb0f406fc7cb4e6f30c`.

For $L\ge2$, $\beta>0$, any site and distinct directions, let $P$ be the canonical SU(2) plaquette holonomy. Write $Z_{\rm face}(t)=\int_{SU(2)}\exp(t\,\mathrm{Re}\,\mathrm{Tr}(V)/2)\,dV$ and $D(P)=\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(P)/2)/Z_{\rm face}(\beta)$. At both $p=3$ and $p=4$, [LocalRemOff](LocalRemOff.lean) and [FaceRemOff](FaceRemOff.lean) give

$$
\mathbb E_{\beta,L}\,|D(P)-1|^p \le
\frac{\exp(6\beta)}{Z_{\rm face}(6\beta)}\,
\mathrm{wilsonLp1c}(\beta,p)^p.
$$

The bound is independent of the period at fixed coupling. The single-face Haar normalization inside the observable remains distinct from the Wilson lattice normalization.

## L1. Logic

[LocalTransfer](LocalTransfer.lean) uses the [six-staple decomposition](../../../lean/src/YMCentre/StrongCoupling/FourDStapleCollapse.lean#L194-L215). For each fixed background, the updated density is a positive constant times $\exp(\beta r\,\mathrm{Re}\,\mathrm{Tr}(gV)/2)$ with $0\le r\le6$. Integrating the same link gives the same constant times $Z_{\rm face}(\beta r)$. Comparing the two exponential integrands gives monotonicity of $e^t/Z_{\rm face}(t)$, including $r=0$. This proves the pointwise local comparison for $\beta\ge0$.

`wilson_link_upper` requires a continuous nonnegative observable with a Haar refill bound for **every** background. The proof integrates the numerator minus a multiple of the original Gibbs weight, justifies both integrals by compactness and divides by the positive full partition function. [LocalFace](LocalFace.lean) supplies the refill bound by right invariance and the untruncated one-group estimate. The auxiliary `link_moment_pow_le` is only an algebraic implication on real integral values. Actual applications have integrability. In particular, `wilson_face_integrable` and `Face.wilson_mixed_integrable` cover the full Gibbs numerator for every nonnegative exponent.

## L2. Exact object and scope

[FaceErasures](FaceErasures.lean) integrates the two base links separately against probability Haar. They enter the holonomy as the first factor and the inverse last factor. Each erasure and both iterations on the normalized density give one. Thus the signed mixed component equals $D(P)-1$ before taking absolute value. These are Haar erasures. The final expectation uses the original interacting Wilson law.

For the individual modes, the three erased readings retain only the vacuum. The raw zero-spin tuple is $(1,1,1,1)$. Applying the source clamps gives $q_0=0$ and only cell four can contribute for the other tags. All four weighted series converge. The weights agree with the exponential ones at twice-spins $0,1,2$ and switch to $(n+4)^2(n+1)(n+2)$ at twice-spin $n+3$. The exact argument $q_g^o-q_0^o$ in `remOff` therefore equals the complete low-plus-polynomial budget here. This test has **zero** off-corner spin-zero cost. It gives no concrete example of a nonzero cost being subtracted. The earlier Hölder version `wilson_cubic_remOff` still carries its explicit volume-dependent partition ratio.

[LocalOperator](LocalOperator.lean) handles a distinct theorem. The operator norm must be continuous. Every background must supply two one-cycle inputs, an almost-everywhere split on its refilled link, and the same upper bound $B$ on the unrooted budget. A volume-independent operator estimate needs a common $B$ across volumes. The face estimate supplies no such general decomposition or graph identification.

## L3. Controls

The period and direction restrictions exclude coincident-link configurations. Six incident plaquettes and SU(2) quaternion linearity enter the local proof. The comparison principle also applies whenever a control admits a bounded local conditional density. Neither this local estimate nor the erasure identity separates gapless controls through decay. No persistence, twist or point-Hessian input occurs. The dependence on $\beta$, multi-face correlations and the target graph remain outside the bound. No canonical status advances.

## Verification

The independent [incremental replay](replay-extra.txt) exited 0 on 2026-12-13 and released the slot. It used the pinned offline image, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. I captured the 68 prerequisite objects directly from the [cold base run](replay.txt), checked the corresponding source hashes and froze an object manifest with SHA-256 `07ac1daabd17c7560371903c50b820d10b64120ed81e2434ae2351f79501f298`. A separate worker verified the entire snapshot and rechecked all source pins before building the [three additional canonical dependencies](EXTRA.sha256) and all six new modules from source with warnings as errors and the unchanged YM limits.

Each new proof module passed `leanchecker -v`. [ExtraAudit.lean](ExtraAudit.lean) checked seven typed applications and the transitive axioms of all 30 public declarations. Every report listed exactly `propext`, `Classical.choice` and `Quot.sound`. The new sources contain no admissions, custom axioms, native shortcuts or raised limits.

Run `bash replay-extra.sh` from the packet for a full cold build of both layers. The [script](replay-extra.sh) pins the reviewed sources and defaults to recompiling the prerequisites. The recorded incremental run supplied `R35_CACHE` pointing to the temporary verified snapshot. No compiled objects are distributed.
