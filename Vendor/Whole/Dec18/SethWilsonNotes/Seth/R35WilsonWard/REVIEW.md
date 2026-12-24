# Independent review of Wilson translations

**PASS for the finite identities and conditional row and scale estimates. The uniform lower bound on gain remains open.**

## L1. Identities and signs

[Detailed balance](WardBalance.lean) needs a continuous forward map preserving integrals of continuous tests and a continuous left inverse. [The Wilson application](WardIdentity.lean) supplies left multiplication by $g$ and $g^{-1}$ with actual product Haar. In the backward term, $U=gV$ transforms the weight to $w(V)r_g(V)$ and reverses the difference. Adding the forward term therefore gives exactly $E[r_g D_g F D_g u]$. There is no extra factor two. Strictly positive continuous exponential weights and the positive partition function justify the divisions. On these compact spaces the continuous integrands are integrable.

[The double identity](WardCross.lean) uses commutation of $g,h$, invariance of the $h$ and $h^{-1}$ rates under $g$, and invariance of the $g$ rate under $h$. It keeps the product of the two mixed differences. [For separated supports](WardSeparated.lean), equal trials produce a square with nonnegative weight. Distinct trials retain the signed product. The full Gram cost includes every ordered pair, including the diagonal and both orders off the diagonal. Entries contributing positive cost reduce the gain.

[For commuting rotations without rate invariance](WardCorrection.lean), the product rule with $D_h=I-T_h$ gives $D_h(ab)=aD_h b+(D_h a)T_h b$. First commuting $D_g$ past $K_h$ differentiates both the forward and inverse rates of $h$. Applying the product rule to $r_gD_g u$ contributes the shifted $T_hD_g u$ in the second term. Both corrections in the [formula](README.md) have a plus sign before their signed factors. Neither gets a sign bound. Noncommuting pairs stay in the original Gram cost.

[The response and cost](WardGram.lean) are $E[FZ]$ and $E[Z^2]$ for $Z=\sum_i K_{g_i}u_i$. Gain is $2E[FZ]-E[Z^2]$, exactly [the decrease](WardResidual.lean) in squared error from zero to $Z$. There is no assumption of nonnegative gain. [The witness](WardWitness.lean) uses [Cauchy–Schwarz on the residual](WardFit.lean) and $E[JZ]=0$. It permits zero second moments and uncentered marks. It does not discard any interactions or divide by a variance.

## L2. Domains and quantifiers

The [rates](WardBase.lean) depend on the full Wilson action increment. The underlying [Wilson expectation](../../../lean/src/Statements.lean#L230-L290) uses every link on a periodic four-dimensional $SU(2)$ lattice of positive side length, at any real coupling. A rotation is a fixed configuration acting by pointwise left multiplication. Its trial may depend continuously on the whole configuration. The [geometry](WardLocal.lean) imposes disjoint supports and no common periodic plaquette to derive the rate invariances. Mere link disjointness does not exclude a shared face, including a winding face at period two. Disjoint supports give commutation without assuming $SU(2)$ commutative.

[CurrentTest](WardRow.lean) uses a finite family chosen separately for each continuous centered source at $s$. Every rotation is the identity on all spatial links of row $t$, protecting all target tests at once. Temporal links there and the rest of the bulk are available. Separation is unnecessary for this criterion because it keeps the full cost. The [centered operator](../r35-centered-wilson-2026-12-13/CenterRows.lean) takes input at $t$ to output at $s$. For $c\ge0$ the [pairing criterion](../r35-centered-wilson-2026-12-13/CenterCriterion.lean) gives its norm bound.

[The physical-stride implication](WardScale.lean) assumes a common $0\le c<1$ eventually in refinement index $k$ and then eventually in volume index $v$ depending on $k$. For each $k$, $N(k,v)$ must tend to infinity. Once $2p_k<N(k,v)$ the periodic lag equals the integer stride. The hypothesis $a_kp_k\to\tau>0$ realizes the distance. Volume limsup is taken first. The theorem supplies no common strict constant, choice of continuum schedule or compatible Gibbs state.

## L3. Falsification and residual claim

The audit specializes the identity to a single spatial link at $L=2$ and $\beta=-1$, and checks zero pairing for the identity rotation. Identity rotations and constant trials give zero current. Empty families produce no gain. Repeated terms contribute to every entry of the full square, so repeated local responses cannot simply be added with the original diagonal costs. Nearly invariant modes and arbitrary growing source supports still require a uniform estimate. Weighted translation and Hilbert orthogonality remain compatible with the compact $U(1)$ photon control. A conclusion about crossover or a gap from these identities alone would fail that control. No stiffness, persistence, altered torus or numerical calibration enters.

The unproved estimate must cover **every centered source** with a family independent of the target probe, paying all signed Gram terms. Periodic pairings have no proved composition law here. Identification with the [OS time shift](../../../lean/src/Statements.lean#L759-L776) and [scheduled decay for reflected products](../../../lean/src/YMCentre/OSGapSchedule.lean#L49-L57) remain open. There is no change to any canonical obligation.


## Verification

The base is `c4391c25633bca22780d4b446612ebe1d218a401`. From the packet directory, `bash replay.sh` defaults to compiling the 263 prerequisite modules followed by the 13 Ward modules. It requires the local YM checkout, prepared Mathlib packages and the pinned Docker image. I checked source hashes and import order for all 276 modules and the audit.

The recorded replay used `R35_CACHE` with the [previously verified prerequisites](../r35-wilson-mixed-loss-2026-12-13/REVIEW.md). The script checked the source bytes and all 263 compiled objects against the pinned manifest with SHA-256 `a4d6f4ddbdbaa575969c53b7b0d497f73a7590ebd7823ef8c59593e13b8b81ed`. The full cold path is available for replication.

A fresh single-thread offline worker used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 13 Ward modules compiled from source with warnings fatal and implicit declaration generation disabled. The ceiling was 4,000,000 heartbeats, pending synthesis depth 3 and default instance size. Source inspection found no admissions, custom axioms, unsafe proof shortcuts or raised limits. Separate `leanchecker -v` runs covered all 13 modules including the two private helpers. The independent audit passed 26 typed applications and `#print axioms` for all 55 named public declarations. The only allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. The lease was released and the idle check passed.

| Checked file | SHA-256 |
|---|---|
| [WardAudit.lean](WardAudit.lean) | `8fad863c68fd7115f013b38689d1e39fd4548064215582a250d2c1f8d00b596e` |
| [replay.sh](replay.sh) | `e69a71d4cf803b7726a9275b0ede71a6c36d1d949a12d0daf4446e36008fa82e` |
| [replay.txt](replay.txt) | `8d602e2c5f0b6b733cb1ece4f37a312c8200e7dc61e9d2aa17db8fb6b2950d1d` |
