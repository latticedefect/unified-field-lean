# Independent review of the centered Wilson row estimates

**PASS for the finite periodic theorems, the loss identities and the conditional physical-stride implication.** The strict constant uniform through volume growth and refinement is open. The necessary overlap inequality constrains one sufficient test. It gives no lower bound on the true row norm. No canonical obligation changes.

## L1. Logic and quantifiers

I checked [constant removal](CenterVacuum.lean), [restriction to the mean-zero space](CenterRows.lean) and the [norm criterion](CenterCriterion.lean) against the [earlier transfer](../r35-wilson-transfer-2026-12-13/SpokeBoundary.lean). The constant probe gives the same unit vector on both rows. Subtracting its rank-one contribution kills that mode and preserves the norm of the restriction. Both directions of `row_criterion` hold for $c\ge0$. Linearity of the probe map identifies its range closure with the row space. [Density in both arguments](CenterDense.lean) and contractivity of mean subtraction handle zero norms without dividing by a variance.

The [signed identity](CutCovariance.lean) is exact. Each swap preserves product Haar and reverses the source difference while fixing the target difference. Pairwise disjoint crossing face sets make earlier contrasts invariant under the next swap. This justifies iteration of [odd suppression](CutOdd.lean) on the same pair of configurations even though link sets overlap. The sign in [field_boundary](CutBoundary.lean) corresponds to exchanged minus original pair action divided by two.

Let $W$ be the signed product, $f=W(F(U)-F(V))$ and $R(U)=E_V f(U,V)$. Whole-copy exchange makes $f$ antisymmetric. Both `average` and `triple` contain a half. The [projection](CenterProjection.lean) removes $R(U)-R(V)$ and the [cycle identity](CenterCycle.lean) charges the residual one sixth of the ordinary squared three-copy cycle moment. [predictor_square](CenterSigned.lean) gives $S(F)=E[R^2]$ exactly. [Reapplying the swaps](CutSign.lean) yields $E[RF]=E[f^2]/2$. Hence the sufficient score test forces $E[f^2]/2\le c E[F^2]$ for centered $F$. With oscillation at most $D$, [necessary_overlap](CenterOverlap.lean) gives

$$
2(1-c)E[F^2]\le D^2\sum_i H_i .
$$

The [affinities](CutAffinity.lean) use normalized pair densities. For arbitrary cuts $E[(1-W)^2]\le2\sum_i H_i$. Disjoint boundaries give $E[W]=E[W^2]$ and remove the factor two. No limit for these affinities is supplied.

[physical_stride](CenterScale.lean) requires one $0\le c<1$ for every centered continuous source, eventually in $k$ and then eventually in $v$ with threshold depending on $k$. Positive volumes must diverge in $v$ for each $k$. Once $2p_k<L_{k,v}$ the shortest arc equals $p_k$. The hypothesis $a_k p_k\to\tau>0$ realizes the desired distance. The conclusion bounds the iterated limsup with volume first. Neither $a_k\to0$ nor compatibility with a chosen Gibbs state follows from these hypotheses.

## L2. Measures, rows and support

The [canonical integrals](../../../lean/src/Statements.lean#L230-L290) use $SU(2)$ link variables, the full periodic action and its positive partition function. Continuity on compact configuration spaces supplies the integrability needed for the Haar swaps, signed subtractions, Fubini and the cycle argument. No step divides by an unverified normalization. The real row spaces are closed spans of [reoriented spatial probes](../r35-wilson-transfer-2026-12-13/SpokeAxis.lean) times the square root of the normalized density in configuration Haar $L^2$. Input time is $t$, output time is $s$. The test calls $F$ at $s$ the source. The criterion allows any time axis. The explicit cuts use axis zero.

A [slab](CutLayer.lean) includes temporal links based inside it. For each $i<n$ the two crossing levels are $i$ and $L-i-1$ relative to $s$. [slab_card_eq](CutSlab.lean) counts two arcs, three spatial directions and $L^3$ spatial bases, including 48 faces for the two-site period. The pair contribution lies in $[0,4]$, yielding a field bound $2|\beta|$ per face. Thus [row_finite](CenterFinite.lean) bounds the centered norm by $C_L=\tanh(12|\beta|L^3)^n$ for the shorter lag $n$ and every real $\beta$. Distinct times give strictness. The centered operator vanishes then at $\beta=0$. Coincident times give the empty product one, including $L=1$.

For [collars](CutCollar.lean), a face meeting one collar lies inside every larger collar. Periodic boxes can overlap. [Counts](CutVolume.lean) are upper bounds of $6m$ initially and $24m(2r+1)^4$ thereafter. [patch_entry](CutPlaquette.lean) permits an arbitrary opposite spatial row probe. The first factor $\tanh(12|\beta|m)$ applies at positive separation. For $0<a<b$ the gauge-invariant spatial face reads $1-\operatorname{Re}\operatorname{tr}(U_{ab})/2$ with at most four links, yielding $\tanh(48|\beta|)$. This estimate has fixed support and coupling.

## L3. Stress tests and remaining work

The [deficit estimate](CenterCap.lean) forces $C_L\to1$ whenever $|\beta|L^2\to\infty$, including the longest admissible lags. This rules out certifying a common strict constant from that cap alone. Local entries also leave arbitrary growing supports uncontrolled. The bounded-action exchange argument is compatible with a massless compact $U(1)$ regime. A crossover or gap conclusion from it would fail the photon test. No Hessian lower bound, stiffness assumption, persistence, modification of the torus, numerical calibration or enclosure is used.

A narrower remaining estimate is the part of $R$ visible against centered probes at $t$. [predictor_identity](CenterSigned.lean) tests just that pairing, while `SourceTest` prices the full squared norm. No uniform bound on the visible part is proved. The [physical-stride proposal](../j90-wilson-two-row-word-gap-2026-12-04/NOTE.md) also needs matching cutoff states and the passage to reflected words. The finite circle estimates supply no semigroup law, reflection-positive quotient identification, [OS time shift](../../../lean/src/Statements.lean#L759-L776) or [scheduled connected decay](../../../lean/src/YMCentre/OSGapSchedule.lean#L49-L57).

## Verification

The base is `9d451bf6ddb68f0111616f21b6d691c01cd2bcf1`. Run `bash replay.sh` from this directory in the November checkout for a cold build with the pinned local packages and Docker image. I verified source digests and topological import order for all 248 project modules on that path. The recorded run reused only the [prior 213 prerequisites](../r35-wilson-transfer-2026-12-13/REVIEW.md) via `R35_CACHE` with manifest SHA-256 `25c4a2d378bb4f7f2f07c95418aa21508ffbd6146b27e73528c136d8702a5c1c`. No development object entered the new build.

An initial default-limit check exposed typeclass search failure in `CutExchange.exchange_integral`. The authors removed all 15 elevated search settings and provided four local instance bindings in that proof. I checked the changes. The final sources preserve the default instance size of 128, synthesis pending depth 3 and the project ceiling of 4,000,000 heartbeats. All explicit local heartbeat settings are at most 500,000.

On December 13, 2026 a fresh single-thread offline worker used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 35 modules compiled from source with warnings as errors. The `leanchecker -v` replays covered every module, including 28 private helpers. The audit passed 33 typed applications and 219 named public axiom queries covering 165 theorems, 50 definitions, two abbreviations and two instances. The reports use only `propext`, `Classical.choice` and `Quot.sound`. No admissions, custom axioms or native shortcuts were found. The replay released its compute lease and recorded idle status.

| Checked file | SHA-256 |
|---|---|
| [CenterAudit.lean](CenterAudit.lean) | `ed6f3929a59d2f73a53811bfbb82401c52cb77645da100d19886423affcf660d` |
| [replay.sh](replay.sh) | `72cee1560dd26c239eed50c77d0d0b434c1cfad1ec2262549e1df857c24b7f27` |
| [replay.txt](replay.txt) | `eff4537f1004067505f586628ba582881da45eab6daed62ffd7b9f73dc12e13c` |
