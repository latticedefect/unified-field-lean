# Independent review of the adjacent-link response

## Geometry and sign

The [physical mean](NextPhysical.lean) is a quotient of Haar integrals against the original weight $\exp(-S_\beta)$ after replacing the link at $(x,\rho)$. The numerator includes the normalized trace $\tau(gV)$. In the action splitting the same positive exterior factor appears in both integrals. The six-term tilt therefore retains the original signed $\beta$. The [typed checks](NextAudit.lean) expand the integral quotient and check positivity of the physical denominator.

In [the response calculation](NextResponse.lean), the variance term uses the *new* weight and the *old* mean. The subtraction with the old weight cancels exactly. This is the point where a signed mean difference enters. The pointwise [secant inequality](NextSecant.lean) requires only the one-sided bound on displacement and a nonnegative increment. [The tilt floor](NextTilt.lean) applies the earlier [arbitrary-direction estimate](../r35-wilson-link-loss-2026-12-13/LossDirection.lean) to the new weight. A positive increment yields a strictly positive mean response. An increment of zero is included in the non-strict inequality.

For each of the three outgoing transverse directions $\sigma$, at the same site, [the staple calculation](NextNeighbor.lean) isolates one forward staple $Ah^{-1}$ when that transverse link is set to $h$. All five remaining terms stay fixed, including at $L=2$. [Reflection](NextReflection.lean) of the varying staple in the hyperplane perpendicular to $V$ induces a Haar-preserving involution on $h$. The sign of the increment is the sign of $\beta\tau(Ah^{-1}V^{-1})$. Reversing the pair if needed justifies [the squared estimate](NextReflected.lean) for both signs.

Set $D=(1+4|\beta|)(4+6|\beta|)(3+12|\beta|)$. By the Haar second moment $1/4$, the squared left hand side averages to $9\beta^2$. The inequality $(u-v)^2\le2(u-c)^2+2(v-c)^2$ and the involution give the factor $4D^2$ in [the Haar lower bound](NextAverage.lean). The involution is used under Haar. [The second link under the Wilson law](NextCompare.lean) incurs a separate factor $\exp(-12|\beta|)$ from the range of its six-staple tilt. This step assumes no independence under the Wilson law.

The [first global comparison](NextGlobal.lean) bounds the squared prediction error of $a(U)\,m_{V(U)}(U)$ against $P(U)$ from below by
$$
\frac{9\beta^2 e^{-12|\beta|}}{4D^2}\,E_\beta[a^2].
$$
Here $m_V$ is the first-link mean. The functions $a,P,V$ must be continuous and unchanged by every update of the chosen transverse link. That hypothesis alone permits $a$ and $V$ to depend on the first link. Moving them through a first-link conditional expectation requires an additional justification.

The ratio theorem concerns the actual normalized update projection $Q_\rho F$. For each exterior, a single $a,V$ must represent $F$ as $a\tau(gV)$ simultaneously for *every* value of the first link $g$ and transverse link $h$. This is stronger than asking for a representation separately for each $h$. No global continuous frame choice is needed. For continuous $F$ with this property and continuous $P$ insensitive to $h$, the lower bound for $E_\beta[(Q_\rho F-P)^2]$ has the same prefactor times $E_\beta[F^2]$. This uses the raw second moment of the unprojected source. The signed theorem keeps all cross terms, including cancellation, by forming the linear combination before squaring and projecting.

The displayed fraction vanishes at zero coupling and tends to zero for large $|\beta|$. The result is a lower bound on the residual against predictors blind to the transverse link. It does not prove a uniform contraction of all projected row observables.

The [orthogonal split](NextSplit.lean) holds for continuous $F,P$ when $P$ is unchanged by updating the *original* link. Projection invariance and the positive one-link normalizer make the conditional cross term zero. To use the transverse lower bound in this equality the predictor must be insensitive to both updates. The two terms are squared errors of successive predictions, so the calculation does not count one error twice.

[The signed total](NextTotal.lean) uses exactly these two predictor invariances. The first-link contribution is at least $3/[(1+6|\beta|)(3+12|\beta|)]$ times the raw second moment of the same signed sum. The transverse contribution gives the additional fraction above. The first coefficient equals one at zero coupling, when the projected homogeneous mean is zero. For nonzero coupling the additional coefficient is strictly positive. No estimate here extends this sum to a sequence of arbitrary further projections.

## Independent paper check

[CURVATURE.md](CURVATURE.md), SHA-256 `2d606194ff26689afd89f9d5c5881486deea4f7e00ac263157d3178e58a98e9e`, was checked on paper only. The spherical divergence identity gives $2XA'=X+4A-A^2$. Expansion through $X^2$ gives $A=4+X/6-X^2/288+O(X^3)$, so $-A''(0)=1/144$. With $p=A'$ and $w=-A''$, the identity $Xw'=p^2-Aw$ gives the stated lower bound by the integrating factor $X^M$. On the unit three-sphere the trace-free tensor in the note has divergence $-10z\nabla z/3$. Taking its divergence again with the weight gives the three displayed terms, bounded in absolute value by $10+10K/3+2K^2/3$. The sign needed for the lower bound belongs to the contraction with the Hessian. The double divergence itself can change sign.

The small-$|P|\rho$ branch gives $d/2$ before division by $3+K$. In the other branch $|P|\le1$ implies $|P|\rho^2\ge9d^2/(4b^2)$ and hence the numerator $6Cd^4/b^2$ after the Hessian test. A common constant predictor and fixed direction allow mixing the resulting squared bounds. The bound degenerates at zero coupling and decreases polynomially at large coupling. This review finds no issue in the stated paper estimate. Neither this estimate nor a cutoff-uniform mass gap is certified by the Lean replay.

## Replay

**PASS for the finite signed projection estimates.** A fresh worker verified all 48 cached object hashes before compiling 15 new modules from source. Each of the 15 passed a separate `leanchecker -v` replay. The typed audit passed 24 applications and 61 named axiom checks covering all 56 new public declarations and 5 prerequisites. Only `propext`, `Classical.choice` and `Quot.sound` were permitted. The guard confirmed idle after release. This was an incremental replay. The cold fallback was not run here.

Run from the YM repository root with the pinned local package cache and offline Docker image. Supply your own agent and session, and check the packet manifest first.

~~~bash
packet=scratch/codex/r35-wilson-projected-response-2026-12-13
(cd "$packet" && shasum -a 256 -c SHA256SUMS)
python3 -I -B "$packet/replay.py" --agent codex --session "$SESSION_ID"
~~~

The default recompiles and kernel-replays all [48 pinned prerequisites](prerequisites.sha256) and the [new source modules](next.sha256) in order, then elaborates the audit directly. The option `--cache DIR` verifies exactly 48 [cached objects](objects.sha256) relative to DIR, including the 36 earlier objects and 12 newly verified objects from [the previous review](../r35-wilson-link-loss-2026-12-13/REVIEW.md). No new response module can enter via this cache. Omit the option when these objects are unavailable. The flag `--verify-only` checks source and dependency pins and import order without a reservation.

The checker acquires a single compute reservation and releases it via standard input. Docker receives no credential. It runs in the foreground with networking and image pulls disabled, one CPU and 12 GiB. Lean 4.33.1 uses one thread with warnings as errors, both kinds of automatic implicits disabled, maximum synthesis pending depth 3, 4,000,000 heartbeats and stack setting 400,000. Each compilation and replay has a 300-second timeout. The exact Mathlib revision, image and results are in [the log](replay.txt).

### Source and evidence hashes

| File | SHA-256 |
|---|---|
| [NextSecant.lean](NextSecant.lean) | `cf577458d41d96bc7dc41226af0272141f61d40d90e88cc80dfcc62948eea95b` |
| [NextResponse.lean](NextResponse.lean) | `2fd93a1f44b6d38011458cb08bc70322f67e15e686121f039ef7bf5f68ef997d` |
| [NextTilt.lean](NextTilt.lean) | `2ea167c01780904c559e9423212092db372d773d24364ce4e794441a48f8a466` |
| [NextWilson.lean](NextWilson.lean) | `8a2f6fdfd8d28590a0cfce5ec3c782516fb2fd790962e459908c53beba42ee02` |
| [NextPhysical.lean](NextPhysical.lean) | `c2b78aa2e41f40fc7cfae72c070bd75055bd3dd9ca0f21cbdc3ba021f2244a59` |
| [NextCompare.lean](NextCompare.lean) | `2cff10d2f5f782dcbd6c783e861fdcbc7c51750c19b49cb3ec80646066472cfb` |
| [NextReflection.lean](NextReflection.lean) | `aae2c97266ae52b31774464ba3ca85e3984ffc14576f0a736554a7a7e212aff3` |
| [NextReflected.lean](NextReflected.lean) | `97bfb4cd1ed465da7d3df21d4170f93ebe8b4b52a8fb3e3aee48aa85c006e41c` |
| [NextNeighbor.lean](NextNeighbor.lean) | `1af4f85f973cbd4466660a33defad80d99063c752fd93bfefab7b9d94e0c7042` |
| [NextAdjacent.lean](NextAdjacent.lean) | `24971507aabb2a23892361d5dc55ccb508fe638eb435586e372a515740c2822d` |
| [NextAverage.lean](NextAverage.lean) | `6bb742e5325b28093d0e2b62d9fa05a3ac300cf8b7f7282187edd51257139a0b` |
| [NextCollar.lean](NextCollar.lean) | `b74aeb512d111f5371f766fd20e9570d6a0c26476a48d51944807d4c55d5d560` |
| [NextGlobal.lean](NextGlobal.lean) | `ba7851863702afbe6895cceaf7712173ae9599ed286461a66f680401340479dc` |
| [NextSplit.lean](NextSplit.lean) | `434cb0adf072db69f4fde43215636f6c15c37f09de7954d4f39bb7836aa69bfe` |
| [NextTotal.lean](NextTotal.lean) | `b804b4277c85195a5ff7825b65c10f8ad3c0245e9527053682264f399018c9fd` |
| [NextAudit.lean](NextAudit.lean) | `3333695c54b6470aaf0520533b9a76b4b9d154776b20d89b7d29cd82d29b5751` |
| [replay.py](replay.py) | `e5982939406c6fd9e67ce81b9d63f2de4cfee699b7841d3a9f3a1d0f6a911165` |
| [prerequisites.sha256](prerequisites.sha256) | `612a878aab7f9d65d4437abcba1360117cd189fb07b06507c9dd13270806d461` |
| [objects.sha256](objects.sha256) | `9beca2b30705b5c7d97d6076a1d0a4cbc15da3e47a616fb4fa1efefd639281bb` |
| [next.sha256](next.sha256) | `f0b15911fd313be8891bb671401b71bda43cf9ae0ee3542fa5ba6e5dd7d281f1` |
| [replay.txt](replay.txt) | `6852bfce0b38494892c1ebca21e6a2b656797a2e1534a09f605c1eeeeb4df459` |
