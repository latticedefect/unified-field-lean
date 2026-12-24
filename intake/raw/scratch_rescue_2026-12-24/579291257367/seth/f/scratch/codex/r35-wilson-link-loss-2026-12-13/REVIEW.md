# Independent review of the one-link Wilson loss

## 1. Scope and statement

At a fixed link on a periodic four-dimensional SU(2) lattice, $L\ge2$, write $\kappa=6|\beta|$. The update variable is $g\in SU(2)$ under Haar probability. Its actual weight is
$$
w(g)=\exp[-S_\beta(U^{x,\rho\leftarrow g})].
$$
The [normalized theorem](LossNormalized.lean) has a strictly positive denominator. For any real amplitude $a$, any direction $V\in SU(2)$ and any fixed real prediction $c$, let $T(g)=a\operatorname{ReTr}(gV)/2$. The two lower bounds for $E_w[(T-c)^2]$ are
$$
\frac{3a^2}{(4+\kappa)(3+2\kappa)},\qquad
\frac{3E_w[T^2]}{(1+\kappa)(3+2\kappa)} .
$$
The [full Wilson theorem](LossWilson.lean) compares continuous real observables under the normalized law of the complete configuration. The source must have the displayed homogeneous form under every update of the same link. The amplitude and direction may vary with the exterior. Their existence for each configuration suffices. The continuous predictor must be invariant under every update of that link. Its dependence on the other links can be arbitrary.

The [signed theorem](LossSigned.lean) keeps the sum inside the squares. It permits signed real coefficients and cancellation. A centered prediction error can be evaluated by absorbing the constant into the predictor. The relative lower bound uses the raw second moment of the homogeneous source. Allowing an arbitrary additive exterior term in that source could make it perfectly predictable. No theorem in this packet treats arbitrary square-integrable sources or supplies a cutoff-uniform transfer rate.

## 2. Proof and controls

The [radial integral](LossBase.lean) uses the native Wilson weight without normalizing it. The [integration by parts](LossWeyl.lean) takes place in the Weyl angle, where the boundary term has a factor $\sin^3\theta$. In [the axial estimate](LossAxial.lean), subtracting the score at the actual tilted mean cancels its constant part exactly. The upper bound uses the absolute value of the tilt. It assumes no reflection symmetry about the mean.

The [conjugation average](LossFrame.lean) uses the first and second Haar junction moments. Its transverse factor is $(1-\tau(V)^2)/3$. The [scalar comparison](LossCombine.lean) and [direction estimate](LossDirection.lean) retain both the axial and transverse contributions and the nonnegative squared displacement. At zero coupling, the typed unit test reduces to the lower bound $1/4$, the Haar second moment. Zero amplitude is allowed.

The [link substitution](LossLink.lean) uses right Haar invariance and the exact [six-staple collapse](../../../lean/src/YMCentre/StrongCoupling/FourDStapleCollapse.lean#L193). The tilt is $\beta r$, $0\le r\le6$. Only the constants in the estimates use $|\beta|$. The action itself keeps the original signed coupling. The [ordered-pair identity](LossGeometry.lean) gives $r^2=36-D$, counting the diagonal and both orders in $D$. The local estimate also covers $r=0$ without dividing by the radius. The full expectation comparison reinserts the link using the product Haar identity and the strictly positive partition function. It does not assume independent links under the Wilson law.

The axiom audit and [typed applications](LossAudit.lean) check the endpoints against the explicit update, all directions, both signs, the original Wilson normalization, the lower boundary $L=2$ for incidence, and the local radius specialization. The link-conditional bounds do not imply an estimate on the variance of an arbitrary row mark after projection. The constants allow the retained fraction to tend to one at weak coupling. This calculation alone would give no distinction between a uniform physical gap and a massless abelian control.

## 3. Independent replay

**PASS for the stated finite-link estimates.** The [independent log](replay.txt) records a fresh reservation and isolated worker after the development worker exited. All 36 cached prerequisites were hashed again, including inside the container. The remaining canonical module, `YMCentre.Toy2D.NeutralMultiplicity`, and all 11 new modules compiled from pinned source. Each of those 12 modules passed its own `leanchecker -v` replay. The typed audit passed 20 applications and 40 named axiom checks, comprising all 32 new public declarations, six in NeutralMultiplicity and two canonical geometry results. The shared guard reported idle after release. This run used the incremental path. A full cold replay was not run here.

Run from the YM repository root with a populated, matching local Lean package cache and the pinned local Docker image. Supply your own agent and session. Check the adjacent packet manifest first.

~~~bash
packet=scratch/codex/r35-wilson-link-loss-2026-12-13
(cd "$packet" && shasum -a 256 -c SHA256SUMS)
python3 -I -B "$packet/replay.py" --agent codex --session "$SESSION_ID"
~~~

The default path compiles and kernel-replays all 37 [canonical dependencies](canonical.sha256) in order and every [new source module](loss.sha256). The typed audit is then elaborated directly. The optional argument `--cache DIR` uses exactly 36 [digest-pinned prerequisite objects](objects.sha256) relative to DIR. These come from the verified prerequisite snapshot in [the previous cube replay](../r35-wilson-cube-2026-12-13/REVIEW.md), restricted to this import closure. Neither NeutralMultiplicity nor any new object can enter through this cache. Omit this argument if the exact objects are unavailable. `--verify-only` checks paths, pins and module order without acquiring a reservation.

The replay acquires and releases its own guarded reservation. The token remains in memory, is never sent to Docker, and uses the guard's standard-input release. The foreground container has no network, no image pulls, one CPU and 12 GiB of memory. Lean uses a single thread, warning-as-error, automatic and relaxed automatic implicits disabled, maximum pending synthesis depth 3, maximum heartbeats 4,000,000 and stack setting 400,000. Per-module timeouts are 300 seconds. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. No canonical YM source or status is changed by this replay.

### Source and evidence hashes

| File | SHA-256 |
|---|---|
| [LossBase.lean](LossBase.lean) | `14bcb42f2b7febf41a4c8f58850b74604a42a66e00fe875bb58880051bbb583d` |
| [LossCombine.lean](LossCombine.lean) | `22231a97516f57449cda1c55e391f19f289e4324d36c054a3848a37684a3f118` |
| [LossWeyl.lean](LossWeyl.lean) | `d3e88acc400f78af2c7bb6d7905e31abf9b75a429969bc2c7a1ea69a15dcef8e` |
| [LossAxial.lean](LossAxial.lean) | `789256f4bbe5c5dd12ace291e90e8345b6c392caf33bdd8c7e06da1328558320` |
| [LossFrame.lean](LossFrame.lean) | `21d51b818ca95af4428045a4bffa3055cd29c7ea8f4b3292f3b6d52e456752e5` |
| [LossDirection.lean](LossDirection.lean) | `8fee21f9dcede04657fb257d11f4b6aa915d0aed73244e6900663581c28bf2ea` |
| [LossLink.lean](LossLink.lean) | `f0aa757d56b8af391500639ad06531ed1367c5aa92c763682ea769d248f97369` |
| [LossNormalized.lean](LossNormalized.lean) | `809b12ec4aa31ffb2ad153e1e6dc7a8fd5959587a985a3e730bcec81709b34a9` |
| [LossGeometry.lean](LossGeometry.lean) | `ab484fe8f63e37aae5985a32d9ca15ee26321f7756beaa03db260a1c4701f2dd` |
| [LossWilson.lean](LossWilson.lean) | `d77d7a4ef08d7c9d30caffd8c227110c6f373826c36f783de833568af451070a` |
| [LossSigned.lean](LossSigned.lean) | `6fd2392ee4949e37e9863478f59a7528aa7c41335dd4cc136d1fe57f0fb5c9ac` |
| [LossAudit.lean](LossAudit.lean) | `f1e232e2156f5e6f2f5575aa332a2822eb4bbef0c64353775fd60236fa7f7140` |
| [replay.py](replay.py) | `794dfc06b8bd6005ae5900aa644aff02c065d8fdfdef6523b13f830c32454b84` |
| [canonical.sha256](canonical.sha256) | `453dbd831e23e56b6d63a17d59a5c574369ed403a24f2a28c4591d8ece6deb4a` |
| [objects.sha256](objects.sha256) | `d020d3e7dde17762af40c0fc9de69e2d134617f9dce236d04bfc204856e8fe1f` |
| [loss.sha256](loss.sha256) | `f95ab4f30a485c3a9203d6f9a54b921022bb4481583e6dd7dc6c1fddaefd686d` |
| [replay.txt](replay.txt) | `8239f2e77dd10ce9fcbd3d113da013aed4b80a9b0b64e6ea7c1bf64b8b895bf7` |
