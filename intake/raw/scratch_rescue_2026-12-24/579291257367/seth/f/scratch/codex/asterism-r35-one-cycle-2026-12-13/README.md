# R35 one-cycle bounds for Wilson plaquettes

For $p=3,4$, this packet proves the real inequality behind [Experiment 46B’s `lp_1c`][lp] under explicit moment and energy hypotheses. It then proves the [`main_lp + rem_off` bound][off] for a decomposed operator. The graph application concerns one cycle with both sides nonempty and no selected crossing edge.

For **two adjacent SU(2) Wilson plaquettes** sharing a link, the proof identifies a strictly positive spin-zero contribution and cancels it exactly. It bounds the residual under the four-dimensional Wilson law independently of lattice volume at fixed coupling. The estimate retains the entire character series using a polynomial tail weight. Identifying the multi-edge Wilson operator and its graph readings remains open.

## From the one-cycle estimate to the signed remainder

[`R35.oneCycle_le`](OneCycle.lean) proves integrability of $a^p$ and bounds its $L^p$ norm on a probability space. The nonnegative measurable magnitude $a$ must be dominated almost everywhere by three nonnegative pieces. The low and spin-one pieces need [second and fourth moment bounds](MOMENTS.md). The tail needs an integrable $p$-th power and a bound on its squared $L^p$ norm by a convergent [weighted energy](TAIL.md). One budget must cover all three contributions.

[`GraphSpectrum.off_series`](GraphSpectrum.lean) justifies the subtraction from a common nonnegative spectrum. Write $q^o=q_b+q_c+q_d$ after the [source clamps](GraphReadings.lean), $k$ for twice the spin and $s=\tfrac23\log(p-1)$. The spin-zero mass is already in the main block, so `rem_off` passes $v_0=0$ and $v_g=q_g^o-q_0^o$ to `lp_1c`. The resulting radicand before the final clamp is exactly

$$
q_g^o-q_0^o-e^{3s/2}q_{12}^o-e^{4s}q_2^o
= \sum_{k\ge3} e^{s k(k+2)/2}m_k^o \ge 0.
$$

[`operator_mainOff_le`](MainOff.lean) uses two one-cycle inputs on the same space, one for the leading corner and one for the other three positions. It requires a measurable operator norm and an [almost-everywhere split](OffBlock.lean) into four main blocks and three residual blocks with a joint bound on their squared norms. The [previous concavity result](../asterism-r35-concavity-2026-12-13/README.md) controls the varying corner. Minkowski gives $\|\,\|T\|\,\|_{L^p}\le A_p$, where $A_p$ is `g.mainLp p + g.remOff p`.

The [projection construction](BRIDGE.md) uses vacuum-subtracted coefficients $x_k$, orthogonal projections $P,Q$ commuting on every $x_k$, $PQx_0=0$ and finite weighted total energy. Separate upper bounds on the readings do not justify their difference. [`independent_upper_bounds_fail`](GraphReadings.lean) exhibits the failure.

The [matrix construction](JOINT.md) derives both sets of moments from a shared measurable unitary family, [low-spin product identities and orthogonality](SpinMatrix.lean), and two fixed Hilbert-valued coefficient arrays with the projected masses. At dimension $d=k+1$, raw entries use squared coefficient sum $d m_k$ for $k=1,2$. Entries scaled by $\sqrt d$ use $m_k$ for $k\ge3$. Unitarity alone supplies only the pointwise high-spin bound.

For positive $N,L$ and $\beta\ge0$, [SpinWilson](SpinWilson.lean) and [PolyWilson](PolyWilson.lean) give $\mathbb E_\beta\|T\|^p\le A_p^p/Z_{N,L}(\beta)$ under these hypotheses on lattice Haar and the matching operator split. The former uses the exponential energy. The latter recomputes the gross readings with polynomial tail weights. See [the Wilson estimates](WILSON.md) for the cubic and weighted alternatives.

## One face under the finite Wilson law

Fix $\beta>0$, $L\ge2$ and distinct directions at any site. Let $V$ be the [four-link plaquette holonomy][lattice] and set

$$
F=\left|\frac{\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(V)/2)}{Z_\beta}-1\right|.
$$

Here $Z_\beta$ is the [one-group Haar integral][face] of the numerator. The full lattice partition function $Z_{2,L}$ enters separately. Let $B_p$ denote [`wilsonLp1c β p`](PLAQUETTE.md). [`wilson_face_haar_lp1c` and `wilson_face_cubic`](WilsonFace.lean) prove integrability and

$$
\|F\|_{L^p(\mathrm{latticeHaar})}\le B_p,
\qquad
\mathbb E_\beta F^3\le B_4^3\frac{Z_{2,L}(4\beta)^{1/4}}{Z_{2,L}(\beta)}.
$$

[WilsonCharacters](WilsonCharacters.lean) gives the exact low character fourth moments $2,3$. [WilsonPlaquette](WilsonPlaquette.lean) subtracts the unit constant and retains every higher coefficient $a_k=(k+1)\,\mathrm{cHat}(\beta,k)$. For every $s>0$, the [exponential tail energy](COEFFICIENT.md) of $a_k$ diverges. The finite replacement in $B_p$ is $\sum_{n\ge0}(n+4)^2(n+1)(n+2)a_{n+3}^2$. This result leaves open how much extra decay a graph contraction supplies.

## A Wilson estimate independent of lattice volume

For the same $L, x, \mu, \nu, \beta$ write $D=\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(V)/2)/Z_\beta$. Let $P_\rho$ replace just the base link $(x,\rho)$ by an independent Haar link and integrate. Each of $P_\mu D$, $P_\nu D$ and $P_\mu P_\nu D$ equals 1. The [four raw energies](ERASURES.md) now come from the actual face at each spin. The spin-zero row is $(1,1,1,1)$ before subtraction. Its off-corner mass vanishes. [FaceRemOff](FaceRemOff.lean) proves that the resulting polynomial reading $G$ gives $G.\mathrm{remOff}(p)=B_p$.

The [six-plaquette calculation](LOCAL.md) bounds the conditional Wilson density of one link relative to Haar by $C_\beta=\exp(6\beta)/Z_{6\beta}$. Applying [LocalRemOff](LocalRemOff.lean) gives
$$
\mathbb E_{L,\beta}\big|(I-P_\mu)(I-P_\nu)D\big|^p
=\mathbb E_{L,\beta}|D-1|^p
\le C_\beta\,G.\mathrm{remOff}(p)^p,\qquad p\in\{3,4\}.
$$
Here $Z_{6\beta}$ is a single-group integral. This bound holds at fixed coupling for every $L\ge2$. It removes the full lattice partition-function factor. Uniformity as $\beta$ increases remains a separate issue.

[LocalOperator](LocalOperator.lean) also allows the graph readings and amplitudes to depend on the exterior links. For a continuous operator norm, if the two one-cycle inputs and block decomposition hold for every fixed exterior with a common bound $B$ on $(\mathrm{mainLp}+\mathrm{remOff})^p$, then the Wilson moment is at most $C_\beta B$. The actual graph still has to supply these inputs.

## Two neighboring plaquettes and a positive term to subtract

In the [adjacent pair](PAIR.md), let $A=(\mu,\nu)$ and $B=(\rho,\nu)$ at the same site with three distinct directions. The plaquettes share the base $\nu$ link. Let $D_A,D_B$ be their normalized densities and put $M=\int D_B^2\,dH$ under independent Haar links. The [argument using the first nonconstant character](PairNorm.lean) proves $M>1$ when $\beta>0$. The [four energy readings](PairEnergy.lean) for mode $k$ of $D_A$ multiplied by the full $D_B$, in the order total, both links averaged, $\rho$ averaged and $\mu$ averaged, are
$$
(Ma_k^2,\,\mathbf1_{k=0},\,a_k^2,\,M\mathbf1_{k=0}).
$$
Write $V_p=e^{3s/2}a_1^2+e^{4s}a_2^2+\sum_{n\ge0}(n+4)^2(n+1)(n+2)a_{n+3}^2$. The [jointly weighted readings](PairReadings.lean) give
$$
q_0^o=M-1>0,\qquad q_g^o=(M-1)+MV_p,\qquad q_g^o-q_0^o=MV_p.
$$
Averaging the marked link leaves $D_B$. Its excess squared Haar energy above the constant mode is $M-1$, exactly the term removed here. It leaves every positive-spin contribution of the marked face, including its interaction with the neighboring face.

The residual is $R=D_A D_B-P_\mu(D_A D_B)=(D_A-1)D_B$. The [two estimates](PAIRAPP.md) use different integration orders.

* The [mixed estimate](PairApplication.lean) takes the square root of $P_\rho(R^2)$ before applying the Wilson law. It equals $\sqrt M\,|D_A-1|$, with $\mathrm{remOff}=\sqrt M\,B_p$. Its Wilson $p$-th moment is at most $C_\beta\,\mathrm{remOff}^p$.
* The [scalar estimate](PairScalar.lean) keeps both faces under the Wilson law. It gives $\mathbb E_{L,\beta}|R|^p\le C_\beta B_p^p\,\mathbb E_{L,\beta} D_B^p\le C_\beta^2 B_p^p(1+B_p)^p$ by applying the [one-link comparison](PairTransfer.lean) first with an exterior factor and then on the other private link. This requires no independence of the two faces under the Wilson law.

## First graph calculation still needed

Take one [triangular A34 cycle][cycle] with both sides populated. Define the four [raw graph integrals][graph] for the intended Wilson kernels on SU(2) Haar. First prove that replacing the marked edge by the spin-zero kernel gives $e_{34}=1$ by integrating the two remaining tree edges. Then identify all four readings for each tag with squared projection norms of the same coefficients, including their vacuum terms. The matrix identities, weighted summability and operator split must hold for that same construction.

The script uses [heat-kernel coefficients through twice-spin 24][hk] and [finite groups 2T and 2O][groups]. No equality with SU(2) Haar or truncation bound is established here. The other two candidates in the minimum, selected crossing edges, the 74-profile maximum, uniform volume control for the graph and a physical mass gap remain outside these results.

[lp]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1145
[off]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1153-L1182
[cycle]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1327-L1334
[graph]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L796-L872
[hk]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L990
[groups]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1359-L1372
[lattice]: ../../../lean/src/Statements.lean#L257-L290
[face]: ../../../lean/src/YMCentre/Toy2D/HaarJunction.lean#L35-L38

## Verification and scope

This is a reviewed scratch result against the [November Yang–Mills definitions][lattice]. No canonical status has changed.

| Scope | Lean modules | Typed applications | Named axiom checks | Evidence |
|---|---:|---:|---:|---|
| One cycle and full Wilson character tail | 26 | 10 | 251 | [Review](REVIEW.md) · [Tests](Audit.lean) · [Run](replay.txt) |
| Single face and local Wilson comparison | 6 | 7 | 30 | [Review](EXTRA-REVIEW.md) · [Tests](ExtraAudit.lean) · [Run](replay-extra.txt) |
| Adjacent pair with nonzero subtraction | 7 | 12 | 34 | [Review](PAIR-REVIEW.md) · [Tests](PairAudit.lean) · [Run](replay-pair.txt) |

The first run compiled from source. The two follow-up runs verified the source and object hashes of the dependencies they reused. The second run built [three additional canonical sources](EXTRA.sha256). Each new proof module went through kernel replay. The named axiom checks include structure constructors and projections.

The ASTERISM records in this directory document read-only searches, inspected declarations and small proof attempts. ASTERISM's Mathlib snapshot used Lean 4.34.1. The verification target is the project's pinned Lean 4.33.1. To reproduce from this directory with the prepared YM Docker image, local Mathlib packages and an idle project compute slot, run

```sh
shasum -a 256 -c SHA256SUMS
bash replay-pair.sh
```

By default the [combined script](replay-pair.sh) checks the source hashes, builds in an isolated container without network access, runs the Lean kernel checker on each proof module and checks named axiom dependencies. The [single-face script](replay-extra.sh) covers the first two layers. The [original script](replay.sh) and its [manifest](CANON.sha256) cover the first 26 proof modules.
