# Wilson triangles with all crossing choices

**Result.** At $\alpha=41/50$, $0\le\beta\le3/50$, the normalized triangle operators contract by a common factor $2/5$. The [ordered path theorem](CrossFinal.lean) allows a signed sum over crossing choices before taking its norm and integrating against the four-dimensional Wilson law. The proof is uniform in the lattice size. It concerns the local triangle family.

The [previous A34 proof](../asterism-r35-a34-2026-12-13/README.md) treated a neutral five-vertex triangle with no crossing selected. Here we use the same normalized SU(2) Wilson edge density and retain the centered crossing factors before integrating. The new estimate acts directly on the kernel. It does not require the divergent exponential high-spin series.

## Triangle placements

The [placement reduction](CrossPlacement.lean) and [representatives](CrossDispatch.lean) follow the geometry in [Experiment 46B][placements]. A triangle in the octahedral graph takes one vertex from each axis. Its $m=0,1,2,3$ extra vertices are opposite the triangle on distinct axes. Let $j=k_4\in\{0,1,2,3\}$. The triangle placement has profile $(3-m,m,3-j,j)$, index $d=6+m+j$, and exponent $p=3$ at $j=0$ and $p=4$ otherwise. This covers the triangle placements of those profiles. Other induced graphs in the same profile may give different bounds. The placement theorem transports membership and adjacency by an axis permutation and bit flips. The chord and orientation labels are assigned on the canonical representatives. Transporting an independently marked chord or arbitrary tilt through a relabeling is a separate statement.

The [pattern](CrossLabels.lean) uses signed coordinate permutations and the three possible time labels on each extra vertex. Let $C$ be the edges joining incoming to outgoing extras and $B$ the remaining ordinary edges. A selection is any $S\subseteq C$. There are at most two crossing edges and therefore at most four selections. The $m=0$ [branch][dispatch] of the source uses separate triangle moments. The $m=1$ branch uses a neutral edge weight. The two larger cases include the [orientation-dependent weights][labels].

For $G=\mathrm{SU}(2)$ with probability Haar measure, put

$$
D_\beta(g)=\frac{\exp(\beta\,\operatorname{Re}\operatorname{tr}(g)/2)}{Z_\beta},
\qquad
h_{ab}(g,z)=\alpha^{\varepsilon_{ab}}\left[D_\beta(g_a z_{ab}g_b^{-1})-1\right].
$$

Here $Z_\beta$ normalizes the density and $\varepsilon_{ab}\in\{-1,0,1\}$. All [edge factors](CrossFactor.lean) in a term use the same vertex tuple $g$. With arbitrary joint twists $z$ the kernel is

$$
K_S(z)=\int_{G^6}
\prod_{e\in B}(1+h_e)\prod_{e\in S}h_e\,dg
-\mathbf 1_{\{S=\varnothing\}} .
$$

As in the [one-cycle construction][source], an unselected crossing is absent. A selected crossing has just the centered factor. Only the empty selection has a vacuum subtraction. Integrating unused vertex coordinates contributes a factor of one.

At the neutral five-vertex placement the [rooted identities](CrossRoot.lean) recover the previous $F-1$ for $S=\varnothing$. For $S=\{02\}$ the integrand is the previous seven-edge product times $D_\beta(uv^{-1})-1$, where $u,v$ are the two side vertices. [CrossSpecialize](CrossSpecialize.lean) connects the operators on real $L^2$ for Haar boundaries and the assignment `fiveTwists`, with $z_{13}=W$, $z_{03}=I$, $z_{12}=O^{-1}$ and all other twists equal to the identity.

## Why the first two orders disappear

The [finite expansion](CrossExpansion.lean) keeps the labels and signs. After the single vacuum subtraction, each summand is an integral of $\prod_{e\in s} h_e$ for a nonempty edge set $s$ such that $S\subseteq s\subseteq B\cup S$. No term with a required crossing is replaced by a term without that crossing.

If $s$ has a vertex incident to just one edge, integrating that vertex gives zero. Haar translation and inversion leave the integral of $D_\beta$ equal to one, while all other factors are independent of the vertex. Every [one- or two-edge subset](CrossLeaf.lean) of this simple graph has such a vertex.

The [density estimate](CrossEdgeControl.lean) uses the vanishing Haar integral of the half trace and the exponential remainder. For $0\le\beta\le 1$ it gives $|D_\beta-1|\le\beta+\beta^2$. At $\alpha=41/50$ and $0\le\beta\le1/32$ every $|h_e|$ is at most $\delta=1/25$.

Only after the signed integrations, the [cardinality calculation](CrossCubic.lean) bounds the surviving subsets by all subsets of the twelve octahedral edges with three or more elements. Thus for every selection,

$$
|K_S(z)| \le \sum_{r=3}^{12}\binom{12}{r}\delta^r
=(1+\delta)^{12}-1-12\delta-66\delta^2
\le\frac1{40}.
$$

The [three-edge classification](CrossTriples.lean) improves that interval. A three-edge subgraph without a vertex of degree one must be a triangle, and a triangle must choose one of the two vertices on each of the three axes. This leaves at most $2^3=8$ of the $\binom{12}3=220$ triples. For $0\le\beta\le3/50$, put $\delta=7/90$. Now $|h_e|\le(50/41)(\beta+\beta^2)\le\delta$, and the [sharper comparison](CrossQuartic.lean) is

$$
|K_S(z)|\le 8\delta^3+\sum_{r=4}^{12}\binom{12}{r}\delta^r
=(1+\delta)^{12}-1-12\delta-66\delta^2-212\delta^3
\le\frac1{40}.
$$

The degree counts distinct edges. The Wilson exponential and its normalization remain intact.

## Norms and threshold

Let $X,Y$ be compact boundary spaces with Borel probability measures $\mu,\nu$. Use real $L^2$ spaces. For a common continuous assignment $z=Z(U,I,O)$, let $T_{U,S}:L^2(\nu)\to L^2(\mu)$ act by integration in $O$ with kernel $K_S(z)$. The [operator bound](CrossAction.lean) uses the same kernel at every input, including unequal boundary spaces. The [normalized response](CrossProbe.lean) starts with

$$
R_p(U)^p=\sum_{S\subseteq C}
\left(2^{-|S|/2}\|T_{U,S}\|_{\rm op}\right)^p .
$$

Since each norm is at most $1/40$, the four possible selections give $R_p\le 4^{1/p}/40\le 1/25$ simultaneously for $p=3,4$. The six internal vertex integrations are product Haar integrations. The outer expectation uses the actual four-dimensional Wilson action and partition function. The same bound holds for $(\mathbb E_{\beta,L}R_p^p)^{1/p}$, with integrability of the Wilson numerator. In particular the [plaquette probes](CrossWilson.lean) use the same lattice configuration on all edges. The plaquettes can coincide or share links, and the left and right boundary multipliers may depend jointly on $I,O$.

The [source threshold][dst] at the exact rational parameter $39/500$ is

$$
D_{\rm ST}(d)=\sqrt{\frac{d(d+1)}6}\,\frac{39}{500}
\left(\frac{461}{500}\right)^{17-d/2}.
$$

[CrossThreshold](CrossThreshold.lean) proves $D_{\rm ST}(d)\ge 1/16$ for $d\ge6$. The [profile aggregation](CrossMeans.lean) keeps all 384 signed permutations with their multiplicities and the source floor of $10^{-30}$ before maximization over time labels for $m\ge2$. For $m<2$ it uses a single neutral pattern. Repeated labels can be grouped with multiplicities when the response depends only on the grouping key. The full formula also allows probes that distinguish draws and even unused time labels. This first [profile estimate](CrossContraction.lean) gives a ratio of at most $(1/25)/(1/16)=16/25$ before using the disjointness below.

## One bound shared by every crossing

There is a stronger estimate. Each nonempty subset $s$ of the induced edges occurs in exactly one expansion, since its crossing selection must equal $s\cap C$. [CrossJoint](CrossJoint.lean) proves the partition for every real summand $f$,

$$
\sum_{S\subseteq C}\ \sum_{\substack{\varnothing\ne s\subseteq B\cup S\\S\subseteq s}} f(s)
=\sum_{\varnothing\ne s\subseteq B\cup C} f(s).
$$

In particular, the majorants for the masks **together** cost at most $1/40$. The [joint operator estimate](CrossJointTransfer.lean) therefore gives, simultaneously for every configuration and every real family with $|a_S|\le 1$,

$$
\left\|\sum_{S\subseteq C}a_S T_{U,S}\right\|
\le\sum_{S\subseteq C}\|T_{U,S}\|\le\frac1{40}.
$$

Set $A_{U,S}=2^{-|S|/2}T_{U,S}/D_{\rm ST}(d)$. Then $\sum_S\|A_{U,S}\|\le 2/5$. This improves on treating the four selections as if each could use the full bound.

[CrossSharp](CrossSharp.lean) proves $R_p(U)\le 1/40$ and $(\mathbb E_{\beta,L} R_p^p)^{1/p}\le 1/40$ for all real $p\ge1$. In [CrossSharpProfile](CrossSharpProfile.lean), `R35.Cross.joint_plaquette_contraction` proves the **$2/5$** bound for the maximum of all 16 triangle profile ratios. It applies both to the pointwise response and to the response formed from the Wilson moment of each draw. This keeps the order of integration, taking the $p$th root and aggregating profiles explicit.

The [kernel identity](CrossRecombine.lean) and the [action on boundary functions](CrossReunite.lean) reassemble the unweighted sum as the integral of the full tilted product minus one. This is an exact recovery before applying any norm estimate,

$$
\sum_{S\subseteq C} K_S(z)=
\int_{G^6}\prod_{e\in B\cup C}(1+h_e(g,z))\,dg-1 .
$$

This identity uses unit coefficients. The crossing weights $2^{-|S|/2}$ and the threshold normalization enter the separate operator estimates.

## Ordered products on a common boundary space

For $n$ steps, choose the pattern, profile and joint probe at each step. Use a common real $L^2$ boundary space so the operators compose. For a compatible sequence of masks $\boldsymbol S=(S_1,\ldots,S_n)$ let $A_{\boldsymbol S}(U)=A_{1,S_1}(U)\cdots A_{n,S_n}(U)$ in this order. [CrossAbsolute](CrossAbsolute.lean) gives

$$
\left\|\sum_{\boldsymbol S} w_{\boldsymbol S}(U)\,A_{\boldsymbol S}(U)\right\|
\le \sum_{\boldsymbol S}\|A_{\boldsymbol S}(U)\|
\le (2/5)^n .
$$

Here $w_{\boldsymbol S}$ may depend continuously on the common configuration, with $|w_{\boldsymbol S}(U)|\le1$. The second inequality follows by submultiplicativity and the finite product of the single-step sums. Neither independence nor commutation of the factors is required.

[CrossFinal](CrossFinal.lean) proves integrability of both Wilson numerators, with the full Wilson action and partition function. For $p>0$ the signed operator sum satisfies

$$
\left(\mathbb E_{\beta,L}
\left\|\sum_{\boldsymbol S} w_{\boldsymbol S}(U)A_{\boldsymbol S}(U)\right\|^p
\right)^{1/p}\le (2/5)^n.
$$

For $p\ge1$, the same upper bound applies to
$\left(\mathbb E_{\beta,L}\sum_{\boldsymbol S}\|A_{\boldsymbol S}(U)\|^p\right)^{1/p}$.
All steps may use functions of the same configuration. The result holds for every positive lattice size $L$.

## Scope and next proof obligation

This is a uniform contraction for the local SU(2) Wilson triangle family in a strong-coupling interval. The [source experiment][weights] uses different finite-group heat-kernel inputs. Its numerical upper bounds need not equal the actual Wilson responses. The theorems concern the latter.

To use this for the mass gap, a separate theorem must identify or dominate the relevant full lattice transfer by a composition with the correct weights, including the nontriangle placements. One must then control the coupling along the required sequence of cutoffs. A path length in the local construction is not yet physical time. Neither a volume-uniform estimate at these couplings nor repetition of these operators supplies those missing steps.

## Verification

The [geometry](GRAPH.md), [spectral and scalar estimates](SPECTRUM.md) and [operator notes](OPERATOR.md) identify the source formulas and proof modules. Read-only ASTERISM Workbench searches, inspections and small proof attempts used its Mathlib project on Lean 4.34.1. The records cover the [geometry](ASTERISM-graph.json), [scalar estimates](ASTERISM-spectrum.json) and [operator](ASTERISM-operator.json) work. Final proof checking is in the pinned YM environment with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The [independent review](REVIEW.md) and [replay log](replay.txt) cover all 40 new Lean modules. The run verified 121 prerequisite objects, compiled each new module afresh and ran `leanchecker` on each. [CrossAudit.lean](CrossAudit.lean) checks 33 typed applications and reports the dependencies on axioms for 258 named declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The canonical project obligations are unchanged.

To verify the files and reproduce the compilation from this directory, use the pinned YM Docker image, prepared Mathlib packages and an idle project compute slot.

```sh
shasum -a 256 -c SHA256SUMS
bash replay.sh
```

[The script](replay.sh) defaults to rebuilding project prerequisites when `R35_CACHE` is unset.

[source]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1203
[labels]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[dst]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L105-L106
[dispatch]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1284-L1355
[placements]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L904-L941
[weights]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L991
