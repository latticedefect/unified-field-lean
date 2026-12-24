# Wilson patches on every placement

At a site of the periodic SU(2) lattice with side length at least two and $0\le\beta\le3/50$, the sum of the mask norms is at most $2D_{\rm ST}(d)/5$ after accounting for the actual temporal plaquettes and the change to the Wilson normalization. This holds on every placement below. The local operator for all twelve spatial plaquettes also has an exact expansion over all spatial subgraphs.

## Placements and weights

[Placement](PatchPlacement.lean) uses the six vertices $V=\{0,1,2\}\times\{0,1\}$ of the octahedron. Its twelve edges go from smaller to larger axis. Choose $A_2\subseteq A\subseteq V$, $|A|\ge3$, and $0\le k_4\le |A\setminus A_2|$. Write

$$
A_{34}=A\setminus A_2,\qquad
(k_1,k_2,k_3,k_4)=(6-|A|,|A_2|,|A_{34}|-k_4,k_4),\qquad
d=k_2+2k_3+3k_4.
$$

Theorems `count_codes`, `mem_codes` and `realizable` count the 74 profiles in the [placement loop][loop] and identify them with exactly the attainable counts. No orbit quotient is needed. For example, `pathCore_data` uses $A_{34}=\{0,1,2\}$, a path with edges 02 and 12. It has the same $(0,3,3,0)$ profile as some triangles. Its extra vertices are $3,4,5$. With identity permutation, all positive signs and all time labels zero, 34 is its only crossing.

For each of the 384 signed permutations, [the orientation rule][orientation] uses the vertex bit as well as the permutation sign. The time label at each extra site chooses $2w_a$, $w_a+w_3$ or $w_a-w_3$. Opposite signs give crossings between adjacent extra sites. Each edge multiplier is $(41/50)^\epsilon$ for $\epsilon=-1,0,1$, with neutral multipliers for $k_2<2$. [Patch](Patch.lean) allows any subgraph of the induced graph, any crossing subset and any real multipliers of absolute value at most $50/41$. Its `ofPattern_kernel` recovers the [previous triangle kernel](../asterism-r35-crossings-2026-12-13/README.md) before temporal weighting.

The kernels here use the untruncated SU(2) Wilson density and six Haar integrations. They share the geometry and labels of the [numerical study][weights]. That study uses finite groups, heat kernels and separate estimators for the graph types. No numerical values or equality with those estimators are used.

## What is summed

Let $E$ denote the chosen edges, $C$ the crossings, and $h_e=c_e(D_\beta(g_a z_e g_b^{-1})-1)$. A mask $S\subseteq C$ gives

$$
f_S(g)=\prod_{e\in E\setminus C}(1+h_e)\prod_{e\in S}h_e-\mathbf1_{S=\varnothing}.
$$

The [fiber identity](PatchFiber.lean) and [expansion](PatchExpand.lean) assign each nonempty support $s\subseteq E$ once, to $S=s\cap C$. Under Haar measure, leaves integrate to zero. Among triples, at most eight triangles survive. With $\delta=7/90$, [PatchMoment](PatchMoment.lean) gives $|h_e|\le\delta$ and $\int h_e^2\le\delta^2/4$ by centering and the exact quarter second moment of the SU(2) half-trace. Charging any two edges by $(h_e^2+h_f^2)/2$ saves a factor of four. [PatchBound](PatchBound.lean) and [PatchPoint](PatchPoint.lean) give simultaneous bounds

$$
\sum_S\left|\int f_S\,dg\right|\le 1/160,\qquad
\sum_S|f_S(g)|\le (1+\delta)^{|E|}-1.
$$

[PatchMixed](PatchMixed.lean) now integrates each $f_S$ against the normalized [temporal weight](WILSON.md) at the same site. Haar leaf cancellation is used only for the Haar part. The temporal correction is paid for on **all** supports. If $v(n)=(1+\delta)^n-1$, the sum of the resulting uniform mask bounds is at most

$$
1/160+v(|E|)\,(53/100)(3/50)^2\cdot6\le1/40.
$$

[PatchProfile](PatchProfile.lean) and [PatchMargin](PatchMargin.lean) improve this to $39D_{\rm ST}(d)/100$ using $|A|\le d$. The following estimates suffice.

| $d$ | Edge bound | Bound on $v$ | Lower bound on $D_{\rm ST}$ |
|---|---:|---:|---:|
| 3 | 4 | 2/5 | 1/36 |
| 4 or 5 | 8 | 5/6 | 41/1000 |
| at least 6 | 12 | 3/2 | 1/16 |

## Two uses of the bound

[PatchTransfer](PatchTransfer.lean) acts between compact probability boundary spaces with arbitrary continuous joint twists. It bounds the signed operator after the crossing factors $2^{-|S|/2}$ and division by $D_{\rm ST}(d)$. [PatchDraw](PatchDraw.lean) gives $2/5$ for every placement and every real $p\ge1$, both pointwise and after taking the Wilson moment of the sum of $p$th powers. For at least two extra vertices it takes the geometric mean with the $10^{-30}$ floor over all draws before maximizing over time assignments. The bound also applies to probes that distinguish redundant assignments.

At the actual exterior paths $z(U,x)$, [PatchRecover](PatchRecover.lean) uses $E=C=\mathrm{oct}$ and all $c_e=1$. Every mask is then a single subgraph, including singleton edges, trees and disconnected graphs. The empty contribution is zero. Summing all 4096 masks with unit weights gives exactly $\mathrm{inner}(1,U)/\mathrm{temporal}(U)-1$. [SpokeMasks](SpokeMasks.lean) lifts this sum to the site operator. [SpokeSharp](SpokeSharp.lean) accounts for the factor $40/39$ from the physical normalization, preserving the $2/5$ bound. An individual restricted or tilted patch is a term or a probe. The exact recovery uses the full neutral sum. This local estimate leaves the norm of an entire time step and its physical long-time behavior open.

[loop]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L904-L941
[orientation]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[weights]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L1034
