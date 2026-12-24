# Direct Wilson estimates for the crossing masks

The endpoint is `R35.Cross.joint_plaquette_contraction` in [CrossSharpProfile](CrossSharpProfile.lean). It controls the operator response of the triangle placements on SU(2) with $0\le\beta\le3/50$. It uses continuous boundary multipliers and arbitrary choices of plaquettes on a common finite Wilson configuration. The volume, placements, orientations and repeated links cost no extra factor.

## Uniform edge error

Let $t=\frac12\operatorname{Re}\operatorname{tr} U$ and $D_\beta=\exp(\beta t)/Z_\beta$. Character orthogonality gives $\int t=0$. For $0\le\beta\le1$, $|t|\le1$ and $0\le\exp(\beta t)-1-\beta t\le\beta^2$. [CrossEdgeControl](CrossEdgeControl.lean) deduces

$$
1\le Z_\beta\le1+\beta^2,\qquad
|(41/50)^a(D_\beta-1)|\le(50/41)(\beta+\beta^2),\qquad a\in\{-1,0,1\}.
$$

This gives $\delta=7/90$ for $\beta\le3/50$. The earlier checks at $1/1000$ and $1/32$ use $\delta=1/500$ and $1/25$ respectively.

## One bound shared by all masks

[CrossExpansion](CrossExpansion.lean) expands each ordinary factor as $1+h_e$ and retains $h_e$ on selected crossings. A nonempty edge subset $s$ occurs in precisely the mask $S=s\cap E_{io}$. [CrossJoint](CrossJoint.lean) proves the resulting partition for any summand. Thus the [unweighted recombination](CrossRecombine.lean) restores the full product and subtracts the vacuum once.

Leaf integration kills subsets of size one and two. Of the 220 triples at most eight triangles need to be counted. Including every larger subset gives the shared bound

$$
(1+\delta)^{12}-1-12\delta-66\delta^2-(220-8)\delta^3\le1/40
$$

by [exact rational arithmetic](CrossQuartic.lean) at $7/90$. In particular the joint sum of operator norms over all masks is at most $1/40$ at every configuration.

## Normalization and aggregation

For $p\ge1$, put $M_p(U)=\sum_S(2^{-|S|/2}\Vert T_S(U)\Vert)^p$. [CrossSharp](CrossSharp.lean) gives both $M_p(U)^{1/p}\le1/40$ and $(\mathbb E_{\rm Wilson}M_p)^{1/p}\le1/40$. The latter integral uses the same Wilson action in the numerator and partition function. The earlier separate-mask bound in [CrossContraction](CrossContraction.lean) gives the weaker ratio $16/25$.

For the triangle profiles set $m=k_2$, $j=k_4$, $d=6+m+j$, with $m,j\in\{0,1,2,3\}$. Use $p=3$ for $j=0$ and $p=4$ otherwise. [CrossMeans](CrossMeans.lean) uses the neutral pattern directly when $m<2$. For $m\ge2$ it averages the logarithms of the 384 responses floored at $10^{-30}$, exponentiates, then takes the maximum over all choices of $\tau$. The theorem `count_draws` proves equality with multiplicity weighting whenever the response depends on the grouping key. Unused $\tau$ coordinates give repeated choices when the probe ignores those entries. The bound also covers probes that distinguish them. [CrossThreshold](CrossThreshold.lean) proves

$$
D_{ST}(d,18,39/500)=\sqrt{d(d+1)/6}\,(39/500)\,(461/500)^{17-d/2}\ge1/16 .
$$

The maximum ratio is therefore at most $2/5$ for both the pointwise and the Wilson responses. This statement concerns actual Wilson operator norms. It does not identify them with finite-subgroup heat-kernel values, or establish a contraction for other graph families or a physical mass gap.
