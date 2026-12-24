# Wilson crossing operators and path bounds

All theorem names below are in `R35.Cross`. For normalized paths the coupling range is $0\le\beta\le 3/50$ and the tilt is $\alpha=41/50$. The bound is uniform in the periodic side length and the number of steps.

## How the masks act

Fix a canonical triangle pattern $P$. Write $A$ for its ordinary edges, $C$ for its crossing edges, $S\subseteq C$ for a mask, and $g$ for six independent vertex Haar coordinates. Unused vertices integrate away. With $D_\beta$ the normalized Wilson density on $G=SU(2)$ and $\ell_e$ the signed label, [CrossFactor](CrossFactor.lean) defines

$$
h_e=\alpha^{\ell_e}\bigl(D_\beta(g_a z_e g_b^{-1})-1\bigr),\qquad
K_S(z)=\int\prod_{e\in A}(1+h_e)\prod_{e\in S}h_e\,dg-\mathbf1_{S=\varnothing}.
$$

The selection factor $2^{-|S|/2}$ stays outside $K_S$. Each selected edge has the full centered one-copy factor. Summing with unit coefficients gives the tilted density product on all edges with a single vacuum subtraction, as proved for the operator action in [CrossReunite](CrossReunite.lean).

Let $X,Y$ be compact spaces with Borel probability measures $\mu,\nu$. A single continuous map $Z(U,x,y)$ supplies all edge coordinates, jointly, for every mask. [CrossAction](CrossAction.lean) and [CrossProbe](CrossProbe.lean) give a bounded real operator $T_S(U):L^2(Y,\nu)\to L^2(X,\mu)$. For every input $f$ the action almost everywhere in $x$ is

$$
(T_S(U)f)(x)=\int K_S(Z(U,x,y)) f(y)\,d\nu(y).
$$

These spaces may differ, including a one-point boundary. [CrossSpecialize](CrossSpecialize.lean) proves that for the previous neutral five-vertex placement with Haar boundaries and `fiveTwists`, the empty mask operator becomes the earlier A34 operator under its isometric coordinates. It also proves the selected operator action with extra multiplier $D_\beta(uv^{-1})-1$ and the exact two-term mask power sum.

## Why the bounds hold jointly

[CrossCoarse](CrossCoarse.lean) gives an elementary absolute bound. [CrossZero](CrossZero.lean) improves it by Haar averaging one leaf vertex. For every fixed $z$ this kills any product of centered factors with a degree-one vertex. [CrossLeafBound](CrossLeafBound.lean) expands under the integral and deletes all one- and two-edge terms. [CrossTriangleBound](CrossTriangleBound.lean) also deletes the triples with a leaf. The remaining three-edge terms lie among eight triangles. At edge error $\delta=7/90$ an upper bound across all masks is

$$
8\delta^3+\sum_{k=4}^{12}\binom{12}{k}\delta^k\le 1/40.
$$

Indeed the surviving subset $s$ belongs to the unique mask $S=s\cap C$. The [partition by masks](CrossJoint.lean) and [operator bound](CrossJointTransfer.lean) yield $\sum_S\|T_S(U)\|\le 1/40$. This controls any signed sum with coefficient magnitudes at most one, including the crossing factors. The cancellation is in the vertex integrals and does not require independent plaquettes.

## Products and the Wilson expectation

On a common $L^2(X,\mu)$ let $P_i$ be arbitrary patterns, $j_i\in\{0,1,2,3\}$ and $d_i=6+m_i+j_i$. For a path $s=(S_i)_{i<n}$ through their mask sets, [CrossPath](CrossPath.lean) defines the ordered composition

$$
B_s(U)=\prod_{i=0}^{n-1}
\left(\frac{2^{-|S_i|/2}}{D_{\rm ST}(d_i,18,39/500)}T_{i,S_i}(U)\right).
$$

The last step acts first. [CrossPathWilson](CrossPathWilson.lean) gives a preliminary $p=3,4$ estimate by counting paths. [CrossAbsolute](CrossAbsolute.lean) sharpens it by summing the norms first. Since $D_{\rm ST}\ge1/16$, the sum of the normalized step norms is at most $2/5$. Submultiplicativity and the finite product of sums give $\sum_s\|B_s(U)\|\le(2/5)^n$.

[CrossWilson](CrossWilson.lean) allows arbitrary continuous joint probes of a single four-dimensional Wilson configuration, including `plaquettes` with an actual plaquette holonomy at each edge and continuous left and right boundary factors. Shared links, repeated plaquettes and different probes at different steps are permitted. The proofs use the same Wilson action for numerator and denominator. [CrossFinal](CrossFinal.lean) proves numerator integrability and both estimates

$$
\left(\mathbb E_{\beta,L}\sum_s\|B_s(U)\|^p\right)^{1/p}\le(2/5)^n\quad(p\ge1),
$$

$$
\left(\mathbb E_{\beta,L}\left\|\sum_s w_s(U)B_s(U)\right\|^p\right)^{1/p}\le(2/5)^n\quad(p>0).
$$

In the second inequality each $w_s$ is continuous and $|w_s(U)|\le1$ on admissible paths. The coefficients may depend on an entire path. These theorems concern normalized A34 operator products. Identifying such a product with a full lattice time transfer or proving a mass gap would require separate arguments.
