# Triangle placements and crossing masks

## From Experiment 46B to the rooted graph

Use [OCT_EDGES][edges] with vertices $v=(a,b)$, $0\le a<3$ and $b$ a bit. The source index is $2a+b$. Edges run from lower to higher axis. Write $T=A_{34}$ and $U=A_2$. In [CrossPlacement](CrossPlacement.lean), `isTriangle_iff` characterizes $T$ by cardinality three and pairwise different axes. `canonical_placement` takes any such $T$ and any disjoint $U$ of size $m$. A permutation moves the axes carrying extra vertices onto the first $m$ axes. One bit flip per axis then puts the extra vertices at even sites. The proof gives the exact membership tests for the occupied sites and sides. `move_bijective` and `move_adjacency` verify that the [signed spatial action][sym] preserves the graph.

[CrossDispatch](CrossDispatch.lean) verifies the following representatives. Digits in each cell are vertex indices, and the ordinary edge count is the total minus the crossing count.

| $m$ | $A$ | $U$ | $T$ | Chord | Root | Total edges | Masks when split |
|---|---|---|---|---|---|---:|---:|
| 0 | 024 | empty | 024 | 02 | 4 | 3 | — |
| 1 | 0124 | 0 | 124 | 12 | 4 | 5 | — |
| 2 | 01234 | 02 | 134 | 13 | 4 | 8 | 2 |
| 3 | 012345 | 024 | 135 | 13 | 5 | 12 | 4 |

The dictionary to the [placement loop][placement] is by source inspection. The earliest occupied set in each orbit uses both sites on the earliest $m$ axes and the even site elsewhere. For that occupied set, taking the even site on each doubled axis gives the first eligible extra set. At $m=0$ the chord $02$ is a convention for the proof. The source uses a separate triangle calculation with no chosen chord. For $m>0$ the [cycle dispatcher][dispatch] selects the first triangle edge **after** taking the representative. `chord_first` proves its order there. Choosing a new lexicographically first chord before the spatial move can change which sides lie opposite its endpoints. Lean proves the orbit reduction and these representative properties. The Python loop itself is outside the formalization.

[CrossProfile](CrossProfile.lean) gives all triangle profiles $(3-m,m,3-j,j)$, $m,j\in\{0,1,2,3\}$. The source quantity $d_{\rm in}=m+6+j$ is between 6 and 12. In [the profile branch][profiles] the triangle is cyclic, hence $p=3$ for $j=0$ and $p=4$ otherwise. The $m=0$ branch uses separate `w_l3` and `w_l4` responses. The graph estimate in this packet includes its three-vertex geometry, without identifying those table values. For $m=1$, `get_sq1` uses neutral weights. For $m=2,3$ the [one-cycle branch][masks] uses the signed patterns below. A square core and the higher-cycle cores belong to separate geometries.

## Signs and crossing choices

[CrossLabels](CrossLabels.lean) and [CrossDraw](CrossDraw.lean) implement the [pattern rule][patterns] with all $24\cdot16=384$ signed permutations. A site on extra axis $a$ uses $w_a=\sigma_a2^{\pi(a)}$. Its displacement is $2w_a$, $w_a+w_3$ or $w_a-w_3$ for $\tau_a=0,1,2$. Only the first $m$ entries of $\tau$ matter. Negative displacement means incoming.

Every crossing joins one incoming and one outgoing extra site. [CrossProfile](CrossProfile.lean) proves the count $n_{\rm in}n_{\rm out}$ and the exact power set cardinality. A one-sided pattern has a single empty mask. For $m=2$ with a split, edge $02$ is the only crossing. For $m=3$ with a split, the lone extra vertex on one side has two potential crossing edges and the edge joining the other two extra vertices stays ordinary. Mask $S$ retains all ordinary edges and exactly the selected crossing edges. The source factor is $2^{-|S|/2}$.

Only a side vertex paired with a site on the weight-eight spatial axis can induce a nonzero exponent. The positive cases pair an outgoing vertex with $w_+$ or an incoming vertex with $w_-$. All triangle edges are neutral. [CrossSigns](CrossSigns.lean) proves that weight eight dominates the possible time shift. For the five-vertex split, `split_five_labels` gives the labels below in the order of `fiveLabels`, for either orientation of the split.

| $\pi^{-1}(3)$ | 04 | 03 | 24 | 12 | 02 |
|---|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | +1 | −1 |
| 1 | 0 | +1 | 0 | 0 | −1 |
| 2 | $\pm1$ | 0 | $\mp1$ | 0 | 0 |
| 3 | 0 | 0 | 0 | 0 | 0 |

## Exact connection to the earlier kernel

At neutral `neutralFive` take $\tau=0$, identity permutation and signs $(-,+,+,+)$. Put twists $W,I,O^{-1}$ at $13,03,12$ and identity elsewhere. The inversion at $12$ restores the outgoing orientation $21$ using the symmetry of the Wilson density $D$. [CrossHaar](CrossHaar.lean) resamples vertices $1,3,0,2$ under the six-coordinate product Haar measure. A common left translation by the value at vertex 4 conjugates every edge argument and preserves every tilted factor. Vertex 4 therefore fixes to identity and unused vertex 5 integrates away.

With $x,y,u,v$ in this order, [CrossFive](CrossFive.lean) gives

$$
R=D(x)D(y)D(xWy^{-1})D(u)D(uIy^{-1})D(v)D(vOx^{-1}).
$$

[CrossRoot](CrossRoot.lean) proves both formulas on the same Haar variables,

$$
K_{\varnothing}=\int R-1=\texttt{Triangle.full}(\beta,W,I,O)-1,
\qquad
K_{\{02\}}=\int R\,[D(uv^{-1})-1].
$$

Only the empty mask removes a separate vacuum. On every placement the single-copy tilted increment is $\alpha^\epsilon(D-1)$. The graph object uses the untruncated SU(2) Wilson density. Equality with the finite subgroup heat tables in [the experiment][tables] is outside these claims.

## Small supports

[CrossLeaf](CrossLeaf.lean) proves a nonempty support with at most two edges has a leaf. Opposite orientations of the same edge cannot both occur. [CrossTriples](CrossTriples.lean) shows that a three-edge support without a leaf contains at most one occupied vertex per axis. Otherwise the two nonadjacent vertices on the same axis require at least four distinct incident edges. Choosing one bit per axis now covers the support by a triangle, and equal cardinality gives equality. There are at most eight choices. These statements concern all subsets of the twelve edges, so the same cancellation applies across placements and masks.

[edges]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L343-L344
[sym]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L719-L750
[patterns]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[placement]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L904-L941
[tables]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L991
[masks]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1198
[profiles]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1285-L1300
[dispatch]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1327-L1334
