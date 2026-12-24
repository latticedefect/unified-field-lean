# Local rotations and the centered Wilson transfer

The finite identities use the normalized periodic four-dimensional SU(2) Wilson measure at real coupling $\beta$. The step from those identities to a contraction at fixed physical separation **requires a uniform lower bound**. No such bound is assumed in the identities.

## What a rotation removes

Write $w=e^{-S_\beta}$ and let $g$ act by left multiplication on each link. For continuous real tests define

$$
D_g u(U)=u(U)-u(gU),\qquad
r_g(U)=\frac{w(gU)}{w(U)+w(gU)},\qquad
K_g u=r_g D_g u+r_{g^{-1}} D_{g^{-1}} u .
$$

The two directions have equal weight after a change of variables. In the inverse term substitute $U=gV$ and use $w(gV)r_{g^{-1}}(gV)=w(V)r_g(V)$. Thus

$$
E[H K_g u]=E[r_g D_g H\,D_g u].
$$

Every target test fixed by $g$ is orthogonal to this current. In particular the rotation can use the entire bulk away from the **spatial links of the target row**. The trial $u$ may still depend on all links. See [rates](WardBase.lean), [Haar change of variables](WardBalance.lean), [pairing](WardIdentity.lean) and [geometry](WardLocal.lean).

## Which interactions have a sign

For rotations on disjoint sets that touch no common plaquette, the rotations commute and the action change under either rotation is invariant under the other. Applying the pairing twice gives

$$
E[(K_g u)(K_h v)]=E[r_g r_h (D_hD_g u)(D_hD_g v)].
$$

For [separated supports](WardSeparated.lean) the same trial gives a nonnegative weighted square. It increases the cost, so it enters the gain with a minus sign. Distinct trials retain the signed product. The [mixed difference formula](WardCross.lean) depends on rate invariance.

For commuting rotations that can share a plaquette, [the correction formula](WardCorrection.lean) adds exactly the following two terms inside the last expectation. Write $T_h f(U)=f(hU)$.

$
r_h(D_h r_g)(T_h D_g u)(D_hD_g v)
+ r_g(D_g u)\big[(D_g r_h)(T_g D_h v)+(D_g r_{h^{-1}})(T_g D_{h^{-1}}v)\big].
$

The first comes from applying $D_h$ to $r_g D_g u$. The second comes from commuting $D_g$ past $K_h$. Neither correction has been assigned a sign. For noncommuting rotations the original ordered product remains in the cost.

## What would suffice at physical scale

Fix a continuous centered source probe $F$ and take one finite family of rotations fixing the target row, with individual continuous trials. Put $Z=\sum_i K_{g_i}u_i$. Its [gain](WardGram.lean) retains all ordered pairs

$$
B(F)=2\sum_i E[r_{g_i}D_{g_i}F\,D_{g_i}u_i]
-\sum_{i,j} E[(K_{g_i}u_i)(K_{g_j}u_j)]
=E[F^2]-E[(F-Z)^2].
$$

The [last equality](WardResidual.lean) is exact. For every target probe $J$, $E[ZJ]=0$. Consequently $E[FJ]^2+B(F)E[J^2]\le E[F^2]E[J^2]$, including when a second moment vanishes. See [orthogonality](WardFit.lean) and [Wilson application](WardWitness.lean).

The missing construction must give one $0\le c<1$ such that for every sufficiently fine cutoff $k$, then every sufficiently large volume index $v$ at that cutoff, and every centered $F$, there exists a family **independent of $J$** satisfying

$$
B(F)\ge (1-c^2) E[F^2].
$$

[The row test](WardRow.lean) then bounds the centered row transfer norm by $c$. [The scale theorem](WardScale.lean) uses $N(k,v)\to\infty$ for each $k$ and $a_k p_k\to\tau>0$. It takes the volume limsup first and the refinement limsup second. The periodic lag eventually equals the prescribed integer stride. The argument needs no identification of periodic row pairings with powers of a one-step operator.

The [schedule decay target](../../../lean/src/YMCentre/OSGapSchedule.lean#L52) for arbitrary positive-time products and the continuum construction and reconstruction remain open.

## Verification

Read the [independent review](REVIEW.md), [typed checks](WardAudit.lean) and [replay record](replay.txt). From this directory run `shasum -a 256 -c SHA256SUMS` and `bash replay.sh` in the pinned YM environment. The [script](replay.sh) defaults to a cold replay.
