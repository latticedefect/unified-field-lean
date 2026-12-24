# Removing the part of a Wilson observable that an opposite row cannot see

**December 13, 2026.** This step keeps the signed correlation fixed while reducing the second moment used to bound it. It applies to overlapping patches on the actual four-dimensional periodic SU(2) Wilson lattice. The amount removed is exact for every finite list of patches. The open question is whether the initial reduction and those exchanges together remove a fixed positive fraction of the source variance, uniformly through volume growth and refinement.

## One exchange

Use two independent Wilson configurations $U,V$ and write $E$ for expectation over that pair. For a real probe $F$ write $\Delta F=F(U)-F(V)$. The [previous construction](../r35-centered-wilson-2026-12-13/README.md) gives two starting choices. Use $X=\Delta F$ directly, or $X=\Delta R$ for the signed predictor $R$ from [the three-copy identity](../r35-centered-wilson-2026-12-13/CENTER.md). For a continuous centered source $F$ and centered target $J$ on their respective rows, both choices satisfy

$$
\operatorname{Cov}(F,J)=\tfrac12 E[X\,\Delta J].
$$

Exchange the two copies on a link set $A$ by the involution $\sigma$. Require the exchange to leave the target unchanged. Let $a$ be minus the two Wilson actions added together, and put $r=\tanh((a-a\circ\sigma)/2)$. Define

$$
Q_A X = \frac{(1+r)X+(1-r)X\circ\sigma}{2}.
$$

The weights are the relative Wilson densities on this pair of exchanged configurations. [VisibleCut](VisibleCut.lean) shows that $Q_A X$ is invariant and has the same pairing as $X$ with every invariant test, including $\Delta J$. With $\mathcal E(X)=E[X^2]/2$, the [weighted square identity](VisibleBalance.lean) gives

$$
\mathcal E(X)-\mathcal E(Q_A X)
= \frac18 E\!\left[(1-r^2)(X-X\circ\sigma)^2\right]
= \mathcal E(X-Q_A X).
$$

The $1/8$ accounts for the half in the two-copy covariance and the quarter in the product of the two weights. The signed terms are retained before taking the square.

## Many exchanges

For any finite list $A_1,\ldots,A_m$, set $X_i=Q_{A_i}X_{i-1}$. [VisibleList](VisibleList.lean) proves

$$
\mathcal E(X_m)+\sum_{i=1}^m\mathcal E(X_{i-1}-X_i)=\mathcal E(X_0).
$$

Each term uses the **current** observable. This allows overlapping patches and requires neither independence nor commuting projections. Every step preserves the target pairing whenever its exchange leaves the target fixed. An empty list removes zero. [Repeating one exchange immediately](VisibleRepeat.lean) removes zero on the second application. When $F$ is supported in the exchanged set, $Q_A\Delta F=r\Delta F$. The resulting single-cut energy and the amount removed add back to the original centered variance.

## The remaining inequality

[VisibleTest](VisibleRow.lean) permits a different list for each source. The list must preserve every probe on the target row. One of the two starting choices must give

$$
\mathcal E(X_0)-\sum_{i=1}^m\mathcal E(X_{i-1}-X_i)
\le c^2\operatorname{Var}(F).
$$

For $X_0=\Delta F$ this requires removing at least $(1-c^2)\operatorname{Var}(F)$. For $X_0=\Delta R$ the starting energy is the earlier score. Only the remaining shortfall relative to $c^2\operatorname{Var}(F)$ needs to be removed by the patches. The previous source test implies this one via an empty list. We have no proof of a strict improvement uniform in $F$.

[VisibleScale](VisibleScale.lean) uses one $0\le c<1$, all sufficiently fine cutoffs $k$, then all sufficiently large volumes $v$ depending on $k$. For $L_{k,v}\to\infty$ at each cutoff and $a_k p_k\to\tau>0$, the hypothesis gives

$$
\limsup_{k\to\infty}\limsup_{v\to\infty}\|T^0_{0,p_k}(L_{k,v},\beta_k)\|\le c.
$$

This implication is conditional. The identity alone supplies no SU(2)-specific lower bound. It makes no semigroup identification and does not settle [long-time decay for reflected products](../../../lean/src/YMCentre/OSGapSchedule.lean#L52).

## Verification

Run `shasum -a 256 -c SHA256SUMS` and `bash replay.sh` here in the YM checkout with the pinned local Lean image. See [independent review](REVIEW.md), [typed tests](VisibleAudit.lean), [replay script](replay.sh) and [output](replay.txt).
