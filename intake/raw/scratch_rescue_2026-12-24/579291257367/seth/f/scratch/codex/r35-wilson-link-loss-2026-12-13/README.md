# How much is lost by hiding one Wilson link?

On a periodic four-dimensional $SU(2)$ lattice of side $L\ge 2$, fix any real coupling $\beta$ and all links except one. Write $g$ for the hidden link and $E_e$ for expectation under its Wilson conditional law. For any amplitude $a$, prediction $c$ and direction $V\in SU(2)$, put $F(g)=a\tau(gV)$ with $\tau=\tfrac12\operatorname{ReTr}$. All three parameters may depend on the fixed exterior.

[The local estimate](LossGeometry.lean) gives both inequalities below after dividing by the positive conditional mass.
$$
E_e[(F-c)^2]\ge\frac{3a^2}{(4+\kappa)(3+2\kappa)},
\qquad
E_e[(F-c)^2]\ge\frac{3E_e[F^2]}{(1+\kappa)(3+2\kappa)}.
$$

## How the six neighbors enter

Let $Q_1,\ldots,Q_6$ be the six oriented three-link paths completing the incident plaquettes. The staple sum is $rW$ for $W\in SU(2)$ and $0\le r\le6$. [The trace identity](LossGeometry.lean) gives
$$
D=\sum_{i,j=1}^6(1-\tau(Q_iQ_j^{-1})),\qquad r^2+D=36,\qquad
\kappa=|\beta|\sqrt{36-D}.
$$
Each unordered pair contributes its squared Euclidean distance in unit quaternion coordinates. The ordered sum counts both orientations and includes the zero diagonal. Aligned staples give the largest tilt $6|\beta|$. Disagreement lowers it and strengthens both guarantees. At zero tilt the bounds are attained for $c=0$.

The trace calculation adapts Antigravity’s D39C `sum_staple_halfReTr_eq` and `stapleNormSq_eq_sq` from `scratch/antigravity/stage_d39c_su2_turan_equipartition_4d/SU2TuranEquipartition4D.lean`. The proof here imports only [LossLink](LossLink.lean) and its dependencies.

## Proof and scope

[Changing variables](LossLink.lean) to $U=gW$ gives the tilt $e^{\beta r z}$ on Haar measure, where $z=\tau(U)$. [Haar conjugation](LossFrame.lean) splits the squared error into an axial square and a transverse term proportional to $(1-z^2)/3$. For $b(z)=3z-\beta r(1-z^2)$, [Weyl integration by parts](LossWeyl.lean) gives $E_e[(z-m)b(z)]=E_e[1-z^2]$ for every $m$. Taking $m=0$ and $m=E_e[z]$ yields the [two moment bounds](LossAxial.lean) used in the [direction estimate](LossDirection.lean).

[Normalization](LossNormalized.lean) and [averaging over the lattice](LossWilson.lean) use the uniform choice $\kappa=6|\beta|$. The relative estimate covers continuous observables homogeneous linear in a common hidden link, with continuous predictors independent of that link. A visible additive term can survive the update. The relative guarantee tends to zero as $|\beta|$ grows. This calculation alone gives no physical-stride contraction for arbitrary centered row observables.


## Signed probes under the full law

For a finite family of continuous probes $F_i$ with the above trace representation on the same link, let $G=\sum_i w_i F_i$ with real coefficients. Let $P$ be any continuous predictor unchanged by all replacements of that link. The [signed theorem](LossSigned.lean) gives

$$
3\,\mathbb E_\beta[G^2]\le (1+6|\beta|)(3+12|\beta|)\,\mathbb E_\beta[(G-P)^2].
$$

The sum is taken before squaring, so all cross terms remain. If two probes cancel, the lower bound vanishes. A probe that simply ignores the hidden link need not have the required representation. Even when the input qualifies, averaging over the hidden link can create coefficients that vary with the next link. Controlling this dependence at fixed physical time as volume grows and the cutoff changes remains open.

See the [independent review and reproduction commands](REVIEW.md), [typed checks](LossAudit.lean) and [incremental replay log](replay.txt). This is a finite-volume auxiliary estimate. No canonical Clay obligation changes status.
