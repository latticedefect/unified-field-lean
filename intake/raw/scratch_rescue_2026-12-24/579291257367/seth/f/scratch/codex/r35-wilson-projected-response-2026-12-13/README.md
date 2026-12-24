# A signed response after averaging a Wilson link

Consider the periodic four-dimensional $SU(2)$ Wilson law with $L\ge2$. Fix a site $x$, a direction $\rho$ and a distinct direction $\sigma$. Hide $g=U(x,\rho)$ first. The next variable is the outgoing link $h=U(x,\sigma)$. The two links share a forward plaquette. For instance, $\rho$ can be spatial with $\sigma$ temporal.

Write $\tau=\tfrac12\operatorname{ReTr}$ and let $V$ be a unit quaternion fixed during both updates. Let $m(h)$ be the [conditional Wilson mean](NextPhysical.lean) of $\tau(gV)$ after setting the neighboring link to $h$. It includes the full action in both numerator and denominator. The other links are fixed in this notation. The [previous one-link bound](../r35-wilson-link-loss-2026-12-13/README.md) applies directly to $\tau(gV)$. It cannot simply be applied again since the new normalization depends on $h$.

## One direction survives projection

Write $b=|\beta|$ and $C_\beta=(1+4b)(4+6b)(3+12b)$. With $H$ normalized Haar measure, the forward staple is $S=Ah^{-1}$ where $A$ is the ordered product of the other two factors. [Replacing the neighbor](NextNeighbor.lean) leaves all five other staples unchanged. Define
$$
R_V S=-VS^{-1}V,\qquad h'=(R_V S)^{-1}A.
$$
This involution preserves Haar measure. The [trace identity](NextReflection.lean)
$$
\tau(gS)-\tau(gR_V S)=2\tau(SV^{-1})\tau(gV)
$$
isolates exactly the signed direction being observed. The six-staple weights have ratio $\exp(d\tau(gV))$ for $d=2\beta\tau(SV^{-1})$. All five other contributions stay in the base weight.

For $d\ge0$, the reflected staple gives the old weight, and the original staple gives the new one. Take $u=\tau(gV)$ and let $m_0$ be its old mean. [The scalar comparison](NextSecant.lean) gives
$$
d(u-m_0)^2e^{du}\le (1+2d)(u-m_0)(e^{du}-e^{dm_0}).
$$
The constant exponential term integrates to zero against the old weight times $u-m_0$. Applying [the one-link lower bound](NextTilt.lean) under the new weight proves a [mean increase](NextWilson.lean) of at least $3d/[(1+2d)(4+6b)(3+12b)]$. Reverse the involution for negative $d$. Since $|d|\le2b$, the [actual adjacent-link estimate](NextAdjacent.lean) is
$$
C_\beta^2(m(h)-m(h'))^2\ \ge\ 36\beta^2\tau(Ah^{-1}V^{-1})^2.
$$
The comparison comes from a signed inequality before squaring. The response vanishes on the reflection plane.

## From the paired values to a prediction error

For a constant $P$, the integral of the squared difference is at most $4\int(m-P)^2\,dH$. The Haar mean square of the half trace on the right is $1/4$. Thus [averaging over the neighbor](NextAverage.lean) gives $4C_\beta^2\int (m-P)^2\,dH\ge9\beta^2$. The six plaquettes of the neighboring link bound the ratio between its smallest and largest weights below by $e^{-12b}$. [Comparing integrals](NextCompare.lean) gives the following [Wilson-weighted bound](NextCollar.lean) for unit amplitude.
$$
\mathbb E_{h\mid\mathrm{rest}}[(m(h)-P)^2]
\ \ge\ \frac{9\beta^2e^{-12b}}{4C_\beta^2}.
$$
Here the neighbor law conditions on all the other links, including the original hidden link, while $m$ already integrates the hidden link out. No independence of the two links is assumed.

## Dependence on the exterior

In the [full Wilson law](NextGlobal.lean), write $M=a\,m$ with continuous amplitude $a$ and direction $V$. The estimate for $\mathbb E_\beta[(M-P)^2]$ multiplies the unit lower bound by $\mathbb E_\beta[a^2]$. It requires $a,V,P$ to be continuous and unchanged by the neighboring update. The identification of $M$ with the conditional expectation of an original observable $F$ is a separate statement. It requires $F$ to have the form $a\tau(gV)$ throughout the hidden-link update. A two-link exterior predictor must ignore both links.

## The projected signed estimate

Let $Q_\rho$ be the actual normalized Wilson update of the first link. At each fixed exterior, suppose each continuous $F_j$ has a representation
$$
F_j(U[h,g])=a_j\tau(g V_j)\qquad\text{for all }h,g\in SU(2)
$$
with the same $a_j,V_j$ throughout these two updates. The frame can change with the exterior. A continuous global choice is unnecessary. For a finite real combination $F=\sum_j w_jF_j$ and a continuous predictor $P$ insensitive to the second link, [wilson_projected_signed](NextGlobal.lean) proves
$$
\mathbb E_\beta[(Q_\rho F-P)^2]\ \ge\
\eta_\beta\,\mathbb E_\beta[F^2],\qquad
\eta_\beta=\frac{9\beta^2 e^{-12b}}{4C_\beta^2}.
$$
The signed sum is formed before squaring. In particular, exact cancellation makes the right hand side zero. Real linearity of the quaternion frame yields a single trace representation on each exterior, and the squared amplitude bounds the raw second moment there. The result uses the original Wilson normalization on both sides.

## Adding the two losses

If the predictor also ignores the first link, [orthogonality](NextSplit.lean) gives the exact identity
$$
\mathbb E_\beta[(F-P)^2]=\mathbb E_\beta[(F-Q_\rho F)^2]+\mathbb E_\beta[(Q_\rho F-P)^2].
$$
The observable $Q_\rho F$ ignores changes to the first link. The [first-link signed estimate](../r35-wilson-link-loss-2026-12-13/LossSigned.lean) therefore applies with that predictor. The [two-link estimate](NextTotal.lean) combines the two terms.
$$
\mathbb E_\beta[(F-P)^2]\ \ge\ \left(\frac{3}{(1+6b)(3+12b)}+\eta_\beta\right)\mathbb E_\beta[F^2].
$$

The new term is positive for every nonzero coupling and independent of the lattice side length. It vanishes at zero coupling. The combined coefficient tends to zero as $b\to\infty$. These estimates cover the stated class of probes. A general product of row observables need not have this representation, and averaging over a second link need not leave a function of the same form.

[Independent review and replay instructions](REVIEW.md) · [Typed applications](NextAudit.lean) · [Kernel replay](replay.txt)

The [separate curvature argument](CURVATURE.md) suggests how to replace the exponential comparison with a polynomial estimate for a fixed direction. It is a paper argument only. Neither result establishes accumulated loss over a fixed physical time, the one-sided schedule bound, or the continuum and reconstruction requirements.
