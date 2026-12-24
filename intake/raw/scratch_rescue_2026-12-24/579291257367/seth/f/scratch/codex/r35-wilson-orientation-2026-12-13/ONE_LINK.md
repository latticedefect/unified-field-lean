# One hidden link in a fused trace

**Paper argument.** In the [geometry of the two loops](README.md), let $X=\tau(AB)$,
$Y=\tau(AB^{-1})$, with $\tau=\operatorname{ReTr}/2$. Take either $G=X$ or $G=Y$.
Condition on the exterior $\mathcal E$ of a private link of $A$. This fixes $B$
and all connectors. For $L\ge2$ and real $\beta$, set $\kappa=6|\beta|$. Then
$$
\operatorname{Var}_\beta(G\mid\mathcal E)\ \ge\frac{3}{(4+\kappa)(3+2\kappa)}.
$$
The exterior excludes the private link. In particular, the predictor cannot also
observe $\tau(A)$. The signed orientation problem with both traces given requires
a separate estimate.

## Proof

With the exterior fixed, the six incident plaquettes give the hidden unit
quaternion $U\in S^3$ density proportional to $\exp(h\cdot U)$ with respect
to Haar probability, with $r=|h|\le\kappa$. Each normalized trace contributes
a unit linear functional, including for inverted links. The same holds for $G$,
since multiplication on either side by fixed unit quaternions and inversion are
orthogonal. This uses the [Wilson convention](../../../lean/src/Statements.lean#L264) and
the [six staples](../../../lean/src/YMCentre/StrongCoupling/FourDStapleCollapse.lean#L193).

Choose the first axis along $h$, arbitrarily if $r=0$. Its coordinate $z$ has
density proportional to $\sqrt{q}\,e^{rz}$ on $[-1,1]$, with $q=1-z^2$.
Write $E$ for expectation in this conditional law and $b(z)=3z-rq$.
Integrating the derivative of $f(z)q^{3/2}e^{rz}$, whose boundary values
vanish, gives $E[f b]=E[q f']$. Taking $f=1,z$ yields
$$
E b=0,\qquad \operatorname{Cov}(z,b)=E q,\qquad
3=E[(4+rz)q]\le(4+r)E q.
$$
For an independent copy $z'$ of this scalar coordinate,
$$
E q=\tfrac12 E[(z-z')(b(z)-b(z'))]
\le (3+2r)\operatorname{Var}(z),
$$
since $b$ is $(3+2r)$-Lipschitz. Thus the axial variance is at least
$3/[(4+r)(3+2r)]$. Given $z$, the transverse coordinates are uniform on
the sphere of radius $\sqrt q$ in $\mathbb R^3$. Each has variance
$E q/3\ge1/(4+r)$ after averaging, and all mixed covariances vanish.
The least eigenvalue bound applies to every unit linear functional.
Replacing $r$ by $\kappa$ proves the claim. Equality holds at $\beta=0$.

## First block and scope

For $H=G-E_\beta G$ and any permitted first block $D_0$ containing this link,
the exterior of $D_0$ carries less information than $\mathcal E$. Therefore
$$
E_\beta[(H-\mathrm{cm}_{D_0}H)^2]
\ge E_\beta[\operatorname{Var}_\beta(G\mid\mathcal E)]
\ge \frac{3}{(4+\kappa)(3+2\kappa)}.
$$
Only one private link is required. This is an absolute estimate for a single
centered fused trace. It gives no uniform relative estimate for general row
observables or lower bound on positive-time reflected heat.

The polynomial order already appears in
[the J90 halo calculation](../j90-wilson-halo-polynomial-2026-12-04/NOTE.md), with the weaker
constant $1/[288000(1+\kappa)^2]$. The identity for $E q$ appears in
[the J38 rectangle estimate](../j38-adjoint-rectangle-height-2026-12-02/NOTE.md).
Claude’s separate one-link calculation gives exact Bessel moments.
The covariance argument above gives an explicit improved constant directly.

## Corollary for the full signed span

Use the [signed decomposition](README.md) with real coefficients $r,s$.
Set $G=rX+sY$, $H=G-E_\beta G$, $u=\tau(B)$ and
$M=\mathrm{cm}_{D_0}H$. Assume $D_0$ contains both private links and
excludes all spatial links of the target row. Let $\mathcal D$ be its exterior.
At fixed $B$, the linear functional of $A$ giving $G$ has
squared coefficient length
$$
L_B=(r+s)^2u^2+(r-s)^2(1-u^2).
$$
Indeed its scalar coefficient is $(r+s)u$ and its vector coefficient is
$-(r-s)\operatorname{Im}B$. The private link maps orthogonally to $A$.

In either one-link conditional, the **uncentered** second moment along
any unit direction lies in $[1/(4+\kappa),(1+\kappa)/(4+\kappa)]$.
For the lower bound, the transverse moments were computed above. The axial
second moment is at least $1/4$ because tilting the even observable $z^2$
amounts to weighting Haar by $\cosh(|h|z)$. Both functions increase in
$|z|$ and therefore have nonnegative covariance by the independent-copy
identity. Mixed moments vanish by transverse symmetry. Summing the lower
bounds along three orthogonal complementary directions gives the upper bound.

First condition on $\mathcal E$ and apply the covariance estimate to $G$.
Then bound the remaining $u^2$ and $1-u^2$ moments by conditioning on the
exterior of the private link of $B$. Both exteriors contain $\mathcal D$,
so the tower property gives
$$
E_\beta[(H-M)^2\mid\mathcal D]
\ge \frac{3 E_\beta[L_B\mid\mathcal D]}{(4+\kappa)(3+2\kappa)}
\ge \frac{3((r+s)^2+3(r-s)^2)}{(4+\kappa)^2(3+2\kappa)}.
$$
For a relative bound keep $E_\beta L_B$ in the first inequality. The
upper second moment estimate in the $A$ conditional gives
$E_\beta H^2\le E_\beta G^2\le (1+\kappa)E_\beta L_B/(4+\kappa)$.
By conditional orthogonality,
$$
\boxed{\displaystyle
E_\beta M^2\le
\left(1-\frac{3}{(1+\kappa)(3+2\kappa)}\right) E_\beta H^2.}
$$
This contracts the entire centered span at fixed $\beta$, including $r=s$.
At $\beta=0$ the conditional mean is zero and the exact loss is
$((r+s)^2+3(r-s)^2)/16$ by Haar symmetry. The retained fraction bound tends to one
as $|\beta|$ grows.

**Scope of the relative bound.** The same boxed inequality holds whenever
$D_0$ contains a specified link $U$ and $G=V\cdot U$ with an
$\mathcal E$-measurable vector $V\in L^2(\mu_\beta;\mathbb R^4)$.
Center once globally, $H=G-E_\beta G$. The two comparisons using $E_\beta L_B$
use only the conditional law of $U$ and apply verbatim with $E_\beta|V|^2$.
No second hidden link is required. In particular, every finite signed sum
of normalized loop traces each traversing this same link exactly once has
this form. The squared norm of the sum of the coefficient vectors retains
all cross terms. Homogeneity matters here. An exterior-only additive term
could have positive variance while remaining fully visible outside the block.
