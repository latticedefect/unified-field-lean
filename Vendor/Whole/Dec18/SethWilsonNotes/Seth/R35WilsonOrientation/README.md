# A polynomial lower bound for predicting the signed mixed trace

**Paper argument only.** Work on the periodic four-dimensional SU(2) Wilson lattice with $L\ge2$, $\beta\in\mathbb R$. Let $A,B$ be two spatial plaquette holonomies transported to a common site on their row. Each has a private link occurring exactly once and absent from the other loop. Write $W$ for all other links. Any connectors lie in that row and use only $W$. Set $\tau(A)=\operatorname{ReTr}(A)/2$ and

$$
Z=\tfrac12[\tau(AB)-\tau(AB^{-1})],\qquad \kappa=6|\beta|.
$$

Every square-integrable real predictor $f=f(W,\tau(A),\tau(B))$ satisfies, almost surely,

$$
\boxed{\displaystyle
\mathbb E_\beta[(Z-f)^2\mid W]\ \ge\ \frac{1}{3(2+\kappa)^2}.}
$$

For instance, use faces $(1,2)$ and $(1,3)$ based at $p$, with private links $(p,2)$ and $(p,3)$. The two links may interact through other plaquettes.

**One-link conditional.** Use unit quaternions $A=(t,\sqrt{x}\,n)$ and $B=(u,\sqrt y\,m)$, where $x=1-t^2$, $y=1-u^2$ and $n,m\in S^2$. Thus $Z=-\sqrt{xy}\,n\cdot m$. Freeze everything but the private link of $A$. Its six incident Wilson terms give $A$ density proportional to $\exp(h\cdot A)$ against uniform $S^3$, with $h=(a,b)$, $|h|\le\kappa$. Indeed each normalized trace involving the link is a unit linear functional, and the fixed left/right multiplications and possible inversion taking the link to $A$ are orthogonal. This uses the normalization in [Statements.lean](../../../lean/src/Statements.lean#L264) and the [six-staple identity](../../../lean/src/YMCentre/StrongCoupling/FourDStapleCollapse.lean#L169).

**Angular cost.** Conditional also on $t$, the density of $n$ is proportional to $e^{\sqrt{x} b\cdot n}$. Put $s=\sqrt{x}|b|$, $C(s)=s\coth s$ with $C(0)=1$. Differentiating the log normalizer $\log(\sinh s/s)$ in the tilt vector gives covariance eigenvalues $\ell'(s)$ along the axis and $\ell(s)/s$ transversely, for $\ell(s)=\coth s-1/s$. Both are at least $1/(3+s^2)$. Indeed $\ell'=s^{-2}-\sinh^{-2}s$ and $\sinh^2 s\ge s^2+s^4/3$, giving the axial bound. The transverse eigenvalue is the average of $\ell'$ on $[0,s]$. Also $(1-s^2/3)\sinh^2 s\le s^2$ since consecutive nonzero coefficients in $\sinh^2 s$ have ratio $4/((2j+1)(2j+2))\le1/3$ for $j\ge1$. Thus $C(s)^2\ge1+2s^2/3$, so each eigenvalue is at least $1/(3C(s)^2)$. All limits at zero are continuous.

**Cost of small radii.** Define $d_A=C(s)/x$. In the same one-link conditional, $t$ has density $p(t)\propto\sqrt{x}\,e^{at}\sinh(s)/s$. It vanishes at both endpoints and $d_A p$ is integrable. Integrating $(tp)'$ gives

$$
0=\mathbb E[1+at-t^2d_A],\qquad
\mathbb E[d_A]=1+\mathbb E[at+C(s)]=2+\mathbb E[h\cdot A]\le2+\kappa,
$$

using $C(s)-1=s\ell(s)=\mathbb E[\sqrt{x}\, b\cdot n\mid t]$. The same bound holds for $d_B$ with its own conditional tilt, hence for both expectations given $W$ by the tower property.

**Combine both links.** At fixed $t$ in the first conditional, $f$ and $B$ are fixed. Conditional variance therefore bounds the squared error from below by $xy/(3C(s)^2)=(y/x)/(3d_A^2)$. Exchange the roles of the links and average the two bounds after conditioning back on $W$. With $x,y>0$ almost surely, AM–GM and Jensen yield

$$
\mathbb E_\beta[(Z-f)^2\mid W]
\ge \mathbb E_\beta\!\left[\frac{1}{3d_A d_B}\,\middle|\,W\right]
\ge \frac{1}{3\,\mathbb E_\beta[(d_A+d_B)/2\mid W]^2}.
$$

This proves the bound without assuming conditional independence.

**Check at zero coupling.** At $\beta=0$, conditional on $W$, the two holonomies are independent Haar. Given their traces the two axes are independent uniform, so $Z$ has conditional mean zero and variance $xy/3$, consistent with [the centered Haar junction identity](../../../lean/src/YMCentre/Toy2D/NeutralMultiplicity.lean#L73). Each quaternion coordinate has second moment $1/4$ by symmetry. The minimum error is therefore $(3/4)^2/3=3/16$, above the bound $1/12$.

**First conditional variance increment (SC).** Write $X=\tau(AB)$ and $Y=\tau(AB^{-1})$. For real $r,s$,
$$
rX+sY=(r+s)tu+(r-s)Z.
$$
Let $H=rX+sY-\mathbb E_\beta[rX+sY]$. Suppose $D_0$ contains both private links and excludes all spatial links of the target row. Put $M=\mathbb E_\beta[H\mid\text{links outside }D_0]$. Then $M$ is a function of $W$. For $r\ne s$ we have $H-M=(r-s)(Z-f)$ with the allowed predictor $f=(M+\mathbb E_\beta[rX+sY]-(r+s)tu)/(r-s)$. Applying the bound and the tower property gives
$$
\mathbb E_\beta[(H-M)^2\mid\text{links outside }D_0]\ge \frac{(r-s)^2}{3(2+\kappa)^2}.
$$
For $r=s$ this holds by nonnegativity. Observing both separate traces then leaves exactly zero hidden component, while the SC loss can remain positive because the links outside $D_0$ alone need not determine $tu$.

Averaging gives the same absolute bound on the first (SC) increment for this family, including centered $X,Y,Z$. The [checked binary fusion identity](../j90-wilson-fused-loop-independent-2026-12-04/src/YMCentre/Reflection/WilsonLoopFusionHeat.lean#L98) concerns a connected reflection Gram on an even torus under positive-half support assumptions. The equal-time prediction bound here is a paper argument. It supplies neither a bound for all centered probes nor a rate through cutoff refinement.

[One hidden link](ONE_LINK.md) treats the distinct problem where the predictor cannot observe the hidden trace. [Scope and review](REVIEW.md) records how the two estimates fit the transfer problem.
