# Wilson moments of the adjacent-face residual

Use the faces, erasures and readings in [PAIR.md](PAIR.md) at $L\ge2$, $\beta>0$, three pairwise distinct directions, and $p\in\{3,4\}$. Denote the corresponding finite Wilson expectation by $\mathbb E_\beta$ and the product-Haar expectation by $\mathbb E_0$. Set
$$
H=(D_A-1)D_B,\qquad
a=\texttt{wilsonLp1c}(\beta,p),\qquad
R=\texttt{remOff}(p),\qquad
C=e^{6\beta}/Z(6\beta).
$$
Here $R$ uses the actual readings of the two faces, and $Z$ is the one-group normalization from [LOCAL.md](LOCAL.md).

## The mixed estimate

[PairScale.lean](PairScale.lean) proves that for $u,v\ge0$ and real $g$, multiplying the three squared-energy inputs to $\operatorname{lp1c}(p,s,0,u,v,g)$ by the same $M\ge0$ scales its value by $\sqrt M$, including the clamp. In particular the cubic interpolation scales by $(\sqrt M)^{1/3}(\sqrt M)^{2/3}=\sqrt M$ even at zero. The exact subtraction on this pair gives $R=\sqrt M\,a$.

Let $N=\sqrt{P_\rho H^2}$. The inner integral uses a fresh Haar value of the private $\rho$ link, so $N=\sqrt M\,|D_A-1|$. [PairApplication.lean](PairApplication.lean) combines this identity with the single-face estimates to give
$$
(\mathbb E_0 N^p)^{1/p}\le R,
\qquad
\mathbb E_\beta N^p\le C R^p.
$$
Both the Haar integrand and the full Wilson numerator are proved integrable.

## The scalar estimate

[PairTransfer.lean](PairTransfer.lean) proves a general exterior-dependent comparison. For a fixed link $i$, let $F\ge0$ and $B$ be continuous, with $B$ unchanged by replacement of $i$. Then
$$
P_i F\le B \quad\Longrightarrow\quad
\mathbb E_\beta F\le C\,\mathbb E_\beta B .
$$
This uses the one-link weight comparison at $\beta\ge0$, applied before integrating over the exterior. It preserves the Wilson law on the right.

[PairScalar.lean](PairScalar.lean) applies this comparison to the full scalar residual. Since $D_B$ is unchanged by updating the private $\mu$ link, $P_\mu |H|^p\le a^p D_B^p$. On the private $\rho$ link, the triangle inequality and the single-face Haar estimate give $P_\rho D_B^p\le(1+a)^p$. Thus the scalar numerator is integrable and
$$
\mathbb E_\beta |H|^p \le C a^p\,\mathbb E_\beta D_B^p
\le C^2 a^p(1+a)^p.
$$
The theorem `R35.Pair.wilson_scalar_remOff` writes this last bound with $a=R/\sqrt M$ using $M>1$. No independence under the interacting law is assumed. The bound is uniform in $L$ at fixed $\beta$. These statements concern the two marked scalar faces. The operator split and the spectral data for the full graph remain separate requirements.
