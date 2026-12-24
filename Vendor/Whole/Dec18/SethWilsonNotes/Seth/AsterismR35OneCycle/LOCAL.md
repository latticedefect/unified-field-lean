# One-link transfer under the original four-dimensional Wilson law

Let $H$ be probability Haar measure on $SU(2)$ and write
$$
t(g)=\tfrac12\operatorname{Re}\operatorname{tr}(g),\qquad
Z(a)=\int e^{a t(g)}\,dH(g),\qquad
D(\beta)=e^{6\beta}/Z(6\beta).
$$
Here $Z$ is the single-group integral `YMCentre.Toy2D.Zβ`. The ambient expectation is `StatementsV3.wilsonExpectation 2 L β`, with the original action and full finite-volume normalization.

## Uniform transfer

For $L\ge 2$, $\beta\ge 0$, fix any link $(x,\rho)$ and denote its replacement by $U[g]$. [LocalTransfer.lean](LocalTransfer.lean) proves `R35.wilson_link_upper`. If $F$ is continuous and nonnegative and every configuration $U$ satisfies $\int F(U[g])\,dH(g)\le B$, then
$$
\mathbb E_{L,\beta} F \le D(\beta) B .
$$
A bound on the product-Haar average alone does not provide this hypothesis. The displayed factor is independent of $L$. Its dependence on $\beta$ remains.

For each exterior, the canonical `fourD_link_boltzmann_collapse` writes the full weight as $w(U[g])=C\exp(a t(gV))$ with $C>0$, $V\in SU(2)$ and $a=\beta r$, $0\le r\le6$. For $a\le b$ and $t\le1$, the inequality $(b-a)(1-t)\ge0$ gives
$$
e^a e^{bt}\le e^b e^{at}.
$$
Integration and positivity of $Z$ give monotonicity of $e^a/Z(a)$. Right invariance gives $\int w(U[g])\,dH(g)=CZ(a)$. Since $a\ge0$ and $t\le1$, the weight is bounded by $Ce^a$, hence by $D(\beta)\int w(U[g])\,dH(g)$. This includes $r=0$.

Multiplying by $F(U[g])$ and integrating the link gives $\int Fw\,dH\le D(\beta)B\int w\,dH$ at that exterior. The canonical `integral_linkUpdate` integrates the difference over the original product Haar law. Continuity on compact configuration space gives numerator integrability. Dividing by the positive lattice partition function cancels the full normalization.

## Two uses

[LocalFace.lean](LocalFace.lean) proves `R35.wilson_face_local_moment`. For $\beta>0$, $p\in\{3,4\}$, any $x$ and distinct axes $\mu,\nu$, set $P(U)=\operatorname{plaquetteHolonomy}(U,x,\mu,\nu)$. Then
$$
\mathbb E_{L,\beta}
\left|\frac{e^{\beta t(P(U))}}{Z(\beta)}-1\right|^p
\le D(\beta)\,\texttt{wilsonLp1c}(\beta,p)^p .
$$
The face has the same coupling as its ambient law. Replacing the base $\mu$ link gives $P(U[g])=gR(U)$, so the single-link hypothesis follows from right invariance and [the complete character estimate](PLAQUETTE.md). This step retains both low-mode moment bounds and the polynomial tail. The centering is by the Haar spin-zero coefficient. The separate theorem `wilson_face_integrable` covers the full weighted numerator for all $p\ge0$.

[LocalOperator.lean](LocalOperator.lean) proves `R35.wilson_link_mainOff_le` conditionally. For a continuous operator norm, supply both one-cycle inputs and the actual operator split under $H$ at every frozen exterior $U$. The readings $G(U)$ and amplitudes may depend on $U$. A common budget $B\ge(\texttt{mainLp}(G(U),p)+\texttt{remOff}(G(U),p))^p$ gives $\mathbb E_{L,\beta}\|T\|^p\le D(\beta)B$. Its usefulness uniformly in volume requires the same budget across volumes.

The face calculation supplies no such split or spectral budget for a general transfer operator. A full-graph application still needs those data for its actual operator. This local moment inequality alone gives no crossover, gap or continuum result.
