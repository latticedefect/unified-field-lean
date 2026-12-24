# A single normalized Wilson face

[WilsonPlaquette.lean](WilsonPlaquette.lean) proves `R35.wilson_plaquette_lp1c` for every real $\beta>0$ and $p\in\{3,4\}$. The only integration variable is $V\in SU(2)$ with probability Haar measure $H$. Write $w_\beta(V)=\exp(\beta\operatorname{Re}\operatorname{tr}(V)/2)$, $Z_\beta=\int w_\beta\,dH$ and $F_\beta=|w_\beta/Z_\beta-1|$. The subtracted constant is the exact spin-zero term. By the canonical `YMCentre.Toy2D.hasSum_plaqWeight` and `aW_eq`, the normalized character coefficients are $a_k=(k+1)\widehat c_k(\beta)$, $a_0=1$, and $\chi_0=1$. This centers the signed density with respect to $H$ before taking its magnitude.

Set $s=(2/3)\log(p-1)$, $W_n=(n+4)^2(n+1)(n+2)$, and
$$
P=\sum_{n\ge0} W_n a_{n+3}^2,
\qquad v_g=e^{3s/2}a_1^2+e^{4s}a_2^2+P.
$$
The theorem gives integrability of $F_\beta^p$ and
$$
\left(\int F_\beta^p\,dH\right)^{1/p}
\le A_p := \operatorname{lp1c}(p,s,0,a_1^2,a_2^2,v_g)
= \texttt{wilsonLp1c}(\beta,p).
$$
This uses a **polynomial tail budget**. The original fully exponential series diverges for these coefficients by [WilsonCoefficient.lean](WilsonCoefficient.lean). Its replacement keeps every coefficient and both low weights.

[WilsonCharacters.lean](WilsonCharacters.lean) obtains $|\chi_k|\le k+1$ by preserving $u^2-2xuv+v^2=1$ along the Chebyshev recurrence at $x=\operatorname{Re}\operatorname{tr}(V)/2$. Orthogonality on this same Haar space gives second moments $1,1$ and fourth moments $2,3$ for $\chi_1,\chi_2$, since $\chi_1^2=\chi_0+\chi_2$ and $\chi_2^2=\chi_0+\chi_2+\chi_4$. The spin-one bound in `lp1c` uses $3\le11/3$. The proof applies `oneCycle_le` to the first two nonconstant modes, bounds the actual infinite remainder pointwise by $\sqrt P$ via `wilson_poly_evaluation`, and adds the remainder by Minkowski. The joint budget leaves exactly $P$ after both low modes are removed.

## Actual finite Wilson expectation

For $L\ge2$, any lattice site $x$ and distinct axes $\mu,\nu\in\mathrm{Fin}\,4$, take $f(U)=F_\beta(\operatorname{plaquetteHolonomy}(U,x,\mu,\nu))$. [WilsonFace.lean](WilsonFace.lean) transports both Haar bounds with `YMIRBasin.ConcreteLink.integral_plaquette` for independent links. It then uses [Gibbs.lean](Gibbs.lean) to prove integrability of the Wilson numerator and
$$
\operatorname{wilsonExpectation}(2,L,\beta,f^3)\le
A_4^3\,\frac{Z_L(4\beta)^{1/4}}{Z_L(\beta)}
$$
with $Z_L(t)=\operatorname{wilsonPartitionFunction}(2,L,t)$. This is the full interacting law at $\beta$. Only the reference product measure has been used to identify the Haar plaquette integral. The finite-volume ratio can depend on $L$.

A simpler volume-independent **paper consequence** for this one face needs no conditioning on a link. The pointwise character bounds and `wilson_residual_bound` give $F_\beta\le 2a_1+3a_2+\sqrt P$ for all $V$. Its cube bounds the expectation under any probability law, at the cost of replacing the low-mode Haar moments by suprema. No such comparison has been proved here for the full operator.

The next step for `rem_off` is to identify the three off-corner blocks of the actual transfer operator, exhibit their common coefficient vectors and projections, and prove that the resulting squared masses and tail bound control the residual action in [OffBlock.lean](OffBlock.lean). A scalar face has no such block identification. This calculation alone supplies no full-graph estimate, crossover contraction or mass gap.
