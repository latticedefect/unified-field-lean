# Testing the signed response on the three-sphere

**Paper argument for a stronger bound.** This part has no Lean verification. The replay covers the finite-link reflection estimate only. This argument follows the collaboration's projected-link calculation by Claude. It uses a weighted integration by parts test to avoid paying for a reflection at an unlikely orientation.

## The same projected observable

Take the hidden link and its outgoing transverse neighbor as in [NextNeighbor](NextNeighbor.lean). Fix the other links. Identify the varying staple with a point $S$ of the unit quaternion sphere via $h\mapsto Ah^{-1}$. This map is orthogonal in real coordinates. The other five sum to $\rho V$ with $0\le\rho\le5$ and unit $V$ (arbitrary when $\rho=0$). Use the dot product $S\cdot V=\tau(SV^{-1})$. Set $b=|\beta|>0$ and $K=6b$.

After integrating the hidden link, the conditional mean of the half trace in unit direction $B$, up to the global sign of $\beta$, is
$$
m(S)=\frac{B\cdot(\rho V+S)}{\psi(s)},\quad
s=\rho^2+1+2\rho z,\quad z=V\cdot S.
$$
Indeed the source inner product is the quaternion inner product with the inverse of the hidden group element. The tilted mean lies along the sum of the staples by rotation invariance. Its length is $u(b\sqrt s)$, where $Z(t)=\int e^{tq}\,dH$, $q$ is a unit coordinate on $S^3$, $H$ is normalized area and $u=Z'/Z$. Thus $\psi(s)=\sqrt s/u(b\sqrt s)$ with the continuous value at zero.

When the original hidden link is held fixed, the law of $S$ is $d\mu\propto e^{k\cdot S}dH$ for some $|k|\le K$. This follows from the six staples of the transverse link and the orthogonal substitution above. A bound valid for every such $k$ and every constant predictor also survives mixing these laws over the hidden link, since the loss is an expectation with the same predictor. The probe direction is fixed throughout these updates.

## Curvature bounds

Put $X=t^2$, $A(X)=t/u(t)$, $M=4+K$ and $d=3/M$. On $0\le X\le K^2$ we have
$$
4\le A\le M,\quad 0<A'\le1/6,\qquad -A''\ge\frac{1}{4M(M-1)^2}.
$$
To see this, $Z$ is even and analytic by compactness. The identity $\int\operatorname{div}(e^{tq}\nabla q)\,dH=0$ gives $t(Z-Z'')=3Z'$ because $\Delta q=-3q$. The tilted mean is positive for $t>0$ by pairing $q$ and $-q$. Since $Z''(0)=1/4$, $A$ extends analytically to $0$ with $A(0)=4$. Differentiating the quotient gives
$$
2XA'=X+4A-A^2,\quad 2Xp'=1-2(A-1)p,\quad Xw'=p^2-Aw,
\qquad p=A',\quad w=-A''.
$$
Comparing coefficients at zero gives $p(0)=1/6$, $w(0)=1/144$. A first zero of $p$ at positive $X$ would have positive derivative, which is impossible. Hence $A$ increases and the first identity gives $A\le2+\sqrt{4+X}\le M$. A first zero of $w$ is likewise impossible. The second identity now gives $1/[2(M-1)]\le p\le1/6$. Therefore $(X^M w)'\ge X^{M-1}/[4(M-1)^2]$ and integration gives the claimed bound.

Consequently $\psi(s)=A(b^2s)/b$ satisfies $\psi\le M/b$, $\psi'\le b/6$, and $-\psi''\ge C=b^3/[4M(M-1)^2]$. Also $\mathbb E_\mu[1-q^2]\ge d$ for **every** unit coordinate. Along $k$ this is $3/A(|k|^2)$ by the divergence identity. The axial second moment is at least $1/4$ since $A\ge4$, and each transverse second moment is one third of the remaining mass by symmetry. This gives the result for every direction, including $k=0$.

## A test that removes the affine term

Take $P=\mathbb E_\mu m$, so $|P|\le1$. Define $f=\psi(s)(m-P)$ and $q=B\cdot S$. Write $T$ for the trace-free Hessian on the unit three-sphere with metric $g$, and let $U=T(z^2/2)=\nabla z\otimes\nabla z-(1-z^2)g/3$. Since the Hessian of a unit coordinate is minus that coordinate times the metric, $T$ kills every affine function. Thus
$$
Tf=-4P\rho^2\psi''(s)U,\qquad |U|^2=\tfrac23(1-z^2)^2.
$$
The contraction with $U$ has constant sign. Two integrations by parts move both derivatives off $f$. For $v=\nabla(k\cdot S)$ and $a=\nabla z$ we have $\operatorname{div}U=-10za/3$. The double divergence of $e^{k\cdot S}U$, divided by $e^{k\cdot S}$, is
$$
-\tfrac{10}{3}(1-4z^2)-\tfrac{20}{3}z(a\cdot v)+(a\cdot v)^2-\tfrac13(1-z^2)|v|^2.
$$
Here the Hessian of $k\cdot S$ drops out by tracelessness. Using $|z|\sqrt{1-z^2}\le1/2$ bounds the absolute value by $D=10+10K/3+2K^2/3$. Cauchy–Schwarz and Jensen give
$$
D\|f\|_{2,\mu}\ge\tfrac83|P|\rho^2 C d^2.
$$

One integration by parts against $\nabla q$ also gives
$$
(3+K)\|f\|_{2,\mu}\ge
\mathbb E_\mu[\nabla f\cdot\nabla q]\ge d-|P|\rho b/3.
$$
If $|P|\rho\le 3d/(2b)$ the latter right hand side is at least $d/2$. Otherwise $|P|\rho^2\ge(|P|\rho)^2\ge9d^2/(4b^2)$. Using $\|f\|_2\le (M/b)\|m-P\|_2$ and optimality of the mean gives, for every constant $c$,
$$
\boxed{\ \|m-c\|_{2,\mu}\ge \frac bM
\min\left\{\frac d{2(3+K)},\frac{6C d^4}{b^2 D}\right\}.\ }
$$

This bound is positive at each $b>0$ and deteriorates only polynomially for large $b$. The case $b=0$ has zero projected mean. The estimate treats one signed direction, including interference of its axial and transverse parts. It supplies neither a comparison for an arbitrary row observable nor a uniform lower bound on accumulated loss over a fixed physical time. The step to a third link is open.
