# The rooted A34 graph

## Placement in Experiment 46B

Use the [octahedron edges][edges] joining different axes, where the axis of $v$ is $\lfloor v/2\rfloor$. A triangle needs three vertices and two nonempty sides need at least two more. Among the [placements][placements] take the five vertices $A=(0,1,2,3,4)$ and $A_2=(0,2)$. The first candidate $(0,1)$ for $A_2$ leaves two vertices on the same axis, so $(0,2)$ is the first choice leaving a triangle. The [cycle branch][branch] takes the first edge of $A_{34}=(1,3,4)$, namely $13$, as the chord. Profiles $(1,2,3,0)$ and $(1,2,2,1)$ give $p=3$ and $4$, respectively, by the [profile dispatch][profiles].

In [chiral_384_patterns][pattern] choose $\tau=(0,0)$, identity permutation and signs $(-,+,+,+)$. The weights $(1,2,4,8)$ give displacements $-2,+4$ at vertices $0,2$. Thus $A_{\rm in}=\{0\}$ and $A_{\rm out}=\{2\}$. Since $\rho_*=3$, every exponent is zero. The empty crossing selection in [get_sq][source] omits just edge $02$.

The [vertex integration][integral] depends on differences $g_a g_b^{-1}$. Simultaneous right translation preserves these, so one can take $g_4=1$ in probability Haar coordinates. The rooted variables are $x=g_1$, $y=g_3$, $u=g_0$ and $v=g_2$. This dictionary comes from reading the source. The Lean theorems start at the rooted integrals below, with no hypotheses about graph readings. The source file SHA-256 is `afef08a5abe35dfbca48f1f2405eafc9dad257ee89a8ef6a40898158bf77d1eb`.

## The seven edges

Use normalized Haar on $G=SU(2)$ in every integral and $\beta>0$. In `R35.Triangle` write $D=\texttt{plaqWeight}/Z_\beta$, $\int D=1$, $d_k=k+1$ and $\phi_k=d_k\widehat c_k(\beta)\chi_k$, where $k$ is twice the spin. In [TriangleCharacter](TriangleCharacter.lean), Schur orthogonality, the Wilson eigenvalue identity and summable integration give

$$
\begin{aligned}
J_k(z)&=\int\phi_k(t)\phi_k(z^{-1}t)\,dt
=d_k\widehat c_k(\beta)^2\chi_k(z),\\
K(z)&=\int D(t)D(z^{-1}t)\,dt=\sum_{k\ge0}J_k(z).
\end{aligned}
$$

This calculation fixes the single dimension factor on a doubled edge. The Wilson series uses every $k$. The [experiment's numerical kernel][heat] uses finite subgroup tables, a heat parameter and cutoff 24. The theorem below concerns the same graph with exact SU(2) Wilson weights. The finite tables, other placements, nonzero exponents and nonempty crossing selections remain separate questions.

The four root spokes $14,34,04,24$ form a spanning tree. Put labels $W,I,O$ on $13,03,21$. Reversing the doubled edge $12$ leaves its value unchanged by `K_inv`. [TriangleRoot](TriangleRoot.lean) proves `rooted_coeff` for the single-copy tree coordinates

$$
\int_{G^4} D(x)D(y) f(xWy^{-1})\,D(u)D(uIy^{-1})\,D(v)D(vOx^{-1})\,dx\,dy\,du\,dv.
$$

Use $f=\phi_k$ to obtain $F_k$ and $f=D$ for the full kernel. Integrating $u,v$ first gives $K(Iy^{-1})$ and $K(Ox^{-1})$ by cyclicity and inversion. Set $L_1=K$ and $L_0=1$. The [projected coefficient](TriangleKernel.lean) is

$$
F_k^{io}(W,I,O)=\int D(x)D(y)\phi_k(xWy^{-1})L_i(Iy^{-1})L_o(Ox^{-1})\,dx\,dy .
$$

The flags indicate which wings remain. Because $\int K=1$, [erase_in and erase_out](TriangleProjection.lean) identify turning off a flag with Haar averaging over the corresponding label. In particular $F_k=F_k^{11}$.

## Raw graph integrals

For the same flags `rooted_graph` gives

$$
E_k^{io}=\int_{G^4} K(x)K(y)J_k(xy^{-1})
  L_i(u)L_i(uy^{-1}) L_o(v)L_o(vx^{-1})\,dx\,dy\,du\,dv .
$$

These are the [four fields](TriangleGraph.lean) of `raw β k`. Each active wing contributes exactly $\int K(t)K(tz^{-1})\,dt$, with $z=y$ for the incoming wing and $z=x$ for the outgoing wing. Each inactive wing contributes one.

| Field | Flags $io$ | Vertex set | Kernel whose square is integrated |
|---|---|---|---|
| `eTot` | $11$ | $01234$ | $F_k$ |
| `e34` | $00$ | $134$ | $P_I P_O F_k$ |
| `eIn` | $10$ | $0134$ | $P_O F_k$ |
| `eOut` | $01$ | $1234$ | $P_I F_k$ |

Here $P_I$ and $P_O$ are the two Haar averages. [graph_eq_energy and raw_energy](TriangleEnergy.lean) prove exactly

$$
E_k^{io}=\int_{G^3} F_k^{io}(W,I,O)^2\,dW\,dI\,dO .
$$

[shifted_gram](TriangleFubini.lean) expands the square and writes the second vertex pair as $(Ux,Vy)$. [contract_labels](TriangleContraction.lean) integrates $W,I,O$. The second chord is $U(xWy^{-1})V^{-1}$, so the chord integral gives $J_k(UV^{-1})$ by cyclicity, inversion and Haar translation. The other two contractions give the incoming wing at $V$ and the outgoing wing at $U$. Integrating $x,y$ last gives $K(U)K(V)$. This proves the identity simultaneously for every flag choice. At $k=0$ the jointly averaged coefficient is identically one, so `e34_j0` gives $E_0^{00}=1$. After splitting into orthogonal cells, [TriangleVacuum](TriangleVacuum.lean) gives strictly positive energy in all three off-corner cells at spin zero.

[coeff_bound](TriangleBound.lean) uses $2|\chi_k|\le \chi_k^2+1$ and orthonormality to integrate $|\chi_k|$ at cost at most one. With $b=e^\beta/Z_\beta$ the bound is $|F_k^{io}|\le |d_k\widehat c_k| b^2(1+b^2)^2$. This is the common estimate used for the polynomial weighted series in [TriangleSpectrum](TriangleSpectrum.lean). The positive exponential weight diverges in each raw column for this Wilson graph.

## Low-spin dual estimate

For continuous real $r$ let $S_jr(x)=\int r(z)\chi_j(z^{-1}x)\,dz$ and $A_j=\langle r,S_jr\rangle$. [TriangleSchur](TriangleSchur.lean) and [TriangleBessel](TriangleBessel.lean) give $\langle S_jr,S_kr\rangle=\delta_{jk} A_k/d_k$. Integrating $(r-3S_2r-5S_4r)^2\ge0$ yields $3A_2+5A_4\le\int r^2$, and $A_4\ge0$ follows from its square representation. For $\int r=0$ the identities $\chi_1^2=1+\chi_2$ and $\chi_2^2=1+\chi_2+\chi_4$ therefore give the same upper bound $\int r^2/3$ on both centered correlations.

For $B_k(x,y)=d_k^2\int r(z)\chi_k(z^{-1}x)\chi_k(z^{-1}y)\,dz$, two applications of Schur orthogonality in [TriangleGram](TriangleGram.lean) give [B_bound](TriangleDualBound.lean) for $k=1,2$ and continuous mean-zero $r$,

$$
\int B_k(x,y)^2\,dx\,dy
=d_k^2\int r(z)r(w)\chi_k(w^{-1}z)^2\,dz\,dw
\le \frac{d_k^2}{3}\int r^2 .
$$

[edges]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L343-L344
[pattern]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[integral]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L796-L872
[placements]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L904-L941
[heat]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L989
[source]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1183
[profiles]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1285-L1295
[branch]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1327-L1334
