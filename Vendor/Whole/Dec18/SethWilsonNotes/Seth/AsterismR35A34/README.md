# A34 triangle with one incoming and one outgoing vertex

For the rooted SU(2) Wilson graph, the same coefficients now give all four projection energies, the strictly positive spin-zero subtraction and the four main plus three residual operator blocks. The proof builds on the [one-cycle estimates](../asterism-r35-one-cycle-2026-12-13/README.md).

## Scope and kernel

In [Experiment 46B][edges], take vertices $0,1,2,3,4$ with $A_2=(0,2)$. The remaining triangle is $134$. Choose the [neutral pattern][pattern] with $\tau=(0,0)$, identity permutation and signs $(-,+,+,+)$. The empty crossing selection omits edge $02$. Root at $4$ and mark chord $13$. The [triangular branch][branch] for profiles $(1,2,3,0)$ and $(1,2,2,1)$ gives $p=3$ and $4$ respectively. This packet treats the third [candidate bound][source] on Wilson SU(2). The [finite heat-kernel tables][heat], the other candidates and the remaining placements require separate checks.

Use probability Haar measure on $G=SU(2)$. At $\beta>0$ write $D(x)=\exp(\beta\,\mathrm{Re}\,\mathrm{tr}(x)/2)/Z_\beta$ with Haar integral one. Set $K(z)=\int D(x)D(z^{-1}x)\,dx$ and $\phi_k=(k+1)\widehat c_k(\beta)\chi_k$, with $k$ twice the spin. The [character identities](TriangleCharacter.lean) give the doubled edge $J_k=(k+1)\widehat c_k(\beta)^2\chi_k$ and $K=\sum_{k\ge0}J_k$.

[TriangleRoot](TriangleRoot.lean) spells out the seven edges $14,34,13,04,03,24,12$ in tree coordinates. Integrating out the two side vertices gives the [coefficient](TriangleKernel.lean)

$$
F_k(W,I,O)=\int D(x)D(y)\phi_k(xWy^{-1})K(Iy^{-1})K(Ox^{-1})\,dx\,dy .
$$

Here $W$ is the chord variable and $I,O$ are the side variables. Replacing $\phi_k$ by $D$ gives $F$. [TriangleTransfer](TriangleTransfer.lean) proves uniform convergence of the kernel series and of the positive-spin operator series. [TriangleOperator](TriangleOperator.lean) identifies the action for almost every $I$

$$
(T_W h)(I)=\int (F(W,I,O)-1)h(O)\,dO.
$$

## Four energies and the signed subtraction

Let $P_I,P_O$ denote [Haar averaging](TriangleProjection.lean) over the respective coordinates. [TriangleEnergy](TriangleEnergy.lean) computes each graph integral as an integral of a square over $W,I,O$.

| Raw reading | Kernel whose square is integrated |
|---|---|
| Total | $F_k$ |
| Joint, $A_{34}$ | $P_IP_OF_k$ |
| Incoming side retained | $P_OF_k$ |
| Outgoing side retained | $P_IF_k$ |

The [four cell energies](TriangleBlocks.lean) $m_k=(a,b,c,d)$ are the squared Haar norms of

$$
P_IP_OF_k-\delta_{k0},\quad P_I(1-P_O)F_k,\quad
(1-P_I)P_OF_k,\quad (1-P_I)(1-P_O)F_k.
$$

By [orthogonality](TrianglePythagoras.lean), the raw tuple equals $\delta_{k0}(1,1,1,1)+(a+b+c+d,a,a+c,a+b)$. The joint spin-zero reading is exactly one.

Set $\ell(z)=\int D(x)K(zx^{-1})\,dx$ and $v=\int(\ell(z)-1)^2\,dz$. The [vacuum calculation](TriangleVacuum.lean) gives $v>0$ and $m_0=(0,v,v,v^2)$. All three off-corner cells therefore have positive spin-zero energy.

The [constant corner](TriangleCorner.lean) before centering is $(k+1)\widehat c_k^3\chi_k(W)$. Even after both extra integrations, the [exponential energy](TriangleDivergence.lean) diverges at every positive shift. [TriangleSpectrum](TriangleSpectrum.lean) proves divergence for all four raw columns and proves convergence after recomputing each column with polynomial tail weights.

Write $m_k^o=b+c+d$, $s=\frac23\log(p-1)$, $w_0=1$, $w_1=e^{3s/2}$, $w_2=e^{4s}$ and $w_{n+3}=(n+4)^2(n+1)(n+2)$. Then

$$
q_g^o-\underbrace{(2v+v^2)}_{q_0^o}
=w_1m_1^o+w_2m_2^o+\sum_{n\ge0}w_{n+3}m_{n+3}^o .
$$

Removing both low modes leaves the nonnegative tail before the final clamp. The proof subtracts two readings of the same kernel and keeps every mode.

## Operator decomposition

[KernelSpace](KernelSpace.lean) splits real $L^2(G)$ isometrically into constants and the kernel of Haar integration. Write $T_{ij}(U)$ for the block of the integral operator with kernel $U$, ordering constants first. [KernelSplit](KernelSplit.lean) and [TriangleBridge](TriangleBridge.lean) give, for every $W$,

$$
T_W=
\begin{pmatrix}
T_{11}(F-1)&T_{12}(F_0)\\
T_{21}(F_0)&T_{22}(F_0)
\end{pmatrix}
+
\begin{pmatrix}
0&T_{12}(F-F_0)\\
T_{21}(F-F_0)&T_{22}(F-F_0)
\end{pmatrix}.
$$

The three main off-corner blocks have bounds $\sqrt v,\sqrt v,v$. At each $W$, the sum of the three squared residual operator norms is at most the sum of their squared $L^2$ kernel norms. The zero in the residual keeps the entire constant-to-constant response in the main block.

## Why the low modes need no moment assumptions

At fixed side variables take a continuous real field $f$ in the $k$th coefficient with the corner removed. The [reproduction identity](TriangleReproduce.lean) is
$f(x)=d\int f(t)\chi_k(x^{-1}t)\,dt$, with $d=k+1$.
Set $u=\int f^2$, $r=f^2-u$ and $R=\int r^2$. Use the two [kernels](TriangleDual.lean)

$$
C(x,y)=f(x)f(y)-\frac{u}{d}\chi_k(x^{-1}y),
\qquad
B(x,y)=d^2\int r(z)\chi_k(z^{-1}x)\chi_k(z^{-1}y)\,dz.
$$

Reproduction gives [two exact identities](TriangleGramCS.lean),
$\iint CB=R$ and $\iint C^2=u^2(1-1/d^2)$.
For $k=1,2$, the character squares are $1+\chi_2$ and $1+\chi_2+\chi_4$.
The constant integrates to zero against $r$. The remaining projections are orthogonal, so the [dual estimate](TriangleDualBound.lean) gives $\iint B^2\le d^2 R/3$.
Cauchy–Schwarz yields $R^2\le (d^2-1)u^2R/3$, including $R=0$. Therefore [the scalar fourth moment](TriangleScalarCS.lean) satisfies

$$
\int f^4 \le \frac{d^2+2}{3}u^2 .
$$

The two factors are $2$ and $11/3$. Write $U(W)=\int f(W,I,O)^2\,dI\,dO$. Applying Cauchy–Schwarz to $\int U f^2\,dW$ at each side pair and integrating in $I,O$ [retains the same factors](TriangleFourth.lean) in $\int U^2\le ((d^2+2)/3)(\int U)^2$. For higher $k$, [reproduction and Cauchy–Schwarz](TriangleOffBound.lean) give the pointwise bound with factor $d^2$ on squared norms. The [tail proof](TriangleResidual.lean) applies to the entire series.

## What the operator estimate supplies

For $\beta>0$ and $p\in\{3,4\}$ let $M_{\beta,p}$ be the sum of **mainLp** and **remOff** of the four graph readings at that $p$. In [TriangleEndpoint](TriangleEndpoint.lean), **R35.Triangle.operator_le** gives integrability and

$$
\left(\int_G \|T_W\|_{\mathrm{op}}^p\,dW\right)^{1/p}\le M_{\beta,p}.
$$

The proof supplies both the [corner input](TriangleBridge.lean) and the [off-corner input](TriangleLow.lean). Neither is an extra hypothesis. **R35.Triangle.wilson_operator_le** then takes $W$ to be one actual plaquette holonomy $U_{x,\mu\nu}$ of the four-dimensional SU(2) Wilson law. For $L\ge 2$ and $\mu\ne\nu$, it proves integrability of the weighted numerator and

$$
\mathbb E_{L,\beta} \|T_{U_{x,\mu\nu}}\|_{\mathrm{op}}^p
\le \frac{e^{6\beta}}{Z(6\beta)} M_{\beta,p}^p .
$$

The single-link comparison costs a factor independent of $L$. This evaluates one observable under the Wilson law. The seven local edge factors alone do not identify a full four-dimensional transfer operator.

The next physical test is to control the required combination of placements and crossing selections on the same Wilson law, keeping the cost of changing measure explicit. Even for this placement a finite upper bound still needs a comparison with the contraction threshold. No uniform contraction through refinement, continuum theory or mass gap follows from these local estimates.

## Reproducibility

The three author notes cover the [rooted graph](GRAPH.md), [spectral calculation](SPECTRUM.md) and [operator argument](OPERATOR.md). The ASTERISM Workbench guided lemma selection and small proof checks in Lean 4.34.1. The [graph](ASTERISM-graph.json), [spectrum](ASTERISM-spectrum.json) and [operator](ASTERISM-operator.json) records document what it tested. The YM proof check uses Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

The [independent review](REVIEW.md) and [replay log](replay.txt) cover 44 new modules. The run verified the hash-pinned prerequisite objects, compiled each new module from source and replayed it with Lean's kernel checker. [A34Audit.lean](A34Audit.lean) checks 26 typed applications and the axioms of 297 named declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. This is a checked research result in the scratch tree. The canonical Yang–Mills obligations remain unchanged.

From this directory inside the November YM checkout, verify the files and run a cold replay with the pinned YM Docker image, prepared Mathlib packages and a free project compute slot.

```sh
shasum -a 256 -c SHA256SUMS
bash replay.sh
```

[replay.sh](replay.sh) checks the source and environment hashes. With no `R35_CACHE` set it also rebuilds the project prerequisites.

[edges]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L343
[pattern]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[branch]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1327-L1334
[source]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1183
[heat]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L991
