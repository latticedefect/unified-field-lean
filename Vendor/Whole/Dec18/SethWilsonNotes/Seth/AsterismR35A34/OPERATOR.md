# The rooted triangle operator

For the seven edges in [TriangleRoot](TriangleRoot.lean), take Haar probability on $G=SU(2)$ and use $I$ for rows and $O$ for columns. Write $F$ for `full` and $F_k$ for the coefficient with chord character of twice-spin $k$. The center of the operator is the constant kernel $1$. [TriangleOperator](TriangleOperator.lean) proves for every real $h\in L^2(G)$ and every $W$ that, for almost every $I$,

$$
(T_W h)(I)=\int_G (F(W,I,O)-1)h(O)\,dO .
$$

[KernelSpace](KernelSpace.lean) proves the two inverse identities and norm preservation for coordinates $\mathbb R\oplus\ker(\mathrm{mean})$. [KernelAction](KernelAction.lean) bounds the norm of a kernel operator by the square root of its squared kernel integral. [KernelBlocks](KernelBlocks.lean) proves that Haar projections on kernels implement the block actions on these coordinates.

## Where the cancellation enters

Let $P_I,P_O$ average their respective variables, $P=P_IP_O$, and $Q=1-P$. For any kernel $U$, the upper right, lower left and lower right kernel blocks are $(P_I-P)U$, $(P_O-P)U$ and $(1-P_I-P_O+P)U$. Their squared integrals sum to $\|QU\|_2^2$ by [KernelResidual](KernelResidual.lean).

The main term keeps $P(F-1)$ and the three other blocks of $F_0$. The residual uses the three other blocks of $F-F_0$. [KernelSplit](KernelSplit.lean) proves equality of the actions on every input, and [TriangleBridge](TriangleBridge.lean) gives the split with the graph's $q_0$ bounds. By [TriangleSeries](TriangleSeries.lean) and [TriangleTransfer](TriangleTransfer.lean), $\sum_{k\ge1}F_k=F-F_0$ uniformly in $W,I,O$ and the corresponding operator series converges in operator norm uniformly in $W$. [TriangleResidual](TriangleResidual.lean) identifies the residual bound as $\|\sum_{k\ge1}QF_k(W)\|_{L^2(I,O)}$. Thus only the three off-corner cells lose spin zero. The scalar corner contains the whole centered character series.

## The two low moments

Write $S_k(W)=\int (QF_k(W,I,O))^2\,dI\,dO$ and $m_k=\int S_k\,dW=(\mathrm{mass}\ \beta\ k).\mathrm{off}$. The exact inputs to [TriangleLow](TriangleLow.lean) are

$$
\int S_1(W)^2\,dW\le 2m_1^2,\qquad
\int S_2(W)^2\,dW\le \tfrac{11}{3}m_2^2 .
$$

At fixed $I,O$, let $f(W)=QF_k(W,I,O)$, $d=k+1$, $v=\int f^2$, $r=f^2-v$ and $R=\int r^2$. Reproduction by $\chi_k$ gives the pairing $\langle C,B\rangle=R$ for the two kernels defined in [TriangleDual](TriangleDual.lean). [TriangleGramCS](TriangleGramCS.lean) gives $\|C\|_2^2=v^2-v^2/d^2$. The centered character-square estimate in [TriangleDualBound](TriangleDualBound.lean) gives $\|B\|_2^2\le d^2 R/3$. Cauchy–Schwarz yields $R\le(d^2-1)v^2/3$, including $R=0$. [TriangleScalarCS](TriangleScalarCS.lean) therefore proves $\int f^4\le(d^2+2)v^2/3$. [TriangleFourth](TriangleFourth.lean) integrates the scalar estimate over the wing pair using Cauchy–Schwarz to obtain both displayed bounds. The scalar corner uses the character fourth moments $2$ and $3$ separately.

The pointwise bound $S_k(W)\le(k+1)^2m_k$ and weighted Cauchy–Schwarz pay for every $k=n+3$ with $w_k=(n+4)^2(n+1)(n+2)$. [TriangleCornerInput](TriangleCornerInput.lean) supplies the same tail construction for both applications. Its auxiliary mass for the previous `GrossTail` interface is $w_k m_k/\mathrm{grossWeight}(s,k)$, with $m_k$ taken from the corresponding cell or cell sum. The exponential cancels in that interface. The graph budget itself uses the polynomial high-spin weights.

## Endpoints and scope

In [TriangleEndpoint](TriangleEndpoint.lean), `R35.Triangle.operator_le` proves integrability of $\|T_W\|^p$ and

$$
\left(\int \|T_W\|^p\,dW\right)^{1/p} \le A,
\quad A=g.\mathrm{mainLp}(p)+g.\mathrm{remOff}(p),
\quad g=\mathrm{readings}(\beta,p)
$$

for every $\beta>0$ and $p\in\{3,4\}$. The geometry fixes the empty crossing selection. The theorem has no external operator or moment assumptions.

`R35.Triangle.wilson_operator_le` evaluates only $W$ at the holonomy of a single plaquette of the four-dimensional Wilson law. For $L\ge2$ and distinct directions it proves numerator integrability and $\mathbb E_{\beta,L}\|T_W\|^p\le e^{6\beta} A^p/Z_{6\beta}$. The graph inside $T$ retains its own Haar integrations. Identifying the entire rooted construction with a physical lattice transfer, extending to other placements or crossings, and reproducing finite-group heat-kernel tables lie outside these statements.
