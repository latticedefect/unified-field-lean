# Plaquette class functions under the four-dimensional Wilson law

Local Track A checkpoint at Yang–Mills checkout `4b716a3c`. This follows [the exact end-plaquette reduction](JOINT.md). All bounds below apply to actual conditional Wilson expectations with the full action and arbitrary pinned exterior.

## 1. What was proved

Take a periodic four-dimensional SU(2) lattice of side $L\ge2$. Let $E$ be conditional Wilson expectation in a mask $S$, with real parameter $\beta$ and fixed exterior $x$. At $z$, let $P$ be the oriented $1,2$ plaquette. Assume $e=(z,1)\in S$ and the opposite continuous real test $Y$ ignores $e$. For any continuous real class function $g$ put $X=g(P)$.

Choose an integer $N>0$ with $N\ge1600\pi|\beta|$. Use the [piecewise linear partition](LCMesh.lean#L35) on $\theta\in[0,\pi]$ with nodes $\theta_i=i\pi/N$ and
$$
b_i(p)=\max(0,1-|N\theta(p)/\pi-i|),\qquad
\theta(p)=\arccos\left(\operatorname{Re}\operatorname{Tr}(p)/2\right),\quad 0\le i\le N.
$$
The Lean definition uses differences of two clipped linear ramps. With $dp$ normalized SU(2) Haar measure set
$$
a_i=\frac{\int b_i(p)g(p)\,dp}{\int b_i(p)\,dp},\qquad
A=\sum_i a_i b_i(P),
$$
taking $a_i=0$ on zero-mass bins. For **every** real $c$, [coarse_square](LCWilson.lean#L110) and the [normalized check](LCAudit.lean) give
$$
\boxed{E[(cX-Y)^2]\ \ge\ \frac{9801}{10000}E[(cA-Y)^2].}
$$
There is no smoothness or supremum bound on $g$ beyond continuity on the compact group. Neither test has to be centered here. The factor applies to the complete residual square, with its signed cross term. $A$ is built from Haar moments and need not equal a Wilson conditional mean.

**Proof.** Hold the other links fixed. The [link substitution](LCLink.lean#L37) inserts $p$ times the inverse of the remaining path on $e$. It gives the desired holonomy $p$ and sends fresh link Haar integration to Haar integration in $p$. Write $W(p)$ for the full Wilson weight after this substitution. Every incident plaquette contains the selected link once. The angle triangle inequality, invariance under conjugation and inversion, and $|\cos s-\cos t|\le |s-t|$ bound its action change by $\theta(pq^{-1})$. At most 16 terms are involved, using the earlier conservative incidence bound. All others cancel in the ratio. Thus [edge_log](LCMass.lean#L81) gives
$$
W(q)\ge e^{-16|\beta|\theta(pq^{-1})} W(p).
$$
For integrands depending only on the conjugacy class, [orbit_integral](LCOrbit.lean#L33) replaces $W$ exactly by $\bar W(p)=\int W(bpb^{-1})\,db$. The matrix diagonalization and the conjugacy of angles $t,-t$ give a representative at $\theta(p)$. Compare this representative to the diagonal representative at $\theta_i$ using the **same conjugation**. Their group distance is $|\theta(p)-\theta_i|$. On the support of $b_i$, the exponent is at most $16|\beta|\pi/N\le1/100$. The bound $1-t\le e^{-t}$ gives, with $w_i=\bar W(\operatorname{diag}(e^{i\theta_i},e^{-i\theta_i}))$ and $s=99/100$,
$$
s w_i\le\bar W(p),\qquad s\bar W(p)\le w_i .
$$
The [bin inequality](LCBin.lean#L15) follows for fixed $y$ by integrating the tangent inequality for $(cg-y)^2$ at $a_i$. The linear term disappears because $\int b_i(g-a_i)=0$. If $\int b_i=0$ the nonnegative bin vanishes almost everywhere. Hence
$$
\int b_i(cg-y)^2\bar W
\ \ge\ s w_i\int b_i(ca_i-y)^2
\ \ge\ s^2\int b_i(ca_i-y)^2\bar W .
$$
Sum and use [convexity for the partition](LCFan.lean#L31). For $y=Y(u)$, this holds at every configuration $u$ of the other links. Haar refresh on $S$ absorbs a preceding refresh on $\{e\}$ since $e\in S$. This proves the full weighted comparison. The positive fiber mass cancels in normalization.

**An unconditional bound on the common kernel of the moments.** If all $N+1$ Haar moments $\int b_i g$ vanish, then $A=0$. At $c=1/7$, $1-s^2=199/10000 < c^2$. Expanding the square gives [class_tail](LCScale.lean#L224)
$$
2 E[XY]\le \tfrac17 (E[X^2]+E[Y^2]).
$$
Changing the sign of $g$ gives the other direction. For the nested rectangles $W_m,W_{m+1}$ of width one with $4\le m<L$ and $X=f(W_m,W_{m+1})$, let $f$ be invariant under simultaneous conjugation and let $g(q)=\int f(r,rq)\,dr$. Assume the initial run and first edge of the end plaquette are free and $Y$ ignores both. If $32\pi^2|\beta|/m\le1/25$ and all the same moments of this $g$ vanish, combine the two square bounds. The retained factor is at least $(24/25)s^2$. Its deficit is $0.059104<1/16$. Thus [nested_tail](LCScale.lean#L236) gives coefficient $1/4$. Both results allow uncentered $Y$.

**The finite matrix still needed.** For $R\subseteq S$ containing $e$ and all $i$, define
$$
B_i=b_i(P),\quad Z_i=Q_R B_i-E B_i,\qquad
M_{ij}=E[B_i B_j],\quad C_{ij}=E[Z_i Z_j],
$$
where $Q_R$ is the actual conditional Wilson refresh. The [finite condition](LCScale.lean#L128) is
$$
C\preceq(9/64) M .
$$
Lean uses the unnormalized totals on both sides, a common positive scalar times these matrices. For centered $Y$ ignoring $R$, [response_cross](LCScale.lean#L90) proves $E[B_iY]=E[Z_iY]$. For any coefficient vector $a$, expand $E[((3/8)Y-\sum a_i Z_i)^2]\ge0$. The matrix inequality gives coefficient $3/8$ for $\sum a_i B_i$ against every such $Y$, including when the input matrix is singular.

Take $c=2/5$, $d=3/8$. Testing the scaled coefficients $(c/d)a_i$ gives $E[(cA-Y)^2]\ge(1-d^2)E[Y^2]$. Since $1-s^2(1-d^2)=100945/640000< c^2$, [class_from_gram](LCScale.lean#L145) supplies coefficient $2/5$ for all continuous class probes. The earlier [nested comparison](JFScale.lean#L265) now gives $15/34$.

**Scale and placement.** [physical_angles](LCScale.lean#L268) takes $N_k=\lceil1600\pi|\beta_k|\rceil+1$ and assumes $h_k\ge4$ eventually and $|\beta_k|/h_k\to0$. For each sufficiently fine cutoff it works in every compatible volume $L=nh_k$, with $h_k\le m<L$, whenever the starting time is hit by mask $B$. Take $S=A\cup B$ and $R=S\setminus\mathrm{spatialRim}(0,B,A)$, which contains $B$. The $1/4$ statement assumes zero moments only. The $15/34$ statement requires the matrix bound and centering of $Y$. No interchange of limits is used. The matrix dimension depends on coupling and is independent of volume. Its entries depend on the volume, masks and exterior.

**Verification.** [Typed applications](LCAudit.lean), [kernel log](class-replay.txt), [source hashes](class-modules.sha256), [replay runner](class_replay.py). Pinned Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. With the prior cache and reservation, replay with `--expect-sources f540aa5e9b4fbd34ad8e40c437a61cd797eeeb13d100adacfb144539d9ef4d6f`. Eight modules replayed, 37 new public theorem reports, twelve dependency reports and four typed applications. The reports contain only standard axioms. Three independent reviews checked the density change, the class averaging and the physical statements.

**Public research.** The read-only cloud MCP exposed no agent_guide. The inspected Mathlib records below report `verification: local` on Lean 4.34.1 / Mathlib `d13f23b7`. The project checker used the versions above. The direct Lipschitz input, Real.abs_cos_sub_cos_le, holds for all real x and y without further hypotheses. Its record and our local audit report propext, Classical.choice, Quot.sound. The community searches for “positive partition of unity”, “variance contraction” and “Yang Mills” returned no accepted matches. No private material was submitted.

- [Real.abs_cos_sub_cos_le](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean) `checked:47d01a262406c26b1ba238e2c7757ee30d590101ad96ef0c075672746f58b690`
- [Real.add_one_le_exp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean) `checked:902e8bc68d554eb12a3a02c1e4d78edf7efe0663a38d4abec3966a41fe11b75b`
- [Real.arccos_cos](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Trigonometric/Inverse.lean) `checked:fcfe3718bdca4ca38afc4d3b567ba6d7304f20075a76db5e2522d1f52924e7f7`
- [MeasureTheory.measurePreserving_eval](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Pi.lean) `checked:a182bfe91c0f10348357173a27628226ef9e4c83ec644b331dc55a18e2b7b160`
- [MeasureTheory.integral_integral_swap](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Prod.lean) `checked:c7ddadd2a444818bf29719258de81104af1bd48e5dd5ad22bebbf10284edd828`
- [MeasureTheory.integral_finsetSum](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) `checked:87055414ceb4b6902c12db82e091f8a7b99a04dea989fada35ab5924ed6cb9f0`
- [MeasureTheory.integral_eq_zero_iff_of_nonneg_ae](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) `checked:5559419760a69f8714ff1223860243e7916a0b7af3d526fa8e627b0118156115`
- [ContinuousMap.sum_apply](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Topology/ContinuousMap/Algebra.lean) `checked:9787485918798698a97acf12f4de0c080e5713ba7c1e0847d288fd6871043449`
- [Nat.le_ceil](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Floor/Semiring.lean) `checked:53b3938dcf39eeca6b451886cd6614df093b06981e2b2510a51e9c613cef0837`

## 2. Which previously open hypothesis this removes

The signed estimate now holds on the common kernel of the finitely many Haar moments at each coupling. It applies even for sharply concentrated continuous functions in that kernel. A uniform estimate on the response matrix would remove the need to prove a separate estimate for every class function and every centered opposite probe. A finite-dimensional quadratic inequality means all linear combinations must be controlled, including their cross terms. This does not follow by testing individual hats.

## 3. What remains unproved

The matrix bound itself is open. No volume-independent control of its entries has been assumed in either null-moment theorem. General overlapping microscopic products and the full [spatial residual](RSDecay.lean#L16) remain open. The growth assumptions do not derive a renormalization trajectory. Spectral decay for the generating family, continuum construction, reconstruction and extension beyond SU(2) still require proofs.

## 4. Next smallest decisive question

Can the actual conditional response of the angular bins at the opposite rim satisfy a volume-uniform second-moment bound on the required good exteriors? The input matrix has overlaps only between neighboring tents. A candidate stronger sufficient test is to keep the binwise squared residuals before applying convexity. That would replace the input form by a diagonal form with weights E[B_i]. Test whether the sum of E[Z_i²]/E[B_i] over positive bins is small enough, or find an admissible exterior where this trace criterion fails. Failure of the trace test alone would leave the operator inequality open.
