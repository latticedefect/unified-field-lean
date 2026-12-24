# Signed plaquette sums under the conditional Wilson law

Track A, local proof draft. Based on the Yang–Mills project at 4b716a3c3c60c136996cde49e0e55e5993605d31 and the previous [path](CHUNKS.md) and [row](FRONT.md) results. The checkout and dependency pins were left unchanged.

## What was proved

Let $L\ge2$ be the side of a periodic four-dimensional lattice. Let $T$ integrate against the full SU(2) Wilson weight at real $\beta$ on any free links $S$ with arbitrary exterior $x$. This is the unnormalized positive integral. Write $\|f\|^2=T(f^2)$ and $\langle f,g\rangle=T(fg)$. Normalizing both sides by $T(1)$ leaves all bounds unchanged.

Let $s\subseteq S$ be the marked links. Put $\phi_q=\tfrac12\operatorname{ReTr}U_q$ for the holonomy around plaquette $q$. For arbitrary real weights $w_q$ define $X=\sum_q w_q\phi_q$ and $F_e=\sum_{q\ni e}w_q\phi_q$. If $Y$ is real continuous and independent of changes to each marked link, then
$$
\sum_{e\in s}\|F_e\|^2 \le 65 C_\beta\|X-Y\|^2,\qquad C_\beta=491520(1+|\beta|)^2.
$$
[Exact application](SLAudit.lean#L103) and [proof](SLRow.lean#L242). The constant is independent of $L$, the pins and the size and arrangement of $s$. Each square uses the full signed sum, including cancellations. The result does not lower-bound each individual coefficient.

**Proof.** Write $D=128(1+|\beta|)$, $a=1-1/D$. The [balanced diagonal rotation](SLRotate.lean#L69) by $\arccos a$ satisfies $(g+g^{-1})/2=aI$ in the matrix representation. Act on just one free link. For the Wilson weight $m$, the existing one-link spread estimate and $16|\beta|/D\le1/8$ give
$$m(gu)+m(g^{-1}u)\ge\tfrac74 m(u).$$
Choose the heavier direction $\sigma$. Its weight is at least $7m(u)/8$. Repeating at $\sigma u$ gives $m(\sigma^2u)\ge(49/32-1)m(u)=17m(u)/32$. Thus [both steps cost at most a factor of two](SLRotate.lean#L106).

If $H$ satisfies [the balanced linearity identity](SLRotate.lean#L43), then $H_j=H(\sigma^j u)$ satisfies $H_2+H_0=2aH_1$. This holds for $F_e$ by [all four positions of a link](SLRow.lean#L171), including the two inverse occurrences. A comparison function avoiding $e$ has a common value $b$ at the three points. Expanding
$$
2(1-a)H_0=(1-2a)(H_0-b)+2a(H_1-b)-(H_2-b)
$$
and applying Cauchy gives $(1-a)^2 H_0^2\le3\sum_{j=0}^2(H_j-b)^2$. Multiply by $m(u)$, use the two weight comparisons and include the other two nonnegative errors. The resulting [five terms](SLPrice.lean#L64) have fixed shifts $1,g,g^{-1},g^2,g^{-2}$. Haar invariance applies to each separately, avoiding a change of variables by a configuration-dependent shift. This proves [the one-link bound](SLWilson.lean#L37) with $6\cdot5D^2=C_\beta$.

Put $W=X-Y$ and $R_e=F_e-P_eF_e$, where $P_e$ averages just link $e$ using its exact Wilson conditional law. Since $W-R_e$ avoids $e$, $\langle R_e,W\rangle=\|R_e\|^2$. Distinct links sharing no plaquette give orthogonal residuals by [locality of the conditional average](SLMarks.lean). For pairs sharing a plaquette, use $2\langle R_e,R_b\rangle\le\|R_e\|^2+\|R_b\|^2$. The project count bounds the number of such neighbors by 64. With $J=\sum_e R_e$ and $B=\sum_e\|R_e\|^2$ this gives $\|J\|^2\le65B$. Expanding $\|65W-J\|^2\ge0$ with $\langle J,W\rangle=B$ gives $B\le65\|W\|^2$. Apply the one-link bound to each $F_e$ against $P_eF_e$ and sum. See [local_sum](SLRow.lean#L74).

**Verification.** The offline dependency check used Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The import chain is CKScale → SLRotate → SLPrice → SLWilson → SLMarks → SLRow → SLAudit. [Replay log](short-replay.txt#L308) covers preflight and the final run, omitting interactive development attempts. Five kernel replays passed. Nine typed applications and 49 axiom reports passed, covering the 38 new exported lemmas and 11 dependencies. Only propext, Classical.choice and Quot.sound appear. The [manifest](short-modules.sha256) includes the exact statements checked in [SLAudit](SLAudit.lean). Two independent source reviews were limited to these finite-volume inferences. The local [runner](short_replay.py) depends on the retained prerequisite cache. The original replay was interactive. A repeat can pin its sources with the following option.

~~~sh
python3 -B scratch/codex/r36-wilson-blocks-2026-12-14/short_replay.py --cache "$YM_PREREQUISITES" --session "$SESSION_ID" --expect-sources 6ccaf54d0b1052f573f6701e18448794336be1147b9d395a30e6dbb41058c6bb
~~~

**Public sources.** The authorized [ASTERISMS client](https://ai.asterisms.dev/agents) did not expose agent_guide. Only public mathematics was searched. Two inspected Mathlib declarations from the checked collection were used. Both carry verification marked “local” on Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 with the same three axioms. Their [real specializations](SLAudit.lean#L61) were checked again on the project pin. The graph evidence applies to the library results alone.

- [sq_sum_le_card_mul_sum_sq](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Chebyshev.lean) — checked:2f73a0224c946c797d4995162eda19f132dbf471d764864827616f50c56be5d5. For a finite set and a function into a linearly ordered semiring with IsStrictOrderedRing and ExistsAddOfLE, $(\sum f)^2\le |s|\sum f^2$. This is where support size enters recovery.
- [Real.cos_arccos](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Trigonometric/Inverse.lean) — checked:78832871c52d9f59d7620cc3ecd252bd192e6784eac6a5847e708671e015319f. For a real $x$ with $-1\le x\le1$, $\cos(\arccos x)=x$.

## Which previously open hypothesis it removes

The comparison between the energy of overlapping incident plaquette sums and the prediction error under the pinned Wilson law is now proved. It requires no independence of neighboring links or sign restriction on the weights.

For the [row consequence](SLAudit.lean#L113), let $L=nh$, $n\ge8$, $h\ge4$. Use the two project masks $A,B$ in direction 0 with indices $i,j$ satisfying the nonseparation condition and $i=j+1\bmod n$, and take $S=A\cup B$. Assume continuous real $U,V$ on the two opposite spatial rims, $U$ invariant under gauge transformations fixing all links outside $B$, $T(U)=0$ and
$$2T(UV)>\tfrac{15}{34}\big[T(U^2)+T(V^2)\big].$$
Set $\delta=-\log((15/34)^2)/(h-3)$. By the earlier row loss and covariance theorems there is a single earlier row with centered predictor $Q$, $E=\|Q\|^2>0$, and next predictor $Q'$ with $\|Q-Q'\|^2<\delta E$. The same row works for every $s$ in it and all weights. The next predictor avoids $s$. For any continuous $Z$ avoiding the marks let $d=\|Q-X-Z\|^2$. Applying the estimate with $Y=Q'-Z$ gives
$$\sum_{e\in s}\|F_e\|^2 <130C_\beta(d+\delta E).$$
When all four links of each nonzero face belong to $s$, [counting](SLRow.lean#L275) gives $\sum F_e=4X$. Hence $16\|X\|^2\le |s|\sum\|F_e\|^2$. The quadratic triangle inequality yields [the obstruction](SLRow.lean#L344)
$$4\|Q-Z\|^2\le8d+A_s(d+\delta E),\qquad A_s=65|s|C_\beta.$$
For constant $Z$, centering gives $\|Q-Z\|^2\ge E$. If $A_s\delta\le2$, [exclusion](SLRow.lean#L404) gives $d/E\ge2/(8+A_s)$. Thus a violation forces a predictor separated from every affine combination of these plaquette traces within this size bound.

## What remains unproved

No goals remain in the checked lemmas. The last bound depends on the number of marked links and on the coupling. There is no assertion that the size condition holds for a whole physical row. General nonlinear row probes can also lie outside this class. Uniform contraction in the volume limit followed by lattice refinement, continuum construction and nontriviality, reconstruction with a positive physical gap, and extension to every compact simple group remain open.

## Next smallest decisive mathematical question

For covered spatial plaquettes, can one prove or refute
$$\|X-T(X)/T(1)\|^2\le K(\beta)\sum_{e\in s}\|F_e\|^2$$
uniformly in the pins, row and volume, with $K(\beta)C_\beta/(h-3)$ sufficiently small along refinement? This asks for control of the connected covariance of the total signal. Test coherent spatial sums first. A proof would remove the support-size loss for this class. Further analysis would still be needed to control general predictors.
