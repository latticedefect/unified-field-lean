# Joint Wilson loops and the exact end plaquette

Local Track A checkpoint at Yang–Mills checkout `4b716a3c`. This extends [the single-run comparison](SPREAD.md) under the same periodic four-dimensional SU(2) law. No continuum limit or unconditional physical spectral gap is asserted.

## 1. What was proved

Let $E$ be normalized Wilson expectation inside a mask $S$ with arbitrary exterior $x$ at real coupling $\beta$. Write $D_c(X,Y)=2E[XY]-c(E[X^2]+E[Y^2])$. All observables below are continuous. The loss for a straight run of $m$ links is $b_m=32\pi^2|\beta|/m$.

**Joint observables.** Each [route](JFData.lean#L18) has transport $U_i=P_iR_i$, where $P_i$ is a direction-1 product of $4\le m_i\le L$ consecutive links inside $S$. Changing only that run leaves $R_i$, every other $U_j$, and the opposite test $Y$ unchanged. For arbitrary real $X=f((U_i)_i)$ and $E[Y]=0$, [joint_signed](JFIter.lean#L108) gives

$$
p=\exp(-\sum_i b_{m_i}),\qquad c>0,\qquad 1-p\le c^2
\quad\Longrightarrow\quad D_c(X,Y)\le0 .
$$

Applying it with $-f$ covers both signs. For [actual spatial rectangles](JFRect.lean#L47), each lower side must have a distinct transverse coordinate in direction 2 and avoid every other upper side in that coordinate. Widths range from 1 to $L-1$. Returns may coincide, and adjacent lower sides may occur in a common plaquette. [physical_family](JFScale.lean#L58) is uniform in $n$, the exterior, and every such family with at most $K_k$ paths at $L=nh_k$ when $m_i\ge h_k\ge4$ eventually and $K_k|\beta_k|/h_k\to0$. The start slices must be hit by mask $j$, and $Y$ is centered on the union and supported on the opposite spatial rim. [family_exclusion](JFScale.lean#L84) rules out approximating a strict $15/34$ violator by any such joint probe within relative squared error $1/6$.

**Proof.** At each step [rotate one coordinate](JFIter.lean#L17) while fixing the others. Apply [spread_one](DRCompare.lean#L20) to the nonnegative square for the partly rotated observable. [Induction](JFIter.lean#L41) gives $p E[(c X_r-Y)^2]\le E[(cX-Y)^2]$ for every tuple $r$ of target rotations. Each step uses the complete Wilson weight. Rotations need no independence property under that law.

Allow $X_r=f(u,(r_iU_i(u))_i)$ to depend also on the field $u$ through links off the designated runs. Set $A(u)=\int f(u,r)\,dr$ with independent normalized Haar rotations. [Fubini and right invariance](JFHaar.lean#L25) give $\int E[X_r Z]\,dr=E[AZ]$ for every fixed test $Z$. Apply this with $Z=cA-Y$ in the identity

$$
(c X_r-Y)^2=(cA-Y)^2+2c(X_r-A)(cA-Y)+c^2(X_r-A)^2.
$$

The last term is nonnegative. This gives the [square comparison](JFHaar.lean#L67)

$$
E[(cX-Y)^2]\ge p E[(cA-Y)^2].
$$

This argument retains the mixed term $E[AY]$. If $f$ is a function of the transports alone, $A$ is constant and $E[Y]=0$ removes that term. Expanding gives the first result. More generally, if $D_d(cA,dY)\le0$ with $d>0$, then $E[(cA-Y)^2]\ge(1-d^2)E[Y^2]$ and [square_transfer](JFIter.lean#L132) gives $D_c(X,Y)\le0$ when $1-p(1-d^2)\le c^2$.

**Nested loops.** For width 1, consider lengths $m$ and $m+1$ with $4\le m<L$, same base, same orientation, and first $m$ links in $S$. Denote the holonomies by $W,C$, the three return sides of $W$ by $B$, and the final added plaquette by $P$. The [noncommutative cancellation](JFRect.lean#L61) is

$$
W^{-1} C=B^{-1}P B .
$$

For $X=f(W,C)$ with $f$ invariant under simultaneous conjugation define $g(q)=\int_{\mathrm{SU}(2)} f(r,rq)\,dr$. Then $g$ is a [class function](JFScale.lean#L122). The quotient $W^{-1}C$ [ignores the common run](JFRect.lean#L81), so rotating $W$ rotates both holonomies. Its [Haar average](JFScale.lean#L180) is $A=g(P)$. Replace $Y$ above by $Y+cA$ to get

$$
E[(c(X-A)-Y)^2]\ge e^{-b_m} E[Y^2].
$$

Hence [nested_detail](JFScale.lean#L280) gives $D_c(X-A,Y)\le0$ whenever $Y$ ignores the common run, $c>0$ and $1-e^{-b_m}\le c^2$. Neither centering nor an endpoint bound is needed. [physical_nested_detail](JFScale.lean#L311) specializes to the actual masks and opposite rim for any fixed $c>0$, all compatible volumes eventually under $|\beta_k|/h_k\to0$, $h_k\ge4$ eventually and $h_k\le m<L$. This Haar average is generally different from conditional Wilson expectation.

For the full pair the [sufficient condition](JFScale.lean#L265) is $b_m\le1/25$ and $D_{2/5}(g(P),Y)\le0$ for every continuous class function $g$ on that same fiber. The class is closed under scaling. Since $p\ge24/25$, $1-p(1-(2/5)^2)\le121/625<(15/34)^2$. Conversely every such plaquette function equals the joint probe $f(W,C)=g(W^{-1}C)$. A bound for all nested pairs thus [implies](JFScale.lean#L255) the plaquette bound at the **same** coefficient. This does not prove that $2/5$ is necessary.

**Verification.** [Lean applications](JFAudit.lean), [kernel replay log](joint-replay.txt), [hashes](joint-modules.sha256), [offline runner](joint_replay.py). Pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Reuse the earlier verified local cache with `--expect-sources 2649d4da418bfcb51ba8174eed93d18825a9978da9c3b5fdf132737cc20204e4`. Five modules passed kernel replay, with 25 new public theorem reports, eight dependency reports and four typed applications. All 33 reports list only `propext`, `Classical.choice`, `Quot.sound`. Three independent reviews checked the product Haar argument, the actual mask and plaquette geometry, and the distinction between sufficient and necessary constants.

**Public research.** Read-only ASTERISM MCP search and inspection. No agent_guide was exposed. The closest public result, MeasureTheory.measurePreserving_pi, applies to finitely many measurable spaces, coordinate maps preserving their respective measures, and sigma-finite target measures. It makes the coordinatewise map measure preserving for the two product measures. Here the maps are right translations of SU(2) and the measures are Haar probabilities. This does not factorize the Wilson law. The records below are marked `verification: local` with the above standard axioms in ASTERISM's Lean 4.34.1 Mathlib `d13f23b7` index. The local check used the project versions instead. No accepted community match was returned for the three public queries “product Haar measure”, “integral_mul_right_eq_self”, “spectral gap”.

- [MeasureTheory.measurePreserving_pi](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Pi.lean) `checked:34762cabd518fbacee7c3ad23cc216523b9e1f2ee15c8614d240ea2f4e476865`
- [MeasureTheory.measurePreserving_eval](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Pi.lean) `checked:a182bfe91c0f10348357173a27628226ef9e4c83ec644b331dc55a18e2b7b160`
- [MeasureTheory.integral_integral_swap](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Prod.lean) `checked:c7ddadd2a444818bf29719258de81104af1bd48e5dd5ad22bebbf10284edd828`
- [MeasureTheory.integral_mul_right_eq_self](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Integral.lean) `checked:bf36142e44ff68936352ff26ee93e396e9442a6bddad54e696ab9b1efa0e4a10`
- [MeasureTheory.integral_mul_left_eq_self](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Integral.lean) `checked:571908fec4235f9be8b90ebe815683d74f5ba8028d4e33008035981ce8be15e8`
- [continuous_parametric_integral_of_continuous](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Set.lean) `checked:3e922ca07fc41e95e6b274901477635bd55ebb1330b3aa7e7c46a9e80a244429`
- [Real.add_one_le_exp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean) `checked:902e8bc68d554eb12a3a02c1e4d78edf7efe0663a38d4abec3966a41fe11b75b`

## 2. Which previously open hypothesis this removes

The [signed inequality](RSDecay.lean#L16) now holds for arbitrary joint functions of the designated rectangle family against a centered opposite test, and for the entire difference $X-g(P)$ in the nested case against any opposite test. All admissible exteriors are covered. This discharges those instances only. In particular, applying the full nested test to a quotient lift would already require a bound on the actual single plaquette.

## 3. What remains unproved

Neither a uniform estimate on the end plaquette class functions nor control of all joint microscopic and overlapping probes has been proved. The growth assumptions on the schedules have not been derived from renormalization. The full residual, physical contraction, long-time decay for the generating family, independent purity route, interacting continuum theory, reconstruction and arbitrary compact simple groups remain open.

## 4. Next smallest decisive question

On the actual neighboring-mask fiber, for $P$ on the facing slice and centered quiet opposite-rim $Y$, can every continuous class function $g(P)$ satisfy $D_{2/5}(g(P),Y)\le0$ uniformly in the volume and along refinement on the required good exteriors? Start with the law of the plaquette conjugacy class given opposite links. Seek either a lower bound on the conditional variance it retains, or an admissible counterexample. A failure at $2/5$ alone would leave the original $15/34$ target open. Do not extend the long-loop argument by counting lengths alone.
