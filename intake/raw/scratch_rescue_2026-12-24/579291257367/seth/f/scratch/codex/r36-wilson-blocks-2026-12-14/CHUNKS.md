# Exponential bounds on joint Wilson path measurements

Local Track A proof draft, based on the Yang–Mills checkout at 4b716a3c. Extends [joint paths](JOINT.md) and [row predictors](FRONT.md). [Checked applications](CKAudit.lean) use the project imports. [Source hashes](chunk-modules.sha256) have SHA-256 419f949bfbccdc4db933425c89ea271ee92ba8d80d5213e7e5b409f3801a0572. The cloud was queried only on public terms.

## What was proved

Write $T$ for the unnormalized SU(2) Wilson integral on the links $S$ of a periodic four-dimensional lattice with an arbitrary pinned exterior $x$. For a run of $m$ straight direction-1 links in $S$, assume $4\le l$, $1\le k$, $kl\le m\le L$. Let $P$ be its ordered product and $f(u,y)\ge0$ continuous, depending on the configuration $u$ only outside the run when $y$ is held fixed. Put
$$B_r=T[f(u,rP)],\qquad A=T[\int f(u,y)\,dy],\quad p=\exp(-32\pi^2|\beta|/l),\quad d=(1-p)^k.$$
The integral in $y$ uses normalized Haar measure. For every $r,s$,
$$ B_s\ge(1-d)A,\qquad B_s\ge \lambda B_r,\qquad \lambda=p/(p+d).$$

**Derivation.** [Split off](CKGeometry.lean#L29) an initial segment of length $l$. Distinct edges of this run do not belong to a common plaquette, including at $m=L$. Thus [the weight and denominator for the suffix](CKMean.lean#L55) stay fixed when spreading a rotation over the prefix. The induction starts with the nonnegative test at zero chunks. For $k=j+1$, the induction hypothesis gives a nonnegative conditional remainder on the suffix after subtracting $[1-(1-p)^j]$ times the Haar average. The [shift of the test](CKMean.lean#L101) preserves this average by left invariance. Apply the [single-segment comparison](DRCompare.lean#L20) to this remainder with target $s^{-1}r$. The tower identity removes the inner expectation and gives
$$B_s\ge pB_r+(1-p-d)A.$$
[Average in $r$](CKRun.lean#L71) to get the first bound. Average instead in $s$ to get $p B_r\le(p+d)A$. Substitute this into the previous inequality using $1-p-d\ge0$ to get [the second bound](CKRun.lean#L107). No division by an event mass, independent Wilson samples or measurable choice of roots is needed.

**Joint measurements.** For $N$ [valid routes](JFData.lean#L27) a designated run must leave its own return and all other measured transports unchanged when varied. Different runs can share plaquettes. In each coordinate apply the second estimate to the same nonnegative square. [Telescoping](CKFamily.lean#L17) gives a factor $P_*=\lambda^N$. If $32\pi^2|\beta|/l\le1/2$, then $p\ge1/2$, $1-\lambda\le 2^{1-k}$, and [Bernoulli's inequality](CKScale.lean#L16) gives
$$1-P_*\le N\,2^{1-k}.$$
Thus for continuous $X$ of the measured transports alone, and $Y$ centered in the pinned law and fixed by changes to the runs, $2T(XY)\le c[T(X^2)+T(Y^2)]$ when $c>0$ and $1-P_*\le c^2$. Changing the sign of $X$ gives the opposite sign. The [rectangle theorem](CKScale.lean#L74) holds for each fixed $c>0$, eventually in refinement, simultaneously for all compatible volumes, pins and admissible placements. It assumes the chunk budget fits within $h$, the stated price bound and $K2^{-k}\to0$ for a cardinality bound $K$ independent of volume. The placement hypotheses are in the exact statement.

**Consequence for a failed sign.** Under the oriented [row hypotheses](CKScale.lean#L194) with $n\ge8$, $h\ge4$, a violation of the $15/34$ bound selects a single nonzero centered quiet row predictor $U$ before any test or family. Write $\delta=-\log((15/34)^2)/(h-3)$ and $\|F\|^2=T(F^2)$. The next row $V$ obeys $T(UV)=\|V\|^2$ and $\|U-V\|^2<\delta\|U\|^2$. For a test $W=f(u,\mathrm{pack}(u))$ with runs on that earlier row and average $Z(u)=\int f(u,v)\,dv$ over the product Haar law, the square comparison gives $P_*\|Z-V\|^2\le\|W-V\|^2$. Twice using the squared triangle inequality gives
$$ P_*\|U-Z\|^2 <4\|U-W\|^2+(2P_*+4)\delta\|U\|^2.$$
[Restricted support](CKScale.lean#L285) constructs $Z$ continuous and supported on the same chosen supplementary links disjoint from the runs. In particular these can be chosen on the earlier row. If $Z=0$, apply the square comparison to $W/2$ and add the nonnegative square $\|W/2-(U-V)\|^2$ to obtain the stronger [lower bound](CKScale.lean#L254)
$$\|U-W\|^2>[2P_*(1-\delta)-1]\|U\|^2.$$
This floor can be negative. It tends to one under $h\to\infty$ and $K2^{-k}\to0$ with the price and geometry conditions.

**Verification.** [Replay evidence](chunk-replay.txt) contains the pinned dependency preflight and final replay, excluding interactive edits. [Local runner](chunk_replay.py) compiled five modules and replayed all five with leanchecker. All 31 new theorems and 12 upstream declarations reported only subsets of propext, Classical.choice and Quot.sound. Seven applications typechecked, including the 1,024-product example. The pinned environment is Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Two separate source reviewers checked the induction, quantifiers, support and limitations. The guarded worker released its reservation. Run from the pinned Yang–Mills checkout with the verified cache and a registered session using the runner's --cache, --session and --expect-sources options.

**Public references.** The [ASTERISMS MCP](https://ai.asterisms.dev/agents) graph labels these Mathlib records checked, with verification marked local on Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. This differs from the local project. Each reports the three standard axioms above. Left and right invariance require a group with measurable multiplication and the corresponding invariant measure, with values in a real normed space. The Fubini step uses integrability under the product measure. Bernoulli's bound as indexed assumes a linearly ordered strict ordered ring and an increment at least −2.

- [MeasureTheory.integral_mul_left_eq_self](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Integral.lean) `checked:571908fec4235f9be8b90ebe815683d74f5ba8028d4e33008035981ce8be15e8`
- [MeasureTheory.integral_mul_right_eq_self](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Integral.lean) `checked:bf36142e44ff68936352ff26ee93e396e9442a6bddad54e696ab9b1efa0e4a10`
- [MeasureTheory.integral_integral_swap](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Prod.lean) `checked:c7ddadd2a444818bf29719258de81104af1bd48e5dd5ad22bebbf10284edd828`
- [one_add_mul_le_pow](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Ring/Pow.lean) `checked:9dbf7dec23cd16128f850e98b7429de1e9b64da81e7f6a09982e87089775f1c7`

## Which previously open hypothesis it removes

The joint estimate no longer needs $K|\beta|/h\to0$ when the new chunk conditions hold. The proof addresses simultaneous measurements under the actual pinned law. It proves a restriction on every violating pair, including tests with nonconstant Haar average. It leaves open whether such a pair exists.

## What remains unproved

No proof covers arbitrary quiet observables, short loops, mutually dependent returns or all row links. Unrestricted supplementary data could already encode the later predictor. The useful case requires a demonstrably smaller support. No uniform contraction on the full Wilson space, continuum construction, nontrivial continuum interaction, reconstruction or gap for all compact simple groups follows here.

## Next smallest decisive mathematical question

Can every slow predictor be approximated by a valid family with a strictly reduced supplementary subset of its own row, with quantitative error small enough for a second reduction? Test this first on short plaquette functions crossing the designated runs. The estimate above cannot be iterated without controlling the approximation errors and retaining the required support at each step.
