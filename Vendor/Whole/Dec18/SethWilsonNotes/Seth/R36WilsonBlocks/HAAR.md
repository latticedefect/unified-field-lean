# Full Haar averaging of straight spatial Wilson holonomies

Local Lean draft, Track A, November Yang–Mills checkout `4b716a3c`. This follows [the center-flip estimate](PARITY.md).

## 1. What was proved

Let $S$ be the refreshed links, $x$ an arbitrary pinned exterior, and $E$ the corresponding conditional expectation for the full periodic four-dimensional SU(2) Wilson law. The lattice has side length $L>0$. On one time slice $t$, use every straight winding in each of the three spatial directions, based at longitudinal coordinate zero. Write $P$ for the union of those links. The $3L^2$ ordered group products form the vector $B_t$.

[The finite theorem](HMTorus.lean#L110) applies whenever $P\subseteq S$, $X=f(B_t)$ for **any continuous real-valued joint function** of the products, and $Y$ is a continuous real-valued probe supported outside $P$ with $E[Y]=0$. For $c>0$,

$$
3L^2(1-e^{-32|\beta|})^L\le c^2
\quad\Longrightarrow\quad
2E[XY]\le c(E[X^2]+E[Y^2]).
$$

Neither center parity nor a variance lower bound is required. The first mean may be subtracted by changing $f$ by a constant on the given fiber. Applying the same inequality to $-f$ gives the opposite sign.

[The block specialization](HMTorus.lean#L125) uses $S=A_i\cup A_j$, $t$ any time hit by the second mask, and $Y$ supported on its opposite spatial rim. For $h_k\ge2$, nonzero $L_{k,v}=n_{k,v} h_k$ and $n_{k,v}\to\infty$ at each fixed $k$, [volume_winding](HMTorus.lean#L153) holds for every $c>0$ and every real sequence $\beta_k$. For each $k$ and all sufficiently large $v$, the conclusion is simultaneous in $i,j,x,t,f,Y$. [The typed audit](HMAudit.lean) explicitly takes $c=15/34$ and $x$ restricted to the exterior collar.

**Derivation.** Write $H_D$ for fresh product Haar averaging on $D$ and $H_e$ for one link. Put $q=e^{-32|\beta|}$ and denote the Wilson density by $w$. With $w_e$ the product of all incident face factors set $b_e=q(H_e w_e)/w_e$. The single-link ratio bound yields $0\le b_e\le1$. All untouched factors cancel in the ratio. The [exact identity](HMCoin.lean#L91) $b_e w=q H_e w$ and product integration give [the substitution](HMRefresh.lean#L42) $E[b_e F]=q E[H_e F]$ when $e\in S$.

Within a strand $D$, no two links share a plaquette. Thus a refresh fixes every other factor $b_f$ in the strand. If $H_e F=G$ for every $e\in D$ and $D$ is nonempty, $G=H_D F$. The [induction](HMForget.lean#L51) keeps the whole remainder,

$$
E\left[F\prod_{e\in D}(1-b_e)\right]
=E[F]-(1-(1-q)^{|D|})E[G].
$$

A strand with one link replaced has product $a g b$ with $g$ fresh Haar and $a,b$ fixed. [Bi-invariance](HMLoop.lean#L206) makes the answer independent of the link chosen. Every other strand product is unchanged. This gives the common-average identity for $F=(cX-Y)^2$ even when $f$ couples all strands. Haar averages commute, so each new comparison can be applied to the previously averaged function. [Iteration](HMForget.lean#L113) uses the full Wilson weight every time. There is no independence assumption across strands. Positivity of the remainder gives

$$
E[(cX-Y)^2]\ge p\, E[H_P((cX-Y)^2)],
\qquad p=(1-(1-q)^L)^{3L^2}.
$$

$H_P X$ is constant, $H_P Y=Y$ and $E[Y]=0$. The right side is at least $p E[Y^2]$. Expanding the left side gives $2cE[XY]\le c^2 E[X^2]+(1-p) E[Y^2]$. Bernoulli's inequality gives $1-p\le 3L^2(1-q)^L$, proving the claim. At fixed $\beta$, this tends to zero.

For arbitrary $X$ violating the signed test, [winding_exclusion](HMTorus.lean#L173) proves $E[(X-W)^2]>E[X^2]/6$ for every $W=f(B_t)$ as above at sufficiently large volume. It applies the new estimate at $c=1/100$ with [the prior perturbation lemma](PMSign.lean#L150). The approximant may be chosen separately on each pinned fiber.

**Evidence.** [Source manifest](haar-modules.sha256), [Lean audit](HMAudit.lean), [verification log](haar-replay.txt) and [offline verification script](haar_replay.py). The pinned worker used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the previously verified prerequisite cache. All six modules passed kernel replay. The 38 new public theorems and five Mathlib dependencies used only standard axioms. All three typed applications passed. Three independent reviews covered the density, the joint geometry, and the block specialization. Replay from the pinned checkout with the same local cache, session and `--expect-sources ba0c75bd8877a0c83e2f26e1b66d25596758d28ac726fa8746b4bccb2ffcbfea`.

Read-only ASTERISM evidence below is labeled `local` on the public graph, Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, standard axioms `propext`, `Classical.choice`, `Quot.sound`. All five dependencies were checked under the project pins separately.

- [`MeasureTheory.measurePreserving_eval`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Pi.lean), `checked:a182bfe91c0f10348357173a27628226ef9e4c83ec644b331dc55a18e2b7b160`. Coordinate projection from a finite product of probability spaces has the corresponding marginal. Applied twice for a link.
- [`MeasureTheory.measurePreserving_mul_left`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Measure.lean), `checked:e700155c9b758b0f9b0121579999e4dc012c9d5f7c42b7554e627ed597e1627d`. Left multiplication preserves a left-invariant measure on a group with measurable multiplication.
- [`MeasureTheory.measurePreserving_mul_right`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Measure.lean), `checked:fbd5590d44990f662f147adbce9462f6d421a1c0c4c8afc41f91c31e84c594eb`. Right multiplication preserves a right-invariant measure on a group with measurable multiplication.
- [`one_add_mul_le_pow`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Ring/Pow.lean), `checked:9dbf7dec23cd16128f850e98b7429de1e9b64da81e7f6a09982e87089775f1c7`. In a linearly ordered strict ordered ring, the Bernoulli estimate holds for increments at least −2 and natural powers. Here the increment is in [−1,0].
- [`tendsto_pow_const_mul_const_pow_of_lt_one`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecificLimits/Normed.lean), `checked:59c4ba0bd18b4c62ff08ebe6d8a7018242a533a906d896e72258a64aca4397ff`. For natural k and a real number r in [0,1), the product of the kth power of n and the nth power of r tends to zero.

## 2. Which open hypothesis this removes

The single-slice straight winding sector of [the signed residual test](RSDecay.lean#L16) now includes arbitrary continuous joint functions, center-even functions and mixtures of directions. The sign holds on every exterior, including exceptional ones, against any conditionally centered opposite-rim probe. The earlier requirement that one probe negate under a collection of center flips has been removed in this sector.

## 3. What remains unproved

One fixed basepoint per straight line and one slice are used. The result does not show that general local plaquette observables, arbitrary changes of basepoint, or all quiet spatial probes admit these approximations. A global winding length grows with volume. A local path of fixed physical size can stay at fixed lattice length during the volume limit. The volume threshold can deteriorate with $|\beta|$. The full signed bound, physical contraction, independent spectral estimate, continuum construction, reconstruction and passage to all compact simple groups remain open.

## 4. Next smallest decisive question

Can one get a Haar comparison for a physical segment of $m$ separated links at a cost governed by $|\beta|/m$, instead of relying on a full Haar draw at one link? Test a distributed rotation of the ordered product, using prefix conjugation and two angular lifts of the same SU(2) element. Verify product Haar preservation and the two-sided density comparison with every incident plaquette retained. This is an unproved proposal. Even a positive answer for single paths would still require a collective bound for general rim observables.
