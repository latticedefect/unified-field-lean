# A conditional decay bound along a sequence of Wilson tori

## 1. What was proved

[diagonal_ratio](DGDecay.lean#L84) concerns the actual SU(2) Wilson integrals on four-dimensional tori. It has no clustering, OS, continuum construction or reconstruction input. It does require the following.

* Take sides $2M_k=n_kH_k>0$, $H_k\ge 2$, dyadic strides $W_k=2^{r_k}H_k$ and $N_k=\lfloor M_k/(4W_k)\rfloor\to\infty$. The real couplings $\beta_k$ are arbitrary. Each real continuous probe $F_k$ eventually depends only on times below $SW_k$ for some fixed $S$.
* At each fixed integer $m\ge0$ assume convergence of the reflected connected Wilson Gram entry $G_k(m)$ at lag $2(m+1)W_k$ to $G(m)$. The baseline $m=0$ is a positive separation.
* Fix $a>0$. For **every** $c>1$ there are arbitrarily large $k$ for which **both** the [pinned test](FPMain.lean#L80) at $1/[2(1+a^2/4^{r_k})]$ and the bound $\mathrm{Var}_{\beta_k}(F_k)\le c^{N_k}$ hold. The entire test holds on one torus at such a $k$. It quantifies over neighboring block pairs, boundary configurations and admissible centered probes.

Then for all $j,m\ge0$,

$$0\le G(j+m)\le G(j)(1+a)^{-2m}.$$

**Proof.** Put $q=(1+a)^{-2}$. Fix $y>q$. At arbitrarily late indices use the joint hypothesis with $c=y/q$. The signed block estimate [gram_upper](WTLimit.lean#L192) at $N_k$ gives
$G_k(N_k)\le\sqrt2\,\mathrm{Var}(F_k)q^{N_k}\le\sqrt2\,y^{N_k}$.
The baseline is eventually at most $B=\max(\sqrt2,G(0)+1)$. [Periodic room](DGScale.lean#L31) permits finite reflection positivity throughout the interval. The sequence $f_i=G_k(i)/y^i$ is nonnegative and $f_{i+1}^2\le f_i f_{i+2}$. A first crossing of $B$ forces strict growth to the endpoint, a contradiction. This [argument](DGFinite.lean#L11) never divides by a Gram entry.

For fixed $m$, $G_k(m)\le By^m$ therefore holds frequently. Full convergence at that lag gives $G(m)\le By^m$, then $y\downarrow q$ gives $G(m)\le Bq^m$. Nonnegativity and the three-point inequalities pass to fixed-lag limits. If $G(i)=0$, then $G(i+1)^2\le0$. Otherwise, a ratio $G(i+1)/G(i)>q$ would force at least that ratio forever and contradict the geometric bound. The Lean proof uses the project's seq_ratio_le for this step. Iteration proves the claim. The [typed application](DGAudit.lean#L36) checks the two-sided conclusion.

**Conditional application.** For an even continuum package satisfying eventual exact alignment $2W_k a_k=\tau>0$, [support](DGSupport.lean#L34) follows from shrinking physical stencils and the horizon grows with physical volume. [Matching](DGMatch.lean#L21) subtracts the reflection error at fixed continuum points. Each positive-time generating product has a bound on the physical grid. Semigroup contraction between samples [extends it](DGGrid.lean#L28) to the schedule criterion. With a supplied OS reconstruction, [gap_of_pins](DGTransfer.lean#L43) yields $\|T(t)\psi\|\le e^{-\Delta t}\|\psi\|$ for $t\ge0$, $\psi\perp\Omega$ and $0<\Delta\le 2\log(1+a)/\tau$. The sufficient single-site version [gap_of_site](DGTransfer.lean#L61) attains the endpoint of this allowed range. This is a guaranteed rate under the hypotheses, with no claim of optimality.

**Verification.** Local scratch against YM 4b716a3c3c, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. [Source hashes](grid-modules.sha256), [additional imports](grid-deps.sha256), [audit](DGAudit.lean) and [local replay](grid-replay.txt). The replay helper checks the pinned environment and prerequisite objects. The seven new modules passed leanchecker. Six typed examples elaborated. The 23 axiom reports contain only standard Lean axioms (propext, Classical.choice, Quot.sound) or subsets. Independent source reviews covered the quantifiers, normalization, support, matching, and scope.

[ASTERISM](https://ai.asterisms.dev/agents) public graph snapshot 15, [le_of_tendsto_of_frequently](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Topology/Order/OrderClosed.lean), ID checked:51b30a278aa226b9808b127c8211f401185a9941ba0e250ac2bfdde4435c1c22. For a topological preorder with closed lower rays and an arbitrary filter, if $f\to x$ and frequently $f\le b$, then $x\le b$. The graph lists local verification on Lean 4.34.1, an untruncated statement and an incomplete inspection response. It lists the three standard axioms. No official cloud replay claimed. [Local use](DGAudit.lean#L32) was checked independently with the project's own version. No private material submitted.

## 2. Which hypothesis this removes

The raw estimate eliminates the need for an assumed decay rate for limiting Gram entries or a cutoff-uniform bound on the unsmeared variance. Good indices can depend on the allowed growth factor. The application to generating products uses frequent pins and eventual subexponential word costs. By [cost_single](DGDecay.lean#L179), subexponential growth of the configuration supremum at one site per label suffices. Diagonal convergence on one sequence does not justify exchanging the volume and refinement limits.

## 3. What remains open

No construction here supplies the pin condition on a refining large-$\beta$ trajectory. The [small-coupling result](SINGLE.md) cannot supply it. Fixed-lag convergence and variance growth still need Wilson estimates. The application assumes the even package, including pair clustering, reflection-error control and non-Gaussianity. The [conditional SU(2) theorem](DGTransfer.lean#L84) additionally needs the package rate bound, reflection/rotation compatibility, regularity and the literature implications including reconstruction and relativistic spectrum. Neither existence of this package nor extension to every compact simple group follows.

## 4. Next smallest decisive question

Can one bound the [signed pair](FPLocal.lean#L294) for the actual neighboring spatial rims, including adverse collar data, on arbitrarily late compatible boxes at one fixed positive gain $a$ as $\beta_k\to\infty$? Test the normalized ratio $2\mathbb E[UV]/(\mathbb E[U^2]+\mathbb E[V^2])$ when its denominator is positive. A violation on one box excludes that box. Excluding the frequent hypothesis for a given trajectory and gain would require failure on all sufficiently late eligible boxes. Keep the variance and pin tests on the same indices.
