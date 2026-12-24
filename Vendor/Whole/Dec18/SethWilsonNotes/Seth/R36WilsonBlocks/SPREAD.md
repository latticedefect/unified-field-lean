# Distributing a rotation over a physical Wilson path

Track A local draft for the November Yang–Mills checkout at `4b716a3c`. This answers the question at the end of [the Haar checkpoint](HAAR.md) for one long straight side.

## 1. What was proved

At side length $L$ on the actual periodic four-dimensional SU(2) lattice, take any mask $S$, pinned exterior $x$ and real Wilson parameter $\beta$. Let $E$ denote normalized conditional Wilson expectation on that fiber. Take a consecutive direction-1 run of $4\le m\le L$ links in $S$ starting at any basepoint, with ordered product $P$. Let $R$ be a continuous SU(2)-valued function of all links outside this run. For continuous real $f$ on SU(2) set $X=f(PR)$. The second continuous probe $Y$ can use all links outside the run, including those used by $R$, and must have $E[Y]=0$.

[Theorem run_signed](DRCompare.lean#L112) gives

$$
0<c,\qquad \frac{32\pi^2|\beta|}{m}\le c^2
\quad\Longrightarrow\quad
2E[XY]\le c(E[X^2]+E[Y^2]).
$$

The same bound applies with $-f$. One may subtract the mean from $f$ on the given fiber. The estimate requires no variance lower bound.

**Derivation.** Write $P_i$ for the product of the first $i$ links. Replace link $U_i$ by $P_i^{-1}gP_i U_i$, using the unmodified prefix of length $i$ with numbering starting at zero. The new prefix is $g^iP_i$. [Apply these transformations last link first](DRPath.lean#L113), so the multiplier at each link depends only on earlier coordinates. Each [one-link change of variables](DRShear.lean#L33) preserves Haar on the refreshed links.

For fixed target rotation $r$, conjugate it to diagonal angle $\theta\in[0,2\pi]$. Put $x_+=\theta/m$ and $x_-=(2\pi-\theta)/m$. The roots $g_+,g_-$ use angles $x_+,-x_-$ in that common basis. Both $m$th powers equal $r$. Taking $p=\sin(x_-)/(\sin(x_+)+\sin(x_-))$ gives

$$
p g_+ + (1-p)g_-=aI,\qquad
0\le1-a\le 2\pi^2/m^2.
$$

This is [an equality of matrices](DRRoots.lean#L52), not an assertion that averaging group elements gives another group element. Each touched face contains exactly one changed link, possibly reversed. The identity is preserved under left and right multiplication and conjugate transpose. Hence the weighted average of its transformed half traces is $a$ times its original half trace. The absolute change of the averaged face action is at most $1-a$. At most $16m$ faces are touched. Convexity of the exponential yields [the pointwise density comparison](DRFace.lean#L99)

$$
p w(T_{g_+}U)+(1-p)w(T_{g_-}U)
\ge e^{-32\pi^2|\beta|/m} w(U).
$$

For $F=(cX-Y)^2$ the two transformations give exactly the same value $(c f(rPR)-Y)^2$. Integrate the comparison against that nonnegative function on the fiber. Both transformed terms return the original Wilson integral of $F$ by Haar substitution. Now [integrate in $r$](DRCompare.lean#L63). The roots need no measurable selection. Write $b=32\pi^2|\beta|/m$. Right Haar invariance and $E[Y]=0$ yield

$$
E[(cX-Y)^2]\ge e^{-b}E[Y^2],\qquad
2c E[XY]\le c^2 E[X^2]+(1-e^{-b})E[Y^2].
$$

Use $1-e^{-b}\le b\le c^2$. Equivalently the Lean proof identifies the rotation average with a fresh Haar average of any one run link and invokes [the checked variance comparison](HMVariance.lean#L14).

**Spatial rectangles.** [rectangle_signed](DRScale.lean#L59) constructs the three other sides explicitly. On the union $A_i\cup A_j$ of two temporal masks, the slice must be hit by $A_j$. A direction-1 side of length $m$ and direction-2 width $1\le d<L$ are allowed. The opposite spatial rim is outside $A_j$, so its probe cannot see the run. [physical_rectangles](DRScale.lean#L96) assumes $h_k\ge4$ eventually and $|\beta_k|/h_k\to0$. For every fixed $c>0$, eventually in $k$ the sign holds **in every compatible volume** $L=n h_k$, all $i,j,x$ and $h_k\le m\le L$. The width may equal one. At $c=15/34$, the sufficient finite bound is $m\ge(32\pi^2\cdot34^2/15^2)|\beta|$, about $1622.65|\beta|$. This constant is conservative.

If arbitrary probes violate the signed test, [rectangle_exclusion](DRScale.lean#L118) implies $E[(X-W)^2]>E[X^2]/6$ for every single such rectangle function $W$, eventually along that cutoff schedule. The stronger finite criterion at $c=1/100$ was used for this exclusion.

**Verification.** [Typed checks](DRAudit.lean) state both the finite run estimate and the $15/34$ application on the project collar. [Kernel log](spread-replay.txt), [source hashes](spread-modules.sha256), [offline replay](spread_replay.py). Pinned Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Use the prior local cache and session with `--expect-sources 0612a050af8f4087c26b5c396f47e6e02092758da2e5d3b30c6435469d620b4f`. Seven module replays, 31 new public theorems, six dependencies checked for axioms and three typed applications. Three independent reviews checked the rotation and faces, the Haar substitutions and integration order, and the physical specialization.

Public ASTERISM declarations inspected via the read-only graph had verification label `local`, Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The project versions were checked independently.

- [`Real.one_sub_sq_div_two_le_cos`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean) `checked:15a42d7220f02aaa63501a78182e6699cc4f39df0d02b7e7f541790355ae9d0e`. The quadratic lower bound on cosine holds for every real angle. Axioms listed by the graph are propext, Classical.choice, Quot.sound.
- [`Real.add_one_le_exp`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean) `checked:902e8bc68d554eb12a3a02c1e4d78edf7efe0663a38d4abec3966a41fe11b75b`. The tangent bound on the exponential holds on all of ℝ. Axioms listed by the graph are propext, Classical.choice, Quot.sound.
- [`Matrix.conjTranspose_smul`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean) `checked:c3febe76771da01c9be48d02813f0e43cc53fee839c7e2cd7e26ede80350a58d`. Conjugate transpose respects a starred scalar action under the star-module assumptions. Axioms listed by the graph are propext, Quot.sound.
- [`MeasureTheory.integral_integral_swap`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Prod.lean) `checked:c7ddadd2a444818bf29719258de81104af1bd48e5dd5ad22bebbf10284edd828`. Fubini interchange for an integrable uncurried function over two s-finite measures. Axioms listed by the graph are propext, Classical.choice, Quot.sound.
- [`MeasureTheory.integral_mul_right_eq_self`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Group/Integral.lean) `checked:bf36142e44ff68936352ff26ee93e396e9442a6bddad54e696ab9b1efa0e4a10`. Right multiplication preserves the integral under a right-invariant measure on a group with measurable multiplication. Axioms listed by the graph are propext, Classical.choice, Quot.sound.

## 2. Which previously open hypothesis this removes

The [signed residual inequality](RSDecay.lean#L16) is now proved for individual qualifying spatial rectangle functions against an arbitrary centered opposite-rim probe, even on exceptional exteriors. No loop has to wind around the lattice. The physical-size condition is explicit. All terms of the Wilson action are retained.

## 3. What remains unproved

The growth condition on $h_k$ is an assumption. The result does not establish a renormalized trajectory, a bound for a fixed small plaquette, or a bound for arbitrary sums or nonlinear functions of overlapping loops. The full operator contraction, spectral purity, continuum construction, reconstruction and extension to general compact simple groups remain open. This estimate alone is not a physical mass gap.

## 4. Next smallest decisive question

For a family of paths with a separately rotatable run on each path, does the joint Haar comparison lose only $32\pi^2|\beta|\sum_i1/m_i$ in the exponent? Test when the selected runs may share plaquettes across different paths while each rotation fixes the other products. If proved, the resulting inequality would control arbitrary joint functions for families with vanishing accumulated cost. Overlapping paths without such runs and microscopic probes require additional ideas.
