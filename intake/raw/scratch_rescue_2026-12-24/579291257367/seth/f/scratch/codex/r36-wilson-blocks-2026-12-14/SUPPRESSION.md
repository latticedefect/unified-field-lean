# Winding defects under the Wilson measure

Local Lean draft for the November Yang–Mills checkout at `4b716a3c`, Track A. This follows [the fixed-box obstruction](TWIST.md) and [the exceptional-boundary criterion](RESCUE.md). The proof uses the four-dimensional periodic SU(2) action. The mass gap remains open.

## 1. What was proved

Let $L=nh$, $n\ge 8$, $h\ge2$, with temporal masks of width $2h-1$. For a neighboring pair $i,j$, let $k$ be the block continuing past $j$ and $l$ the block continuing past $i$. Their midpoint layers $t=kh+h-1$, $s=lh+h-1$ modulo $L$ [lie outside the pair](RSPair.lean#L35). Each is refreshed by its corresponding block.

Write $X_{d,p},Y_{d,p}$ for half the real traces of the spatial winding loops in direction $d$ on the two layers, at transverse position $p$. For each of the three spatial axes fix an arbitrary pattern of real coefficients $a_{d,p}$ **before** looking at the field. Put

$$
q=e^{-32|\beta|},\quad T=\frac{2+q}{1+q},\quad
\lambda=\frac{2+T}2,\quad r=\frac{T}{\lambda}=1-\frac{q}{4+3q}.
$$

Define the [product and cutoff](RSLayer.lean#L15)

$$
S_d=\prod_{p}\left[1+\min\{1,\max\{0,a_{d,p}X_{d,p}Y_{d,p}\}\}\right],
\qquad B_d=\min\{1,S_d/\lambda^{L^2}\}.
$$

Set $g=\prod_d\sqrt{1-B_d}$ and $B=1-g^2$. Then $B\in[0,1]$ and $g$ is supported on the common exterior in the sense of dependence on links. For the **normalized conditional Wilson mean** $Q$ of either neighboring refresh, [three_axes](RSPair.lean#L280) and [rate_exact](RSDecay.lean#L227) give

$$
\forall x,\qquad Q_kB(x)\le3r^{L^2},\qquad Q_lB(x)\le3r^{L^2}.
$$

[Suppression](RSDecay.lean#L209) is uniform over admissible boxes, pairs, fixed patterns and held-fixed data once $L\ge L_0(\beta,\varepsilon)$. At fixed $\beta$ the bound goes to zero. In particular it clears $1/76$ in the [volume-first limit](RSDecay.lean#L50). Choosing $a_{d,p}=-2$ catches a [neighborhood of the explicit twisted exterior](RSDecay.lean#L166) of blocks 0 and 1 under every spatial permutation fixing time. The general estimate holds for arbitrary neighboring pairs. It does not assert that every bad exterior has been caught.

**Proof.** For a single direction, multiply one link at the beginning of each chosen line on layer $t$ by $-I$. This Haar-preserving operation changes the sign of exactly that line's trace among the factors. The other layer is fixed. Each individual flip changes the action on at most 16 incident faces by at most two units per face at unit coupling. Thus [the transformed density is at least $q$ times the original](RSToggle.lean#L57). All unaffected action factors cancel exactly.

Let $F$ be one factor of $S_d$ and $G$ the product of the other factors. If $R$ denotes the flip, $F+F\circ R\le3$, $F\ge1$, $G\ge0$, and $G\circ R=G$. For the spliced density $w$, this gives

$$q(F-1)Gw\le (2-F\circ R)G(w\circ R).$$

Changing variables on the right yields $(1+q)\int FGw\le(2+q)\int Gw$. [Iterating and dividing by the strictly positive conditional partition function](RSIntegral.lean#L38) proves $Q_k B_d\le r^{L^2}$. Exchange the two layers for $Q_l$. The time-preserving axis relabelings preserve the action and normalized conditional means. Using $B\le\sum_d B_d$ gives the two bounds. No independence of the Wilson links or windings is assumed.

**Tolerance to defects.** [Choose $m=m(\beta)>0$](RSDecay.lean#L93) with $(\lambda/2)^m\le1/2$. On any one axis, assume $a_{d,p}X_{d,p}Y_{d,p}\ge1$ outside a set of $b$ arbitrary lines with $mb\le L^2$. Then $S_d\ge 2^{L^2-b}\ge\lambda^{L^2}$, so [the combined weight is exactly one](RSDecay.lean#L128). With $a=-2$ the alignment condition is $X_{d,p}Y_{d,p}\le-1/2$.

**Verification.** The [typed audit](RSAudit.lean) checks the suppression, both conditional estimates, all spatial permutations, the defect bound and the conditional decay application. [Kernel replay](suppression-replay.txt) and [source hashes](suppression-modules.sha256) use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The source manifest digest is `89e58d9c1aa6c76d735ad74e799037b979be36ef90cf6c9dffa7e4af5eaab4d3`. Independent source reviews identified the rotated twist as a defect of the first one-axis candidate. The three-axis construction addresses it.

The public ASTERISM graph returned [MeasurePreserving.integral_comp'](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), `checked:078a753be0cb12eaa1e99b962dc0d1ec31be213b48e2e055b16e7e33a4aee896`. Its input is a measure-preserving measurable equivalence between two measure spaces, with values of the integrand in a real normed vector space. The graph records local verification on Lean 4.34.1 with `propext`, `Classical.choice`, `Quot.sound`. The pinned toolchain checked the same declaration. The newer graph name `Finset.prod_le_prod₀` was absent on the pinned version. The local argument uses the pinned `Finset.prod_le_prod` with its nonnegativity hypotheses.

## 2. Which previously open hypothesis was removed

For this explicit choice of exceptional weight, both uniform conditional costs of [RareSpatial](RCBinary.lean#L119), its support requirement and the partition identity are discharged at sufficiently large volume for every fixed cutoff. This allows an exceptional set containing the known twist. Given the remaining signed test, [rescue_from_residual](RSDecay.lean#L30) supplies RareSpatial. Together with the existing probe support, standard deviation and baseline bounds, [residual_decay](RSDecay.lean#L69) gives the factor $(16/25)^m$ for the reflected connected entries after volume and then refinement.

## 3. What remains unproved

The [residual signed estimate](RSDecay.lean#L16) must hold for all admissible pairs of centered, quiet spatial rim probes wherever all three scores are below threshold. It requires the conditional inequality $2E_x[UV]\le(15/34)E_x[U^2+V^2]$. A pattern may depend on the cutoff, box and pair. A pointwise choice after seeing the boundary is outside this theorem. Suppression weakens as $|\beta|$ grows. The large-volume threshold cannot be interchanged with refinement. The observable hypotheses, nontrivial continuum construction, reconstruction, relativistic spectrum and general compact simple groups remain separate obligations.

## 4. Next smallest decisive question

Can a bad signed rim pair be supported on a local patch with low scores on all three axes while the transverse volume grows at fixed cutoff? Test localized changes of the twist and transverse disorder before assuming that all dangerous modes require coherent full windings. If a localized failure survives, determine its conditional cost under both refreshes. A finite-box cold limit alone does not answer this question.
