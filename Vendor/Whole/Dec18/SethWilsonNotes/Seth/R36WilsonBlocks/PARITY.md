# Center flips and the signed Wilson test

November Yang–Mills checkout `4b716a3c`, Track A. Local draft following [the twist](TWIST.md) and the [boundary estimate](SUPPRESSION.md).

## 1. What was proved

Write $E$ for conditional Wilson expectation on the refreshed link set $S$ given an arbitrary exterior $x$. All four-dimensional periodic SU(2) plaquettes are retained. Set $q=\exp(-32|\beta|)$ and $r=(1-q)/(1+q)$. At any finite real $\beta$, $0\le r<1$.

[Theorem volume_readings](PMSign.lean#L209) takes arbitrary $\beta_k$, $h_k\ge2$ and $n_{k,v}\to\infty$ for each $k$, with $L=n_{k,v}h_k$ nonzero. On the union of the first two temporal masks use [the original reading](TWCylinder.lean#L295) $\chi(PQ)-\chi(P)\chi(Q)$ where $\chi$ is half the real trace and $P,Q$ wind once in spatial directions 1 and 2. Take $X,Y$ to be the readings at offsets $2h_k,h_k$ from the common base with time $-1$, each centered under $E$. For every $k$ and all sufficiently large $v$, uniformly in the base and exterior,

$$
2E[XY]\le \frac{15}{34}\big(E[X^2]+E[Y^2]\big).
$$

[The finite bound](PMSign.lean#L118) holds with $c=r^L$ once $n\ge8$. No lower variance bound is needed. The volume threshold can depend on $k$.

**Proof.** For a free link $e$, let $T_e$ multiply the link by $-I$ and put $b_e=(w-w\circ T_e)/(w+w\circ T_e)$ for the full Wilson density $w$. The two directions of the [single-link bound](RSToggle.lean#L58) give $|b_e|\le r$. Under $T_e$ the density $(1-b_e)w$ is invariant. For an odd integrand $D$, Haar substitution gives $E[D]=E[b_eD]$. The unchanged far factor cancels in $b_e$. Thus another flip sharing no plaquette with $e$ fixes $b_e$. [Iteration](PMMean.lean#L65) over $L$ such links gives a product bounded by $r^L$ without independence assumptions on the rest of the field.

If $F,G\ge0$ and every selected flip swaps them, $D=G-F$ is odd and $|D|\le G+F$. Hence $(1-r^L)E[G]\le(1+r^L)E[F]$. All $L$ links on the first direction-1 strand [share no plaquette and reverse the first reading while fixing the second](PMWire.lean#L39). With $a$ the first raw mean, take $F=(X-Y)^2$ and $G=(X+Y+2a)^2$. Then $E[G]=E[(X+Y)^2]+4a^2$. Since $1-r^L\ge0$, dropping this extra nonnegative term and expanding gives the stated bound. Finally $r^L\to0$ for fixed $\beta$.

[The multi-group bound](PMSeam.lean#L50) allows $m\le L^2$ groups of $L$ free links each, with no common plaquette within a group. The raw probe must have the same response to every individual flip within each group, and it must negate after flipping one representative of every group. The second probe must be invariant under each selected flip. Groups may overlap. Composition costs at most $mr^L$, tending to zero at fixed cutoff. [Centering](PMSign.lean#L74) is performed after checking the symmetry of the raw probes.

[Theorem volume_exclusion](PMSign.lean#L228) applies to arbitrary $X$ if $Y$ is centered and supported on the opposite spatial rim. At sufficiently large volume any violation forces $E[(X-W)^2]>E[X^2]/6$ for **every** permitted centered approximation $W$ with groups in the second mask. For the contrapositive put $D=X-W$. Use $2E[WY]\le(E[W^2]+E[Y^2])/100$, $W^2\le2X^2+2D^2$ and $2DY\le(5/2)D^2+(2/5)Y^2$. The coefficients under $6E[D^2]\le E[X^2]$ are $11/25$ and $41/100$, both below $15/34$.

**Evidence.** [Typed audit](PMAudit.lean) and [kernel log](parity-replay.txt). Pinned Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run [the local replay](parity_replay.py) from the pinned YM root with the prior verified cache, session and `--expect-sources b3e52cdd5e879c0c0ff92361d1e27990b1d5173a48a7af221770dfea467c4a77`. The [source manifest](parity-modules.sha256) covers the six modules and audit. Three separate source reviews checked the local density and composition, centering and application, and approximation threshold and quantifiers. No unreconciled objections.

Read-only ASTERISM public graph results carry verification label `local`, Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, axioms `propext`, `Classical.choice`, `Quot.sound`. They were checked separately under the project pins.

- [`MeasureTheory.MeasurePreserving.integral_comp'`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), `checked:078a753be0cb12eaa1e99b962dc0d1ec31be213b48e2e055b16e7e33a4aee896`. A measure-preserving measurable equivalence identifies the two Bochner integrals after composition. Used on product Haar measure. The Wilson weight is included in the integrand.
- [`tendsto_pow_const_mul_const_pow_of_lt_one`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecificLimits/Normed.lean), `checked:59c4ba0bd18b4c62ff08ebe6d8a7018242a533a906d896e72258a64aca4397ff`. For a natural exponent k and real r in [0,1), the product of the kth power of n and the nth power of r tends to zero.
- [`tendsto_pow_atTop_nhds_zero_of_lt_one`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecificLimits/Basic.lean), `checked:6c9123febeae899d71c6175ce541d51f43fd1e98eb82df83f904c3cdacebe3e2`. In particular for real r in [0,1), the nth power of r tends to zero.

## 2. Which open hypothesis this removes

The signed inequality is discharged for the specific two mixed winding probes that produced the fixed-box cold obstruction, including all pinned exteriors. It also holds for the described coherent odd probes and their controlled perturbations. No exterior rarity hypothesis is required for these results. Reversing the order of the two limits would invalidate the inference.

## 3. What remains unproved

[Residual](RSDecay.lean#L16) requires every admissible centered quiet spatial pair on the remaining exteriors. There is no approximation theorem here for arbitrary probes. A local plaquette or a center-even observable need not satisfy the parity conditions. The general physical-scale contraction, independent spectral bound, nontrivial continuum limit, reconstruction and extension to every compact simple group remain open.

## 4. Next smallest decisive question

Can conditional Haar averaging on a whole strand replace its two-point center average? Test whether resampling a link on a straight winding line yields a common Haar-averaged value for arbitrary functions of its holonomy, and whether the probability cost of retaining the original dependence through all $L$ positions is at most $(1-q)^L$. This would test the center-even winding sector. Short local loops have no length gain from this argument and require a separate mechanism.
