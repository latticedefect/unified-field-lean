# The full one-cycle tail

The tail in Experiment 46B starts at twice-spin 3. The Lean index `n` starts at 0, so the twice-spin is `n+3`, the dimension is `n+4`, and the mass is `m (n+3)`. All results are in namespace `R35`.

## Result for the original weights

Let $p\ge3$, $s=(2/3)\log(p-1)$ and $w_n=\exp(s(n+3)(n+5)/2)$. Assume nonnegative masses and a convergent full series $E=\sum_{n\ge0} w_n m_{n+3}$. On a probability space assume a nonnegative almost everywhere, almost everywhere strongly measurable tail $t$ with

$$t(\omega)\le\left\|\sum_{n\ge0} f_n(\omega)\right\|,\qquad
\|f_n(\omega)\|\le(n+4)\sqrt{m_{n+3}}$$

almost everywhere, with values of $f_n$ in a complete normed additive group. Then the vector series converges absolutely almost everywhere, $t^p$ is integrable, and

$$\left(\int t^p\,d\mu\right)^{2/p}\le\tfrac23 E.$$

Use `(grossTailWeights hp).modes` for convergence and `(grossTailWeights hp).of_modes` for the sharpened estimate. The wrapper `spinTail_of_modes` relaxes the factor to one for `PositiveModes.tail_integrable` and `PositiveModes.hypercontractive`. The scalar wrapper `spinTail_bound` takes domination by the sum of all dimension costs directly. No hypercontractive estimate is an input.

The proof uses $(n+3)(n+5)\ge 15+9n$ and $p-1\ge2$ to get $w_n\ge32\cdot8^n$. Induction gives $(n+4)^2\le16\cdot2^n$, so $(n+4)^2\le b_n w_n$ with $b_n=4^{-n}/2$. For any finite set of modes, Cauchy–Schwarz bounds the sum of evaluation costs by $\sqrt{(\sum b_n)E}$. The finite bounds prove summability, and $\sum b_n=2/3$. Domination by this constant gives integrability and the moment bound, including when $E=0$.

## Evaluation and a second choice of energy

For any unitary $d\times d$ complex matrix $U$, `normalizedEntry_square` proves $\sum_{ij}|\sqrt d\,U_{ij}|^2=d^2$ by summing row norms. For vector coefficients $x_{ij}$, `unitaryMode_tail` supplies the per-mode inequality for $\sum_{ij}\sqrt d\,U_{ij}x_{ij}$ when $d=n+4$ and $\sum_{ij}\|x_{ij}\|^2\le m_{n+3}$. This is a pointwise calculation.

For any $p>0$, `polyTailWeights.of_modes` gives the same integrability conclusion and squared moment at most $\sum_n (n+4)^2(n+1)(n+2)m_{n+3}$ when that series converges. Here $b_n=1/((n+1)(n+2))$ telescopes to a total of one. This choice requires its own graph energy and budget. It cannot justify substituting a polynomial series for the exponential readings in 46B.

The actual Wilson decomposition, coefficient mass identification, convergence for the chosen energy, and the low-band and operator inputs must be supplied separately. Neither calculation implies confinement, a mass gap, or continuum control.

## Verification scope

Development order after `OneCycle` is `SpinWeights`, `WeightedTail`, `SpinTail`, `UnitaryTail`. All four compiled on the pinned Lean 4.33.1 checker with warnings as errors. A separate `#print axioms` check of both weight certificates, the four generic bounds, the gross weight lower bound, both tail wrappers and the three unitary lemmas reported only `propext`, `Classical.choice`, and `Quot.sound`. The ASTERISM record identifies Mathlib lookups and the checked arithmetic subgoal in its own environment. The enclosing packet records independent replay and review status.
