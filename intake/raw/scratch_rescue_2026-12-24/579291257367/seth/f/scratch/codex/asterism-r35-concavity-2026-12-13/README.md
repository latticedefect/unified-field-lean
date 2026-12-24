# R35 scalar concavity and the two-by-two bound

[Experiment 46B](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L206-L241) sampled slopes for $p=2,3,4$. The [previous Lean checkpoint](../asterism-r35-discriminant-2026-12-13/README.md) verified the sign of an auxiliary discriminant. The first-derivative argument here bypasses that discriminant. The scalar concavity theorem here covers **every real $p\ge 2$** and includes $x=0$.

For all real $m,b$, put $F_{m,b}(t)=m^2+t/2+\sqrt{t^2/4+b^2t}$. In [Full.lean](Full.lean), `R35.concaveOn_exp46b` proves concavity on $[0,\infty)$ of

$$
H(x)=F_{m,b}(x^{2/p})^{p/2}
=\left(\sqrt{F_{m,b}((x^{1/p})^2)}\right)^p .
$$

`profile_rpow_eq` proves the equality for $x\ge 0$, and `concaveOn_sqrtProfile` gives concavity in the second form. This includes $m=0$ and $b=0$.

## Why the powers preserve concavity

[Inner.lean](Inner.lean) factors the radical as $\sqrt{t(t/4+b^2)}$. Two-term Cauchy–Schwarz gives concavity of this geometric mean of nonnegative affine functions. The profile is nondecreasing and continuous on the closed ray, positive and differentiable on its interior, and nonnegative at zero.

[Lift.lean](Lift.lean) treats any concave $F$ with these properties. For $r\ge 1$, $x>0$ and $t=x^{1/r}$,

$$
\frac{d}{dx} F(x^{1/r})^r = (F(t)/t)^{r-1} F'(t).
$$

Both factors are nonnegative and nonincreasing. Indeed, $F(t)/t$ is the sum of the secant slope from zero and $F(0)/t$. Continuity supplies the endpoint. Taking $r=p/2$ proves the result using only first derivatives.

## The pointwise estimate

Let $B$ denote the [source scalar formula](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L134-L145) with absolute values and both zero clamps. For $a,b,c,d\ge 0$, [Block.lean](Block.lean) proves

$$
B(a,b,c,d)\le \sqrt{F_{B(0,b,c,d),\,\min(b,c)}(a^2)} .
$$

The inner discriminant is the squared length of $(c^2-b^2-d^2,2cd)+(a^2,2ab)$. The triangle inequality bounds the increment in its square root by the length of the second vector. Swapping $b,c$ gives the smaller coefficient. `block2x2Op_le` also handles arbitrary real inputs using $\min(|b|,|c|)$.

[Envelope.lean](Envelope.lean) connects this scalar bound to the real two-by-two action. Write $D$ for the same formula without absolute values or clamps, so $D=B$ on nonnegative entries. For all real $a,b,c,d,u,v$, `block_action_le` gives

$$
(au+bv)^2+(cu+dv)^2 \le D(a,b,c,d)^2(u^2+v^2).
$$

The proof takes the dot product of $(u^2-v^2,2uv)$ and $(a^2+c^2-b^2-d^2,2(ab+cd))$ and applies Cauchy–Schwarz. The first vector has length $u^2+v^2$. The second has squared length equal to the discriminant. The lemma `envelope_mono` shows $a\mapsto\sqrt{F_{m,b}(a^2)}$ is nondecreasing on $[0,\infty)$. This permits an upper bound for [the input `a_lp`](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1179-L1182) once independently certified.

## Varying the first entry

Fix real $p\ge2$ and $b,c,d\ge0$. With these three entries fixed, abbreviate $B(t)=B(t,b,c,d)$ and $G(t)=\sqrt{F_{B(0),\min(b,c)}(t^2)}$. For a finite set of indices with $w_i,a_i\ge0$ and $\sum_i w_i=1$, [`R35.block_lp_le`](Jensen.lean) gives $(\sum_i w_i B(a_i)^p)^{1/p}\le G((\sum_i w_i a_i^p)^{1/p})$. It applies Jensen’s inequality to $H(x)=G(x^{1/p})^p$ at the values $a_i^p$.

On any probability space, [`R35.block_integral_lp_le`](Probability.lean) assumes $a\ge0$ almost everywhere and $a^p$ integrable. It proves that $B(a)^p$ is integrable and that

$$
(\int B(a)^p\,d\mu)^{1/p}\le G((\int a^p\,d\mu)^{1/p}).
$$

Taking the $p$-th root recovers $a$ almost everywhere and supplies its measurability up to a null set. Monotonicity below one and the decreasing quotient $H(x)/x$ above one give $H(x)\le H(1)(1+x)$ on the ray. Thus $0\le B(a)^p\le H(a^p)$ has an integrable upper bound before Jensen’s inequality is applied.

## Scope and next use

The action estimate is one-sided. Equality with a matrix operator norm and the script’s other estimates require separate proofs. No Yang–Mills mass gap or other physical conclusion follows here. In particular, applying this to `main_lp` in 46B still requires matching the four entries to the intended blocks and proving the `lp_1c` bound for the first entry. The remaining term `rem_off` and its combination with `main_lp` need separate control.

## Verification and provenance

The [inner profile and block searches](ASTERISM-inner.json) and the [power lift and Jensen searches](ASTERISM-lift.json) record selected ASTERISM references and proof checks. The local service used snapshot 15 and Lean 4.34.1. Its checks cover selected supplied lemmas. The independent [YM replay](replay.txt) covers the seven full source modules on Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each module compiled under the project's strict flags and passed `leanchecker`. Each of the 25 public declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

See [the independent review](REVIEW.md) for typed applications, assumptions and scope. This is a standalone verification of the R35 packet. The canonical statements and their statuses are unchanged.

To reproduce, run the following from this directory in the November checkout with the pinned Docker image and the local Mathlib package cache available. The [replay script](replay.sh) checks the original experiment digest, acquires the YM compute lease and uses an offline container with fresh module outputs.

```sh
shasum -a 256 -c SHA256SUMS
bash replay.sh
```
