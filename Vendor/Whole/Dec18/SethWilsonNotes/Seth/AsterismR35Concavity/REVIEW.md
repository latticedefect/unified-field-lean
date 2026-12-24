# Independent review of the R35 scalar concavity argument

**PASS for the scalar statements and their finite and probability-space bounds.** I reviewed the sources as a separate Codex agent who wrote none of the mathematical proofs. This scratch review changes no canonical YM status.

## Logic

[Inner](Inner.lean) writes the radical as the geometric mean of $t$ and $t/4+b^2$. Weighted Cauchy–Schwarz applies even when a weight or a factor vanishes. The proof supplies concavity, monotonicity and continuity on the closed ray, differentiability and strict positivity on the open ray, and nonnegativity at zero.

[Lift](Lift.lean) uses $r=p/2$ and $t=x^{1/r}$. For $x>0$, the derivative of $F(t)^r$ with respect to $x$ is $(F(t)/t)^{r-1}F'(t)$. Both factors are nonnegative and nonincreasing. The quotient argument uses the sign of $F(0)$, and the derivative sign uses monotonicity of $F$. Continuity covers zero. [Full](Full.lean) discharges all these hypotheses for the actual profile. The proof needs neither a derivative at zero nor a strict $p>2$ assumption. It is independent of the earlier discriminant proof.

## Exact object

[Experiment 46B](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L227-L229) uses $t=x^{2/p}$ and outer power $p/2$. The typed tests apply `R35.concaveOn_exp46b` to that expanded expression and `R35.concaveOn_sqrtProfile` to the envelope at $x^{1/p}$ raised to $p$. Both allow real $m,b$ and every real $p\ge2$ on $[0,\infty)$.

[Block](Block.lean) retains the entrywise absolute values and both zero clamps from lines 134–138. The discriminant becomes a squared planar length. The triangle inequality and interchange of the off-diagonal entries give the smaller magnitude. On the source domain $a,b,c,d\ge0$ this gives exactly $\min(b,c)$ as in lines 141–145. [Jensen](Jensen.lean) proves `R35.block_lp_le` for nonnegative weights summing to one, with nonnegative entries and just the first entry varying.

[Probability](Probability.lean) proves output integrability as part of `R35.block_integral_lp_le`. On a probability space it needs $a\ge0$ almost everywhere and integrability of $a^p$, with fixed nonnegative $b,c,d$. The argument recovers measurability up to null sets by taking the nonnegative root. It proves the bound $H(x)\le H(1)(1+x)$ on $x\ge0$ before using integral Jensen. Thus the left integral cannot pass merely by Lean's convention for a nonintegrable function.

[Envelope](Envelope.lean) proves `R35.envelope_mono`, permitting the substitution at lines 1179–1180 if `a_lp` independently bounds the first entry’s $L^p$ norm. The `lp_1c` estimate, graph data and remaining terms in that calculation still require separate certification. `R35.block_action_le` bounds the squared action on every real two-vector by the unclamped scalar formula squared times the input length squared. Equality with an operator norm and a realization for operator-valued blocks are outside this review.

## Counterexamples and scope

As a boundary check, the zero profile parameters $m=b=0$ give the identity on the nonnegative ray, ruling out strict concavity as a general conclusion. Zero entries, equal off-diagonal entries and zero weights are included. The estimates hold equally for scalar inputs from the compact U(1) control. They cannot separate that control from SU(2). There is no torus, action, stiffness, Hessian or twist hypothesis to bypass TM, TW or NU. No Wilson, crossover or mass-gap inference follows.

## Verification

The independent run of `bash replay.sh` with the YM checkout supplied as its argument exited 0 on 2026-12-13. A fresh offline container compiled all seven modules with warnings as errors under Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the YM compiler limits. Each module passed a separate `leanchecker -v` replay. Seven typed applications passed. All 25 public definitions and theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The sources contain no admissions, custom axioms, native shortcuts or raised limits. This targeted check covers the scratch chain only. The run released the compute slot.

The experiment and reviewed Lean source SHA-256 digests are pinned in [replay.sh](replay.sh) and recorded in [replay.txt](replay.txt).
