# R35 scalar discriminant

[The Lean theorem](R35Discriminant.lean) proves the sign of the discriminant in [experiment 46B](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L233-L236). It applies to every real $p\ge2$ and all real $a,b$.

$$
(pa^2+4(p-1)b^2)^2-\bigl(2pa\sqrt{a^2/4+b^2}\bigr)^2
=4p(p-2)a^2b^2+16(p-1)^2b^4\ge0.
$$

The factorization was already in the script. The experiment sampled positive inputs at $p=2,3,4$. Lean now checks the sign on the full stated range, including $p=2$ and $b=0$. The proof discharges the radicand sign, uses `Real.sq_sqrt`, expands by `ring` and certifies both summands by positivity. A search of the project's Lean sources and scratch files found no prior formalization of this formula.

## What the checks establish

[ASTERISM](ASTERISM.json) checked the supplied proof on snapshot 15 with Lean 4.34.1. Automatic search exhausted its attempts. Direct binder submissions failed target comparison. The successful input defines the entire universally quantified statement as the transparent proposition `R35.signCondition` and unfolds it before introducing the hypotheses. The receipt includes the exact Workbench request and selected verification fields.

The first accepted export had SHA-256 `278fb4f061544c330f2d7cbbde68573a3baaa6af356a8c46c2c84e53031ad9e3`. YM's strict compiler flagged the unused name of the premise inside the definition. Changing that single binder from `hp` to `_hp` leaves the proof and the assumption $2\le p$ intact.

The revised ASTERISM export and the [independent YM replay](replay.txt) use the same source bytes. YM used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Strict compilation and kernel replay passed. Both public declarations depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The audit applies the theorem to the original unwrapped inequality in a typed example and prints the definition and axiom dependencies. This check covers one scratch module. It leaves every canonical YM obligation unchanged.

## Replay

Run these commands from this directory in the YM checkout with the pinned local Docker image and existing package cache.

```sh
shasum -a 256 -c SHA256SUMS
bash replay.sh
```

[The script](replay.sh) acquires the YM compute lease, streams about 5.6 GiB of existing package objects into a temporary offline container, runs one strict compilation, invokes `leanchecker -v R35Discriminant`, checks the theorem and releases the lease. It uses one CPU and a 12 GiB memory cap. The external drive was unavailable as a Docker mount, so the replay separates the streamed package trees from the output directory to avoid shadowing `Qq.olean`.

## Remaining step toward concavity

For the function at lines 227–229, write $t=x^{2/p}$ and $h(x)=(m_0^2+t/2+\sqrt{t^2/4+b^2t})^{p/2}$. ASTERISM located `concaveOn_of_hasDerivWithinAt2_nonpos` (snapshot 15, `checked:e0876b68e8f7ce1ca626c91f285e993ff542b908436560fd95f37a18765b8e6d`). The pinned YM Mathlib also contains it in `Mathlib/Analysis/Convex/Deriv.lean`, lines 248–251. On the convex ray $[0,\infty)$ the outstanding inputs are continuity on the closed ray, both derivative formulas on $(0,\infty)$, and a proof that $h''\le0$ there. The scalar sign alone leaves those obligations, the pointwise matrix estimate, and all physical conclusions open.
