# Independent review of the Wilson exchange projections

**PASS for the finite identities and conditional row and scale bounds.** The key open estimate is a uniform deficit relative to source variance after the chosen list. Neither the fraction removed by the patches nor a strict improvement over the prior source test is established uniformly.

## L1. Logic and normalization

I checked [the weighted square](VisibleBalance.lean) and [one exchange](VisibleCut.lean) against the [signed Wilson identity](../r35-centered-wilson-2026-12-13/CutProduct.lean). With $r=\tanh((a-a\circ\sigma)/2)$, the original point receives weight $(1+r)/2$ and its exchange receives $(1-r)/2$. Their product is $(1-r^2)/4$. The polynomial identity holds for any real $r$. In the actual application $|r|<1$. Integrating the identity uses `visible_average`, which applies odd suppression to $(X-X\circ\sigma)/2$. The quarter in `patchLoss` multiplies the half in `average`, giving exactly $E[(1-r^2)(X-X\circ\sigma)^2]/8$ under normalized two-copy Wilson probability. This equals the half-weighted squared residual.

[pass_energy](VisibleList.lean) telescopes with each loss evaluated on the current input. `pass_invariant` preserves pairings against tests fixed by every exchange. No commutation is required. The last output need only be invariant under the last exchange. The list is not identified with the orthogonal projection onto the target row. The exact pairing and Cauchy–Schwarz apply even at zero variance.

## L2. Objects and quantifiers

The exchange acts on whole pairs of [periodic SU(2) configurations](../../../lean/src/Statements.lean#L230-L290), swapping precisely the links in the specified finite set. Product Haar is exchange invariant. The weights retain both Wilson actions and the original squared partition function. Continuity and compactness justify the integral identities. The audit includes the earlier [normalized density identity](../r35-centered-wilson-2026-12-13/CutAffinity.lean).

In [VisibleTest](VisibleRow.lean), for each centered continuous probe $F$ at $s$, one finite ordered list must protect **every** continuous spatial probe at $t$ through support in the complement of each patch. The list and branch may depend on $F$. The direct input is $\Delta F$. The other input is the difference of the [one-copy predictor](../r35-centered-wilson-2026-12-13/CenterSigned.lean), whose mean is zero and whose variance is the earlier score. This distinction preserves the signed covariance. The axis-zero [row operator](../r35-centered-wilson-2026-12-13/CenterRows.lean) maps time $t$ to $s$. Its norm bound follows from the [dense row criterion](../r35-centered-wilson-2026-12-13/CenterCriterion.lean).

[visible_stride](VisibleScale.lean) assumes one $0\le c<1$ eventually in cutoff and then eventually in volume, with volume threshold allowed to depend on cutoff. The volume limsup comes first. Divergence of positive side lengths at each cutoff and $a_k p_k\to\tau>0$ recover the shortest physical lag. The theorem supplies neither the common constant nor a compatible infinite-volume state.

## L3. Falsification and limits

An empty list recovers `SourceTest` in the predictor branch. [An immediate repeat](VisibleRepeat.lean) adds zero loss and `paid_zero` excludes a gain on zero energy. If the patch contains the source support, its output on $\Delta F$ recovers the signed contrast times $\Delta F$. No uniform lower bound follows from increasing the list length. The full predictor overlap obstruction in [CenterOverlap](../r35-centered-wilson-2026-12-13/CenterOverlap.lean) concerns the earlier sufficient test. It does not rule out the new one.

Weighted orbit averaging alone is compatible with the compact U(1) photon control. No crossover, reflection-positive semigroup, [scheduled decay](../../../lean/src/YMCentre/OSGapSchedule.lean#L49-L57) or canonical status follows. No stiffness assumption, altered torus or numerical estimate enters.

## Verification

The [prior release](../r35-centered-wilson-2026-12-13/REVIEW.md) is pinned at `9071cdca789d64348e47f20a2f65d5510c188ddd`. The default `bash replay.sh` rebuilds the project sources. I checked all 254 source pins and import order on that path. The recorded run used `R35_CACHE` with the 248 verified prerequisite objects and manifest `d12a74163658612c85a0c498cd1cbc6da4113dc38f6f225c7e08dedc50b4998c`.

On December 13, 2026 a fresh single-thread offline worker compiled all six new modules from source with warnings as errors under Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each passed independent `leanchecker -v` replay, including the private quarter-average helper. The audit passed 25 typed examples and 34 public axiom reports. The only dependencies reported were `propext`, `Classical.choice` and `Quot.sound`. I found no admissions, custom axioms, native shortcuts or raised limits. The independent lease was released with idle confirmation.

| Checked file | SHA-256 |
|---|---|
| [VisibleAudit.lean](VisibleAudit.lean) | `64fbb3e5eebd13d721fbe102184e92b8f98b739a7331e1fa1f2b47d69077aa4a` |
| [replay.sh](replay.sh) | `664cfaefa808b31931f6a1b702e07a8b5356fe5725d4182db8bbb58943262a5c` |
| [replay.txt](replay.txt) | `e6cc846b5ed6158304562a7a06c406329e6c014506eb35cbe86c2aebd907f3a6` |
