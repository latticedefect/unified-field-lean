# Independent review of the three-state Wilson sweep

**PASS for the finite residual construction, conditional row criterion and scalar character bounds. A uniform residual contraction remains open.**

## 1. Algebra and signs

The [three-state calculation](CubeAlgebra.lean) assumes three strictly positive weights with unrestricted real test values. Its divisor is $2+2abc/((a+b)(b+c)(c+a))$, which is positive and invariant under cyclic permutation. The numerator $3F-K_gF$ uses the same two directional rates as [the Ward operator](../r35-wilson-ward-2026-12-13/WardBase.lean). In the equal-weight check the divisor is $9/4$ and $K_g$ is $3/2$ times the projection off constants on a three-point orbit. This gives the stated inverse on that component.

[The orbit identity](CubeOrbit.lean) uses $g^3=1$ to rotate the ordered triple $U,gU,g^{-1}U$. The pointwise formula allows arbitrary real functions. Continuity suffices for the subsequent Wilson pairings on the compact configuration space. The mean is invariant, so [the zero pairing](../r35-wilson-ward-2026-12-13/WardIdentity.lean) makes each removed component orthogonal to its own next residual.

[The sweep](CubeSweep.lean) starts with the original function. Each tail receives the projection computed by the preceding step. The sum of currents subtracts exactly the final residual. The telescoping sum of stepwise squares then agrees with [the signed gain](../r35-wilson-ward-2026-12-13/WardResidual.lean) including every ordered Gram entry. This argument needs neither pairwise orthogonality of increments nor commutation of different rotations.

## 2. Wilson objects and quantifiers

Every weight is the exponential of minus the actual [periodic Wilson action](../../../lean/src/Statements.lean#L270-L290). The real coupling is arbitrary. The translations multiply configurations on the left, link by link. The identity rotation is admissible and its three positions coincide. The definitions also allow an empty sweep. Both controls remove zero energy. Immediate repetition of the same rotation cannot remove more energy, since the preceding mean is already invariant.

[The test](CubeTest.lean) quantifies over all continuous centered probes on spatial row $s$ at axis zero. The number and order of rotations can depend on that probe. Every rotation fixes all spatial links at $t$, irrespective of the target probe. Temporal links there are unrestricted. The residual inequality and the paid-energy inequality are equivalent for any real $c$. The implication to [the Ward criterion](../r35-wilson-ward-2026-12-13/WardRow.lean) is one-way. Applying the row norm conclusion requires $c\ge 0$. The operator takes input at $t$ to output at $s$.

[Physical stride](../r35-wilson-ward-2026-12-13/WardScale.lean) additionally needs the same $c<1$ for all sufficiently fine cutoffs and all sufficiently large volumes at each such cutoff, with volumes tending to infinity at each cutoff and $a_kp_k\to\tau>0$. The inner limsup is in volume. This construction supplies explicit trials for chosen rotations. It supplies no sequence achieving that uniform inequality.

## 3. Character checks and obstructions

[The character bounds](CubeCharacter.lean) use doubled spin $k$ and half trace $-1/2$. The recurrence cycles through $1,-1,0$. The scalar factor has maximum $1/2$ for positive indices and $3/7$ for positive even indices, attained at $3$ and $6$. The vacuum index $0$ has factor one. At the quarter turn all odd characters vanish and the even ones alternate signs. Character index alone determines no elapsed physical time. The orbit theorems take a configuration satisfying $g^3=1$ as input. The scalar theorem takes a single matrix of half trace $-1/2$. No theorem here identifies the trace factor with the action of a Wilson sweep.

The three-term conjugation average fixes every function of half trace, including nonconstant centered radial tests. The audit checks the fixed-function identity and the two distinct values of $\chi_2$ after subtraction of an arbitrary constant. This control concerns conjugation. The sweep uses left translation with varying weights, so transferring a scalar bound to it requires a new comparison. The [one-link conditional identity](../../../lean/src/YMCentre/StrongCoupling/FourDStapleCollapse.lean#L215) uses $\chi_k(gV)$ and coupling $\beta r$ with $0\le r\le 6$ for $L\ge2$. It gives no uniform angular concentration for all environments.

The orbit algebra is also compatible with periodic abelian rotations of order dividing three. A gap conclusion from this algebra alone would ignore the compact photon control. Uniform energy removal, coverage of the [scheduled reflected products](../../../lean/src/YMCentre/OSGapSchedule.lean#L49-L57) and continuum reconstruction are separate obligations. No canonical status changes.

## Verification

The base is `b5ad50c58eab2f5c22f1d63fb9128654e50d42bb`. From this packet in the YM checkout, `bash replay.sh` defaults to a cold replay using prepared Mathlib packages and the pinned Docker image. The source digest and import-order checks cover all 281 modules and the audit. The recorded run used `R35_CACHE` to reuse the [276 previously verified dependencies](../r35-wilson-ward-2026-12-13/REVIEW.md). Source and object checks used the object manifest with SHA-256 `926c4d26a9ac091d53ffcba4b7dfd61949757399ffcd8f7f5bbd4288de276293` and the source pins in the script.

A fresh offline single-thread worker compiled the five new modules from source with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Warnings were fatal and implicit declaration generation disabled. The ceiling was 4,000,000 heartbeats, pending synthesis depth 3 and default instance size. No admissions, custom axioms, unsafe shortcuts or raised limits appeared. Separate `leanchecker -v` runs covered every new module including four private helpers. All 18 typed applications and 40 public `#print axioms` checks passed. Allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. Release and the final idle check succeeded.

| Checked file | SHA-256 |
|---|---|
| [CubeAudit.lean](CubeAudit.lean) | `2731eceda2a6d24dfb512e1f9a6b1553b1c9c0ebf2da0b0e542200c653e61b02` |
| [replay.sh](replay.sh) | `2b6cde28359cafde23bac36d8783459117ed851eb3f87c0618b123aee3b86f04` |
| [replay.txt](replay.txt) | `e5c3abdadfe483a093a35eb53d3bacdde5ab071ba6a3c420110bc5d332c080ae` |
