# Independent review of Wilson triangle crossings

**PASS for the local triangle operators.** I reviewed the 40 proof modules as a separate non-author. At $\alpha=41/50$ and $0\le\beta\le3/50$, the same $2/5$ bound holds across the sixteen triangle profiles and all positive periods. On a common real $L^2$ boundary space the ordered products have bound $(2/5)^n$ even after summing their operator norms over all crossing paths. This result concerns the normalized local operators defined here.

## L1. Logic and signs

The endpoints discharge the edge and mask bounds internally. I checked the [normalization](CrossEdgeControl.lean) against the [single-group density](../asterism-r35-a34-2026-12-13/TriangleKernel.lean). The Haar mean of the half trace is zero. The exponential remainder yields $1\le Z_\beta\le 1+\beta^2$ and $|D_\beta-1|\le\beta+\beta^2$. The worst tilt costs $50/41$, so $|h_e|\le7/90=\delta$ throughout the stated interval.

For an edge $e=(a,b)$ the signed increment is $h_e=\alpha^{\varepsilon_e}(D_\beta(g_a z_e g_b^{-1})-1)$. The [expansion](CrossExpansion.lean) requires every selected crossing and allows no unselected crossing. Only the empty mask loses a vacuum term. [Haar averaging](CrossZero.lean) kills a leaf while holding the external edge values fixed. The simple oriented graph rules out one- and two-edge cycles. The [classification of triples](CrossTriples.lean) leaves at most eight triangles. Higher orders are bounded absolutely. For each mask $S$, the resulting bound is uniform in all twists. Since each nonempty support $s$ has [exactly one mask](CrossJoint.lean) $s\cap C$, where $C$ is the crossing set, the sum of those bounds is at most

$$
8\delta^3+\sum_{r=4}^{12}\binom{12}{r}\delta^r\le1/40.
$$

The cancellation precedes the absolute estimates. In particular, there is no independence assumption on physical plaquettes. [Recombination](CrossRecombine.lean) and [the operator action](CrossReunite.lean) recover the full tilted edge product minus one for unit coefficients. For arbitrary real coefficients of modulus at most one, [combine_ae and combine_le](CrossJointTransfer.lean) give the signed action and bound. The exact product identity uses neither the factors $2^{-|S|/2}$ nor threshold normalization.

## L2. Which graph and which law

I compared the [spatial action][orbit], [placement loop][placement] and [dispatch][dispatch] with [canonical_placement](CrossPlacement.lean) and [chord_first](CrossDispatch.lean). The representatives have cores $024,124,134,135$ for $m=0,1,2,3$ extra sites. The first chord is chosen after reducing the occupied and extra sets. The Lean transport covers membership and adjacency. It leaves open transport of an independently marked chord and arbitrary tilt labels. The source dictionary is an inspection of the Python implementation.

On these representatives the extra sites are even. For $m\ge2$, the [384 draws][signs] give a positive exponent on an edge incident to the heavy spatial axis precisely for an outgoing extra paired with $w_+$ or an incoming extra paired with $w_-$. This agrees with [the bit and sign test](CrossLabels.lean). The tilt multiplies the centered one-copy increment. With zero or one extra the factors are neutral. For [the neutral five-site case](CrossSpecialize.lean), inversion at edge $12$ recovers the earlier orientation $21$. The empty mask acts by the earlier centered operator in isometric coordinates. The other mask retains the factor $D_\beta(uv^{-1})-1$.

[The response](CrossProbe.lean) sums $(2^{-|S|/2}\|T_S\|)^p$ over all masks before taking a root. The operator integrates its input on $L^2(Y,\nu)$ and returns a function in $L^2(X,\mu)$ for compact spaces with Borel probability measures, with one continuous joint probe per draw shared by all its masks. The [$1/40$ joint bound](CrossSharp.lean) holds pointwise and for the root of the Wilson expectation of that sum, for every real $p\ge1$. At profile $(3-m,m,3-j,j)$ use $p=3$ when $j=0$ and $p=4$ otherwise. [Threshold normalization](CrossThreshold.lean) uses [the source formula][dst] at $d=6+m+j$, dimension 18 and parameter $39/500$. The lower bound $1/16$ yields $2/5$.

For $m\ge2$, [profileValue](CrossMeans.lean) takes the geometric mean over all 384 draws with floor $10^{-30}$ and maximizes over time labels. Grouping by a key preserves this mean when the response factors through that key. Arbitrary probes may distinguish draws or unused time labels. For $m<2$ one neutral pattern is used. [joint_profiles and joint_plaquette_contraction](CrossSharpProfile.lean) bound the maximum of the pointwise ratios and separately the maximum formed from each draw's Wilson moment. The latter keeps the expectation inside the root and before the profile aggregation.

The [plaquette probes](CrossWilson.lean) allow shared links, repetitions and even degenerate directions. They use one [finite four-dimensional Wilson configuration](../../../lean/src/Statements.lean#L258-L290), with the original action and partition function. The vertex Haar integration inside the kernel is separate. [Ordered paths](CrossAbsolute.lean) use a common boundary space and one shared state. The last index acts first. Submultiplicativity and a finite product of sums give the absolute bound. [wilson_paths](CrossFinal.lean) takes the sum of norm powers for $p\ge1$. In the same file, **wilson_coherent** permits any $p>0$ and takes the norm after summation with bounded continuous real weights on whole paths. Both statements include numerator integrability.

## L3. Controls and limits

At $\beta=0$ every centered edge vanishes. At positive coupling the proof uses SU(2) trace orthogonality, but the small-error and leaf arguments also apply to other centered densities. In particular the local estimates alone cannot exclude a gapless U(1) sector. No stiffness, quartic drift, Hessian or persistence estimate is inferred, and the periodic action is unchanged. The TM, TW and NU controls still apply to any extension.

The direct kernel estimates do not evaluate the [finite subgroup heat tables][heat], the zero-extra branch's separate moments or the [minimum of numerical candidates][masks]. Other core geometries and other placements in the same profiles remain separate. The proof supplies no identification of the ordered paths with a full physical time transfer and no argument through refinement. Canonical status and the mass-gap question are unchanged.

## Verification

The [verification script](replay.sh) pins the 46B implementation, both canonical source manifests and all reviewed Lean sources. From the published directory run `bash replay.sh` to rebuild project prerequisites from source with the pinned Docker image and installed Mathlib packages. The recorded run used `R35_CACHE` with an exact local snapshot. It contains 77 objects from the [earlier independent build](../asterism-r35-one-cycle-2026-12-13/replay-extra.txt) and 44 [A34 prerequisites](../asterism-r35-a34-2026-12-13/replay.txt) rebuilt under the same strict options before development opened. The manifest digest is `4f4d52e410237a187b39d7cc91341d0bc37098bfea370a4bba9b8329eaea4f34`. All 121 source and object pins were checked. The base was `4e80ef4434db49de5fa11d725382a823b04685a1`.

The [independent run](replay.txt) on 2026-12-13 used a fresh single-thread offline worker with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 40 new modules compiled from source with warnings as errors and passed separate `leanchecker -v` replays. [CrossAudit](CrossAudit.lean) checked 33 typed applications and all 258 named reports, including the pattern constructor, its four fields and the generated decidability instance. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The 31 private helpers were covered by module replay. I found no admissions, custom axioms, native shortcuts or increased limits. ASTERISM records describe discovery under another toolchain. The independent process exited successfully, released its lease and recorded idle compute.

| Reviewed file | SHA-256 |
|---|---|
| CrossAudit.lean | `066f20c3f3ecf2fa2fd1602db3f4b93c4a4246308e210399def877a015afc562` |
| replay.sh | `0d473eaab96ae629aa0254cf60cad840129add58028750cf80d0e62596537228` |
| replay.txt | `38b950b335e2ed2a2c2f468057c6c258879fd32e9461f0f93ad2f307009a0ca8` |

[orbit]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L719-L750
[placement]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L904-L941
[dispatch]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1284-L1355
[signs]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[dst]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L105-L106
[heat]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L991
[masks]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1198
