# Independent review of the rooted A34 triangle

**PASS at the stated scope.** I reviewed all 44 proof files as a non-author. The result covers one seven-edge SU(2) Wilson graph, the third one-cycle bound with a recomputed high-spin weight and one scalar lattice observable. The original exponential graph readings diverge for this Wilson choice.

## L1. Logic and discharged assumptions

The hypotheses of [R35.Triangle.operator_le](TriangleEndpoint.lean) are $\beta>0$ and $p=3$ or $4$. I followed the conditional [graph_operator_le](TriangleBridge.lean) through both suppliers. The [corner](TriangleCornerInput.lean) uses character fourth moments $2,3$. For the other three cells combined, the endpoint supplies both fourth moments to [offSupply](TriangleLow.lean). There is no remaining hypothesis giving the graph energies, the operator split, the moments or the tail.

Write $P_I,P_O$ for Haar averaging over the indicated variables. For the chord coefficient $F_k$ at fixed $I,O$, [reproduction](TriangleReproduce.lean) of $f=F_k-P_IP_OF_k$ has factor $1/d$ with $d=k+1$. Set $u=\int f^2$ and $R=\int(f^2-u)^2$. [Subtracting](TriangleGramCS.lean) $(u/d)\chi_k(x^{-1}y)$ from $f(x)f(y)$ leaves a kernel with squared norm $u^2(1-d^{-2})$ whose pairing with the dual kernel gives $R$. For $k=1,2$ the nonconstant terms of $\chi_k^2$ are $\chi_2$ or $\chi_2+\chi_4$. For $r=f^2-u$ write $A_j=\iint r(x)r(y)\chi_j(y^{-1}x)\,dy\,dx$. [Schur orthogonality](TriangleBessel.lean) gives $3A_2+5A_4\le R$ with $A_4\ge0$, yielding the [dual squared norm bound](TriangleDualBound.lean) $d^2R/3$. Thus $R^2\le (d^2-1)u^2R/3$. The [scalar](TriangleVariance.lean) and [integrated](TriangleLift.lean) steps each handle zero before cancellation. Thus [the joint bound](TriangleFourth.lean) for $S_k(W)=\iint f(W,I,O)^2\,dI\,dO$ is $\int S_k^2\le c_k(\int S_k)^2$ with $c_1=2$ and $c_2=11/3$.

At $p=3$, the [one-cycle formula](../asterism-r35-one-cycle-2026-12-13/OneCycle.lean) interpolates with powers $1/3,2/3$ of the second and fourth norms and uses $(11/3)^{1/6}$ on the spin-one amplitude. At $p=4$ it uses the fourth norm and $(11/3)^{1/4}$. The four raw sums converge separately with the [polynomial weights](../asterism-r35-one-cycle-2026-12-13/SpinWeights.lean). [Signed subtraction](TriangleSpectrum.lean) works before the final maximum. With $s=\tfrac23\log(p-1)$, $m_k^o=(\mathrm{mass}\ \beta\ k).\mathrm{off}$ and $v=\mathrm{legVariance}(\beta)>0$,

$$
q_g^o-(2v+v^2)-e^{3s/2}m_1^o-e^{4s}m_2^o
=\sum_{n\ge0}(n+4)^2(n+1)(n+2)m_{n+3}^o\ge0.
$$

The [vacuum factorization](TriangleVacuum.lean) gives $q_0=(0,v,v,v^2)$. The first nontrivial character coefficient proves strict positivity. Weighted Cauchy–Schwarz absorbs the [pointwise squared factor](TriangleOffBound.lean) $(k+1)^2$ since $\sum_{n\ge0}1/((n+1)(n+2))=1$. In [polyConstantTail](TriangleCornerInput.lean) dividing each weighted mass by the old exponential weight merely supplies the older interface. The exponential cancels there. Indeed the [corner](TriangleCorner.lean) alone contributes $(k+1)^2\widehat c_k^6$ for $k>0$. The [divergence comparison](TriangleDivergence.lean) and nonnegative cell expansion prove nonsummability with $e^{sk(k+2)/2}$ for every $s>0$ in each raw column. This gives no divergence conclusion for an off-corner difference of such columns.

## L2. Exact graph, operator and lattice law

I traced the [placement][place], [pattern][pattern] and [one-cycle dispatch][dispatch] of 46B. On $01234$, take $A_2=(0,2)$, $A_{34}=(1,3,4)$, $\tau=(0,0)$, identity permutation and signs $(-,+,+,+)$. The displacements $-2,+4$ give sides $0,2$. Every exponent vanishes. Profiles $(1,2,3,0)$ and $(1,2,2,1)$ select $p=3,4$ respectively. In [get_sq][sq] omit $02$ and mark $13$. Rooting at $4$ gives spokes $14,34,04,24$. With $(x,y,u,v)=(g_1,g_3,g_0,g_2)$, the remaining edges $13,03,21$ have ordered factors $xWy^{-1},uIy^{-1},vOx^{-1}$. The doubled $21$ agrees with $12$ by inversion invariance. This dictionary is a source check. The Lean statements begin with the [rooted integrals](TriangleRoot.lean).

For twice-spin $k$, the [marked contraction](TriangleCharacter.lean) is $(k+1)$ times $\widehat c_k^2\chi_k$. Every unmarked doubled edge uses the full autocorrelation $K$. [Shifting the second copy](TriangleFubini.lean) by $(U,V)$ gives [the chord](TriangleContraction.lean) at $UV^{-1}$ and the two wings at $V,U$. The [erasures](TriangleProjection.lean) on those same coefficients give the [raw energies](TriangleEnergy.lean) in the order $F_k,P_IP_OF_k,P_OF_k,P_IF_k$. Each entry integrates the square. At spin zero the joint average is one. Continuity and compactness justify the rearrangements of the graph integrals. The decomposition into four cells therefore agrees with the special vacuum rule of [GraphReadings](../asterism-r35-one-cycle-2026-12-13/GraphReadings.lean).

[The real Haar space](KernelSpace.lean) splits isometrically into constants and mean-zero functions. [T_apply](TriangleOperator.lean) integrates the input in $O$ against $F-1$ and gives the output almost everywhere in $I$. The [split](KernelSplit.lean) keeps the full scalar corner, takes the three other main blocks from $F_0$, and uses those three blocks of $F-F_0$ in the remainder. It is equality on every input. The squared kernel norms bound the squared block operator norms. The three main off-corner bounds are $\sqrt v,\sqrt v,v$, in order. [Operator convergence](TriangleTransfer.lean) is uniform in $W$. The [joint remainder](TriangleResidual.lean) uses the norm of the sum after removing the scalar corner. The [one-cycle estimate](../asterism-r35-one-cycle-2026-12-13/MainOff.lean) gives integrability and the Haar bound $M=\mathrm{mainLp}+\mathrm{remOff}$.

For every $L\ge2$, site $x$ and distinct directions, [wilson_operator_le](TriangleEndpoint.lean) evaluates $W$ at [one actual plaquette](../../../lean/src/Statements.lean#L258-L290). The weighted numerator is integrable. A [single link refill](../asterism-r35-one-cycle-2026-12-13/LocalTransfer.lean) puts the upper bound $e^{6\beta} M^p / Z(6\beta)$ on the Wilson expectation of the $p$th power. The denominator in this cost normalizes the one-group density. The expectation itself uses the full lattice partition function. The remaining graph integrations are Haar.

## L3. Falsification and scope

At $\beta=0$ the constant density loses the strict subtraction. Generic orthogonal splitting and local averaging also make sense in gapless controls. The low character identities use SU(2) explicitly and do not give the same character projections for U(1). The proof draws no inference about a photon gap from positivity or a local norm bound. Period and direction restrictions exclude link collisions. The finite-volume argument uses the fixed periodic Wilson action and assumes no persistence, point Hessian control or uniform quartic drift on a polymer neighborhood. TM, TW and NU remain constraints on any extension.

This proves one candidate for the stated placement with empty crossing selection. The [cutoff heat-kernel computation][heat], minimum of candidates, nonempty crossings, averages over patterns, contraction threshold, identification with a full lattice transfer, refinement and mass gap remain outside the result. No canonical status changes.

## Verification

The new [audit](A34Audit.lean) tests 26 applications and names all 297 public declarations, including the definitions and abbreviations. The 39 private theorems are part of the module replay. Public axiom reports include their transitive dependencies where used. No admissions, custom axioms, native shortcuts or increased resource limits were found. Local heartbeat options only lower the command-line limit. The ASTERISM records give search leads and small checks under Lean 4.34.1. The proof evidence here comes from the separate YM build.

The base is the November YM checkout at `95c3104d774ddef6ba63a49ebcd7f743674c5a4a`. The [script](replay.sh) pins the 46B source, both YM manifests and all reviewed Lean inputs. Run `bash replay.sh` from the published directory for a cold build of the project files. It requires the pinned image and built Mathlib package dependencies. The recorded run used `R35_CACHE` with a hash-verified snapshot from the [earlier independent build](../asterism-r35-one-cycle-2026-12-13/replay-extra.txt). The snapshot covers 38 canonical, seven concavity and 32 one-cycle prerequisite modules. Its SHA-256 manifest digest is `3ab9333e29440e4a183a9775bdb46de34f0d39ced8ee6b3b8f81e12ab2be62e9`. All 44 A34 objects are compiled afresh in either mode.

The [2026-12-13 run](replay.txt) used a new single-thread offline worker with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Strict compilation with warnings treated as errors and separate `leanchecker -v` replay passed for each of the 44 modules. All 26 typed examples compiled and all 297 named reports used only `propext`, `Classical.choice` and `Quot.sound`. The process exited successfully, released the lease and recorded idle compute.

| Reviewed file | SHA-256 |
|---|---|
| A34Audit.lean | `09f08a704f1174e2b9a9bacf1e938418e509e12ff6a74ddcd0e41af390fb279a` |
| replay.sh | `ae439d764e9463c42c0d705ae7d8e95b765645933b2b491793ad007a18528af7` |
| replay.txt | `45b9317e3d30e8ad616df3265928051bd39804d767008add5a4eb4508d28b8fa` |

[pattern]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L771-L794
[place]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L904-L941
[dispatch]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1285-L1334
[sq]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1183
[heat]: ../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L976-L991
