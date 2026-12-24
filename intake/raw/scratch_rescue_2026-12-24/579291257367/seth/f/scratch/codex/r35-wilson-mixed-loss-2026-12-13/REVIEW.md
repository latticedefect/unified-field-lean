# Independent review of the Wilson mixed term

**PASS for the mixed-term sign, single-patch lower bounds, witness inequalities and conditional implication.** The uniform deficit required for physical-scale contraction remains open.

## L1. Algebra, signs and constants

For the link exchange $\sigma_A(U,V)=(U',V')$, [the site calculation](ContrastSite.lean) uses $D=F(U)-F(U')$ and $D'=F(V')-F(V)$. Their sum is the change in $\Delta F$. Each changes sign under $\sigma_A$, so their product is even and $r DD'$ is odd. The [odd integral identity](../r35-centered-wilson-2026-12-13/CutProduct.lean) gives equal **integrals** of $r DD'$ and $r^2 DD'$. Swapping the two whole copies exchanges the squared jumps. These are different symmetries. Replacing $1-r^2$ by $1-r$ in the mixed integral therefore preserves its value. Pointwise equality or pointwise positivity is unnecessary.

The prior [patch loss](../r35-visible-wilson-2026-12-13/VisibleCut.lean) equals $E[(1-r^2)(D+D')^2]/8$ with normalized pair expectation $E$. Each `average` contains a half. Thus `patchLoss_split` gives
$$
4\,\mathrm{patchLoss}=E[(1-r^2)D^2]+E[(1-r)DD'] .
$$
The return jump must have the displayed orientation to get this sign.

[ContrastKernel](ContrastKernel.lean) handles arbitrary signed continuous $d$ and strictly positive continuous $a,b$ on the same compact probability space with the stated topology and Borel assumptions. With $q=a/b$, $z=(q-1)/(q+1)$ and $m=2a/(q+1)$, the identity $H(x,y)(1-z_xz_y)=m_xm_y$ makes the decrement at order $j$ exactly $(\int m d z^j)^2$. The signed residual tends to zero by dominated convergence using the absolute starting integrand. The first residual integral is therefore nonnegative. This proves the quantitative lower bound $(\int m d)^2$ before [deducing the sign](ContrastHarmonic.lean). Both the convergence argument and the square are needed to exclude a negative tail.

## L2. Exact measure and patch orientation

I compared the formulas with [the configuration space and normalized Wilson expectation](../../../lean/src/Statements.lean#L230-L290). [Fresh Haar insertion](ContrastFresh.lean) replaces only the links in $A$. It integrates over full fresh configurations, leaving their unused coordinates under probability Haar. For fixed patch donors $u,v$ and exterior arguments $x,y$, write $a_x=w(x,u)$ and $b_x=w(x,v)$ with $w=e^{-S_W}$. Then $D=d_x$ and $D'=d_y$ for the same function $d_x=F(x,u)-F(x,v)$. The two pair weights are $a_x b_y$ and $b_x a_y$. [The log-density identity](ContrastBalance.lean) turns the first times $1-r$ into $2a_xa_y/(a_x/b_x+a_y/b_y)$. The exterior integration is against independent Haar variables with the action weights retained inside the integral. The global divisor is twice the square of the original positive partition function in `average`. All quantities used in the signed manipulations are continuous on compact domains.

[The Wilson specialization](ContrastBridge.lean) proves the square bound at fixed donors and the nonnegative mixed integral for every real coupling and continuous real mark. Neither centering nor patch support is needed for this sign. Write $B_A=E[(1-r^2)D^2]$. [The uncapped consequence](ContrastPaid.lean) gives loss at least $B_A/4$. With at most $M$ crossing faces the further lower bound is $(1-\tanh^2(2|\beta|M))E[D^2]/4$. The count is of crossing faces. A link count must first be converted using a [geometric bound](../r35-centered-wilson-2026-12-13/CutSupport.lean). For a source supported inside the patch both changes coincide and the exact loss is $B_A/2$.

## L3. Controls and residual obligation

[patch_witness](ContrastWitness.lean) requires centered continuous $F,J$ and $J$ supported outside the chosen patch. It uses the one-copy Wilson expectation for the correlation and both variances. For unit variances and squared correlation at least $1-\eta$, every such patch obeys $B_A\le4\eta$. [paid_witness](ContrastDeficit.lean) charges the ordered loss, preserving zero-energy cases without division. Neither statement guarantees a useful lower bound on any individual jump. The empty patch gives zero. A repeated immediate projection gives zero extra loss. In particular, the [current input](../r35-visible-wilson-2026-12-13/VisibleList.lean) after a projection need not be a difference of a single observable. Spatial disjointness alone supplies no theorem adding losses computed on the initial difference.

For each continuous centered source on row $s$, `jump_visible` needs one patch whose complement supports **every** continuous target on row $t$, with $B_A\ge4(1-c^2)E[F^2]$. This yields [VisibleTest](../r35-visible-wilson-2026-12-13/VisibleRow.lean). A norm bound also requires $c\ge0$. The [physical-stride implication](../r35-visible-wilson-2026-12-13/VisibleScale.lean) needs a common $c<1$ through volume growth at each sufficiently fine cutoff and then refinement. The signed identity supplies no such estimate. Positive densities suffice for the kernel calculation, so an inference of a gap here would fail the compact U(1) control. No persistence, Hessian lower estimate, modified torus or numerical experiment was used. The [scheduled connected decay](../../../lean/src/YMCentre/OSGapSchedule.lean#L49-L57) and all canonical statuses are unchanged.

## Verification

I checked the nine source modules and the README against the [prior release](../r35-visible-wilson-2026-12-13/REVIEW.md) at `80d78aa688ece319d7a612218ed095aa0851ba24`. Run `bash replay.sh` from this directory for a cold build with the pinned packages and Docker image. All 263 cold source pins and their import order were checked. The recorded independent replay used only the 254 prior objects via `R35_CACHE` with manifest `159b54c4cb1b35aa90af45f080151d0d1f67b3c3329543ac7fc9b63008721df2`. All new sources were built afresh.

On December 13, 2026 one fresh offline worker used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All nine modules compiled under strict flags with warnings as errors and each passed `leanchecker -v`, including four private helpers. The 28 typed examples include a signed mark on configuration Haar, the expanded return-jump orientation, a singleton temporal link on the two-site period with negative coupling, and the conditional full row norm. All 41 named public axiom queries passed with only `propext`, `Classical.choice` and `Quot.sound`. I found no admissions, custom axioms, native shortcuts or raised limits. The lease was released with compute idle confirmed.

| Checked file | SHA-256 |
|---|---|
| [ContrastAudit.lean](ContrastAudit.lean) | `7bc32855db2ca83f85792596b67c94dbd5923372e10e4fe53f8edfb50f85bd56` |
| [replay.sh](replay.sh) | `ace97820f2d49eeb796b37bb4f2b7ef25bce6209acf4b483d6706df3b0869f66` |
| [replay.txt](replay.txt) | `5bc3cb6df53593227af73736a1e1b9dd615a971b86fc98aec1fac66313bebc4c` |
