# How a nested Wilson sign violation would survive the middle third

Local Track A draft, after [the plaquette class calculation](CLASS.md). The working checkout is the November Yang–Mills project at `4b716a3c`. All new Lean files live only in this scratch directory.

## 1. What was proved

**Local theorem.** On a periodic four-dimensional SU(2) lattice with side $L\ge2$, fix a set of free links $S$, exterior $x$, and real $\beta$. Write $E$ for the actual conditional Wilson expectation, $Q_R$ for refreshing $R\subseteq S$ with the same action, and $P$ for the spatial $1,2$ plaquette at $z$. Assume $(z,1)\in R$. For a continuous real class function $g$, put $X=g(P)$. Let $Y$ be a continuous real observable supported outside $R$ with $EY=0$. Then [class_small](VTApply.lean#L53) proves

$$
|\beta|\le 1/(64\pi)\quad\Longrightarrow\quad
2E[XY]\le \tfrac25(E[X^2]+E[Y^2]).
$$

This holds for every such exterior and volume. Here is the proof in the notation of the [full Lean sources](variance-modules.sha256).

1. Use $N\ge 1$, $N\ge1600\pi|\beta|$, and the angular partition of unity $B_i=b_i(P)$ from [the previous checkpoint](CLASS.md), $0\le i\le N$. Set $p_i=E B_i$, $Z_i(R)=Q_R B_i-p_i$ and
$$
U(R)=\sum_i E[Z_i(R)^2]/p_i .
$$
Terms with $p_i=0$ count as zero. The Lean totals use the same positive normalizing mass above and below each fraction. For $D\subseteq R\subseteq S$, testing a conditional average against a variable outside its refresh region gives the [exact identity](VTTrace.lean#L38)
$$
U(D)-U(R)=\sum_i E[(Q_DB_i-Q_RB_i)^2]/p_i=:\mathcal L(D,R).
$$
The cross term vanishes by conditional expectation under the same pinned law. Since $0\le B_i\le1$, $E[(Q_R B_i)^2]\le E[B_i^2]\le p_i$, and each charge is at most $1-p_i$. Thus [the sum is at most $N$](VTScale.lean#L80).

2. At any real $a_i$, expand $E[B_i(a_i-Y)^2]$. Centering and support give $E[B_iY]=E[Z_i(R)Y]$. Cauchy–Schwarz and completing the square give
$$
E[B_i(a_i-Y)^2]\ge E[B_iY^2]- E[Z_i(R)^2]E[Y^2]/p_i .
$$
For $p_i=0$, nonnegativity for every $a_i$ forces the mixed moment to vanish. This case is [proved separately](VTTrace.lean#L70). Sum first, obtaining $(1-U(R))E[Y^2]$ as a lower bound. Take $a_i$ equal to $c$ times the Haar average of $g$ weighted by $b_i$. The [single-link comparison](VTDiagonal.lean#L77) changes variables on the free link, averages the density over conjugacy classes and uses the log-density bound $16|\beta|\pi/N\le 1/100$ on each hat relative to its center. Keeping the individual squares gives
$$
E[(cX-Y)^2]\ge(99/100)^2\sum_i E[B_i(a_i-Y)^2]
\ge (99/100)^2(1-U(R))E[Y^2].
$$
For $c=2/5$ and $U(R)\le9/64$, the right coefficient is at least $0.8422734375>1-c^2$. Expansion proves [class_from_sum](VTApply.lean#L31).

3. If $q=Q_RB_i$ lies between $l_i$ and $u_i$, then $q^2\le(l_i+u_i)q-l_i u_i$. Expectation and $(p_i-\sqrt{l_i u_i})^2\ge0$ give charge at most $(\sqrt{u_i}-\sqrt{l_i})^2$ for nonnegative bounds. [hat_total](VTEnvelope.lean) obtains $l_i=e^{-t}w_i$, $u_i=e^t w_i$ by comparing each one-link filling to its starting configuration, where $t=16\pi|\beta|$ and $w_i$ is the Haar integral of the hat. Since $\sum_iw_i=1$, [wilson_sum](VTBound.lean#L68) gives $U(R)\le e^t+e^{-t}-2$. For $0\le t\le1/4$ this is at most $1/(1-t)+1/(1+t)-2\le2/15<9/64$.

**Refinement theorem.** [physical_obstruction](VTScale.lean#L321) assumes $h\to\infty$ and $|\beta|/h\to0$. For any $\varepsilon>0$, choose a sufficiently late cutoff before choosing $n\ge8$, volume side $nh$, adjacent masks $A,B$, exterior, or observables. Use a starting time in $B$ outside $A$. Let $X$ be a continuous simultaneous-conjugation invariant function of the two nested width-one rectangles of lengths $m,m+1$, $h\le m<nh$. Take $S=A\cup B$ and a centered continuous $Y$ supported on the opposite spatial rim. Use $N=\lceil1600\pi|\beta|\rceil+1$ and the terminal plaquette. Let $D_l$ be the links of $S$ within periodic time distance $l$ from the starting time.

If $2E[XY]>(15/34)(E[X^2]+E[Y^2])$, some $\lfloor h/3\rfloor\le l<2\lfloor h/3\rfloor$ satisfies
$$
U(D_l)>9/64,\qquad \mathcal L(D_l,D_{l+1})<\varepsilon\, U(D_l).
$$

**Proof.** The previous nested-loop estimate applies once $32\pi^2|\beta|/m\le1/25$. A violation forces $U(R)>9/64$ for $R=S$ minus the opposite spatial rim. Exclusive mask slices are separated by at least $h$ steps in both periodic directions, so every $D_l$ up through radius $h-1$ lies inside $R$. In any $d$ transitions starting at radius $a$ with $a+d<h$, if every relative drop were at least $\delta=\log(64N/9)/d$, repeated use of $1-\delta\le e^{-\delta}$ would give final response at most $N e^{-d\delta}=9/64$. This contradicts monotonicity. For $a=d=\lfloor h/3\rfloor$ the rate is eventually below $\varepsilon$. The chosen layer may depend on the violating pair.

**Local evidence.** [Exact type checks](VTAudit.lean) include the public variance identity, the normalized small-coupling inequality, the patch test and the actual collar specialization. [Replay log](variance-replay.txt) and [runner](variance_replay.py) use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The seven new modules passed kernel replay. All 30 named theorem reports and 14 dependency reports used only standard axioms. Three independent reviewers checked the deductions and scope. The source manifest SHA-256 is `a204c5380992620dd1db64afe35ecf87c3ada750c2d77d08215a75d246a8352f`. Replay requires the existing cache and registered worker reservation. No remote verification of these private results was requested.

**Public comparisons.** The first entry below is the law of total variance for a probability measure, a sub-σ-algebra and a real square-integrable variable. The public graph labels it locally checked in Lean 4.34.1 at Mathlib `d13f23b7`. Its three reported axioms are propext, Classical.choice and Quot.sound. The pinned project checked its exact application separately. Our Wilson proof instead establishes the identity pointwise for each exterior by direct integration. The following public declarations were inspected through read-only ASTERISM and checked for axioms locally.

- [ProbabilityTheory.integral_condVar_add_variance_condExp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Probability/CondVar.lean) `checked:5783eb328c859c7c2a651e22e0073cc82e8266aa0d9b120de4fce79bc6b49ad0`
- [Real.exp_bound_div_one_sub_of_interval](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean) `checked:c893433b3595e8b3cd9ac199d3eabbe9ecccf9a9c2e6d4fa8247bb60580a1702`
- [Real.add_one_le_exp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean) `checked:902e8bc68d554eb12a3a02c1e4d78edf7efe0663a38d4abec3966a41fe11b75b`
- [Real.sq_sqrt](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Real/Sqrt.lean) `checked:828c6c9260a6368243e4e84cc04bc242ec8791cb526fce7827804fc5aab505aa`
- [MeasureTheory.integral_finsetSum](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) `checked:87055414ceb4b6902c12db82e091f8a7b99a04dea989fada35ab5924ed6cb9f0`
- [Real.exp_log](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) `checked:2904e328a28ecd9f0145d4989b6763330c0d2561f5cbaaca5e90b2751f986bc9`
- [ZMod.val_natCast_of_lt](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/ZMod/Basic.lean) `checked:bd6c2b59441e5f53f3a7b4d6bbcbc17bb2d1452a048b7f7143aa1f5228cf231a`
- [Nat.ceil_lt_add_one](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Floor/Semiring.lean) `checked:e52ad88628380d134f74eaf09b0fcdeab629a8aae8f91d5681e157f0a01e6c14`
- [Real.log_le_sub_one_of_pos](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) `checked:5d7675154b22995f2dfc9dee392fc9cb357658d8da10798d21538e325abd72ce`
- [Finset.single_le_sum](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean) `checked:3556634378cf27ccb76e952692e098415bd0bf49ff09c9d1c1c9508b3c364846`
- [Finset.sum_const](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean) `checked:2eb7aae086dcf511ace3b74a666534a5b292eea2459f0513074bb83699a77323`
- [tendsto_natCast_atTop_atTop](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Order/Filter/AtTopBot/Archimedean.lean) `checked:aadfb718844287c506d88be9ac14a9c9db2d4e9ebbec8aa518f57b923a993b57`

## 2. Which previously open hypothesis this removes

For the stated small-coupling class observables, neither vanishing Haar moments nor any assumed Wilson response estimate is needed. At arbitrary coupling a scalar response bound is now sufficient for the sign. This bypasses the old Gram test for this deduction and makes no assertion that the matrix inequality holds. The placement and time separation needed to localize a nested-pair obstruction are established even across the seam.

## 3. What remains unproved

The small-coupling estimate deteriorates as $|\beta|$ grows. A slowly changing layer is necessary for violation, and its existence alone would not imply violation. No estimate yet excludes persistent response throughout a long window. This family of nested rectangles does not exhaust the [full signed spatial residual](RSDecay.lean#L16). The continuum trajectory, uniform physical decay, nontriviality, reconstruction and extension to all compact simple groups remain separate obligations.

## 4. Next smallest decisive question

On the admissible exteriors in the spatial residual, can large surviving terminal-plaquette response coexist with cumulative relative loss below $\log(64N/9)$ across the middle third? Use [layers_bound](VTScale.lean#L132) with nonuniform fractional losses, allowing individual layers to lose nothing. A lower bound on the cumulative loss while the signal stays above threshold suffices. Test persistent modes before assuming a per-layer bound.
