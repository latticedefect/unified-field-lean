# Independent R35 one-cycle review

**PASS at finite scope.** I reviewed the mathematical sources as a separate Codex agent who authored none of the proofs. Two conclusions have different hypotheses.

* [WilsonFace](WilsonFace.lean) bounds a specific positive-coupling SU(2) observable on every periodic four-dimensional lattice with side $L\ge 2$. This application needs no graph or spin-family witness.
* [SpinWilson](SpinWilson.lean) and [PolyWilson](PolyWilson.lean) give conditional operator bounds. Applying either to the intended graph still requires its coefficient data and a pointwise decomposition. No canonical YM status changes.

## L1. Logic and hypotheses

[Moment](Moment.lean) uses $L^4$ membership on a finite measure space, so Cauchy–Schwarz on $a$ and $a^2$ controls the actual cubic integral. [OneCycle](OneCycle.lean) uses Minkowski twice and proves integrability of the dominated output. Its input retains the two even-moment estimates, tail integrability, the squared tail bound and a common budget. The theorem alone leaves these estimates to the caller.

[LowBand](LowBand.lean) pairs a constant plus an odd field with the same constant minus that field under a measure-preserving map. The main and residual graph applications have zero leading spin-zero mass. They use the pure low moments directly. In [SpinMatrix](SpinMatrix.lean), the constant Gram coefficient costs $v^2$ out of at most $d^2v^2$. The real orthogonal modes in [SpinExpansion](SpinExpansion.lean) cost at most one third of the remainder. This proves the factors $2$ and $11/3$ under the stated product decomposition. Orthogonality, the normalized constant term and the product identity are substantive inputs on the intended measure.

[SpinSupplier](SpinSupplier.lean) uses one measurable family of unitaries for the two expansions. Raw low entries require coefficient square sums $2m_1,3m_2$. The higher entries carry $\sqrt{n+4}$ and have coefficient square sum $m_{n+3}$. [UnitaryTail](UnitaryTail.lean) bounds mode evaluation by $(n+4)\sqrt{m_{n+3}}$. [WeightedTail](WeightedTail.lean) proves absolute convergence from finite-set Cauchy–Schwarz and a summable energy. Thus the vector sum has its ordinary convergent meaning. For $p\ge3$ the exponential squared evaluation cost is at most $2/3$. The polynomial choice $(n+4)^2(n+1)(n+2)$ costs one by telescoping. [PolyProjected](PolyProjected.lean) rescales only the auxiliary budget, preserves the three low modes, and proves the changed energy identities termwise. Neither bound grants convergence of the input energy.

## L2. Exact objects

The [experiment](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1183) sets $s=(2/3)\log(p-1)$ and uses $p=3,4$. The low cubic factor is $L_2^{1/3}L_4^{2/3}$. [GraphReadings](GraphReadings.lean) preserves the tuple order and the distinct vacuum subtractions. In particular `j0` ignores the A34 reading and uses one, while `g` subtracts one only from its first cell. [MainOff](MainOff.lean) uses the three clamped off-corner entries of each tuple. Its gross input is $q_g^o-q_0^o$ with $v_0=0$. [GraphSpectrum](GraphSpectrum.lean) proves the exact signed residual as a sum from twice-spin three. [ProjectedSpectrum](ProjectedSpectrum.lean) constructs this common spectrum given commuting projections on the coefficients, a vanishing joint spin-zero projection and finite weighted energy.

[OffBlock](OffBlock.lean) bounds a continuous linear operator between actual $\ell^2$ direct sums via four main and three residual blocks. Their decomposition and bounds are premises. The [earlier scalar estimate](../asterism-r35-concavity-2026-12-13/REVIEW.md) then applies to the varying corner. This proves the third candidate for nonempty sides and an empty crossing-edge selection. The minimum in line 1182, the other selections, and the full graph calculation remain outside the result. No theorem identifies the projected vectors, low product expansion or operator split with the program’s finite-group readings. The polynomial reading changes the gross input.

[WilsonCoefficient](WilsonCoefficient.lean) uses the [canonical ratio](../../../lean/src/YMCentre/Toy2D/BesselAngle.lean#L93-L108). For $\beta>0$ the normalized bare coefficient is $(k+1)\widehat c_k$. Every positive exponential time makes its weighted squared series divergent, even with the dimension factor omitted. The polynomial sum converges. [WilsonCharacters](WilsonCharacters.lean) proves $|\chi_k|\le k+1$ and exact low fourth moments $2,3$. [WilsonPlaquette](WilsonPlaquette.lean) divides the [full character expansion](../../../lean/src/YMCentre/Toy2D/CharComplete.lean#L61) by the single-face Haar integral, removes the constant one, and bounds the entire high tail by the polynomial energy. It uses the weaker $11/3$ bound for the second character in the common formula.

For a face holonomy $P$ the tested magnitude is

$$
f(P)=\left|\frac{\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(P)/2)}
{\int_{SU(2)}\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(V)/2)\,dV}-1\right|.
$$

The [single-plaquette law](../../../lean/src/YMIRBasin/ConcreteLinkBetaZero.lean#L35-L47) applies under product Haar for distinct directions and $L\ge2$. [Gibbs](Gibbs.lean) then uses Hölder with the [full Wilson action](../../../lean/src/Statements.lean#L258-L290). For the same $\beta>0$, `R35.wilson_face_cubic` proves numerator integrability and

$$
\mathbb E_{\beta,L} f(P)^3 \le
\mathrm{wilsonLp1c}(\beta,4)^3\, Z_L(4\beta)^{1/4}/Z_L(\beta).
$$

Here $Z_L$ is the full lattice partition function. The observable is centered relative to Haar before taking the absolute value. This argument needs no Haar claim about a Gibbs plaquette. [WilsonMainOff](WilsonMainOff.lean) separately keeps the $1/Z_L(\beta)$ cost for the ordinary same-exponent estimate at positive rank and nonnegative coupling. At arbitrary real coupling the tilted version requires the split for $e^{-S/p}T$. All three operator routes prove numerator integrability.

## L3. Falsification and limits

* The exact pair $(2,1)$ with upper bounds $(2,2)$ in `independent_upper_bounds_fail` shows why unrelated upper bounds cannot certify the signed residual. The clamp does not recover that lost unit.
* At $L=1$ the two parallel links can coincide. The face result excludes this torus case. The divergence for a bare Wilson face rules out directly importing the shifted heat-kernel weight on those full coefficients. A contracted graph could have additional decay.
* The generic inequalities also apply to control systems that meet their hypotheses. The SU(2) character calculation uses that particular group, but one face and the volume-dependent partition factors give no separation of gapless controls. No twist, point-Hessian or persistence estimate is assumed or supplied. Uniform crossover, vacuum decay and continuum conclusions remain open.

## Independent verification

On 2026-12-13, `bash replay.sh` with the YM checkout supplied as its argument exited 0. A new offline container compiled 35 unchanged canonical dependencies and seven prior sources from the checkout, then all 26 new proof modules. The build used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, one worker, the YM compiler limits and warnings as errors. Each new proof module passed its own `leanchecker -v` replay. Ten typed checks passed. The 140 public declarations (including 15 structures) and their 111 constructors and projections all reported exactly `propext`, `Classical.choice` and `Quot.sound` transitively. I found no admissions, custom axioms, native shortcuts or raised limits in the new proofs.

[Audit.lean](Audit.lean) expands the source formula, the third candidate, the signed sum, the Wilson tilt, both series tests and the single-face normalizations. It type-checks the two conditional operator estimates on the canonical SU(2) lattice. The [run log](replay.txt) records the toolchain, pinned digests, named reports and slot release. [replay.sh](replay.sh) pins Experiment 46B, the [canonical source manifest](CANON.sha256), the seven prior files, the 26 new modules and the audit. This targeted scratch verification leaves the canonical project gate and obligation ledger unchanged.
