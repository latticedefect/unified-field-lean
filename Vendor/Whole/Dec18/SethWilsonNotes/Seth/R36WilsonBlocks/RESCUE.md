# When separated Wilson blocks can compensate for exceptional boundaries

Private local research draft for the November Yang–Mills checkout at 4b716a3c. This continues [the weighted decay proof](WEIGHTED.md). It is a conditional SU(2) result.

## 1. What was proved

[rare_decay](RCBinary.lean#L198) gives an explicit sufficient condition for decay of the connected reflected Wilson Gram entries. At cutoff k let Hₖ ≥ 2 be the block stride, take lattice side 2Mₖᵥ = nₖᵥ Hₖ, and require Mₖᵥ → ∞ at fixed k. Let Gₖᵥ(m) denote the reflected connected Gram entry of a real continuous probe Fₖᵥ at separation 2(m+1)Hₖ. Define A(m) = limsupₖ limsupᵥ Gₖᵥ(m). Then for every natural m,

    0 ≤ A(m) ≤ (16/25)ᵐ A(0).

At all sufficiently late cutoffs and all sufficiently large volumes there, the probe is supported on base times below sₖHₖ and its Wilson standard deviation has a bound depending only on k. The volume limsup of the first separated entry must be eventually bounded uniformly in k. The following spatial criterion is also assumed in this same order of limits.

### The exceptional weight

For each adjacent pair i,j of periodic blocks, continue from i through j to k and from j through i to l. For j=i+1 these are k=i+2 and l=i−1 modulo n. For each pair choose a continuous real function g of the exterior of the union of the two adjacent blocks. Write B=1−g². Require

* B ≥ 0 everywhere.
* Wherever g is nonzero, the [pinned spatial test](RCBridge.lean#L189) holds with coefficient 15/34. Thus for every allowed pair U,V of centered, gauge-invariant spatial rim observables on that collar, 2 Eₓ(UV) ≤ (15/34) Eₓ(U²+V²). The conditional law includes every link of the union.
* Updating k alone, or l alone, gives conditional mean of B at most 1/76, separately for every exterior to that update. This is a weighted condition including transition regions. The single unconditional average of B does not suffice.

At g=0 no spatial angle hypothesis is needed. The weight B there is one. In the schedule Hₖ → ∞, aₖ=τ/(4Hₖ), these lags are (m+1)τ/2. The decay factor corresponds to 4 log(5/4)/τ per unit physical time on this grid. The separate [physical row theorem](RCPhysical.lean#L74) includes shrinking lattice spacing and diverging physical volume. The general [reflected theorem](RCReflected.lean#L109) also accommodates dyadic strides and variable conditional costs.

### Why the bound works

Write Qᵢ for the Wilson exterior projection, Dᵢ=I−Qᵢ, uᵢ=Dᵢf. For 2/5<c≤1/2 choose 0<η≤c and set t=c−η, λ=3c/2. The effective cost is P=t g²+B. The [localized projection argument](RCWilson.lean#L182) uses g times the original probe, removes the common exterior mean, and applies the angle estimate only where g is nonzero. The [exact splitting](RCBinary.lean#L100) retains the sector weighted by B using Cauchy–Schwarz. For all positive a,b,

    −2ab ⟨uᵢ,uⱼ⟩ ≤ a² E(P uᵢ²) + b² E(P uⱼ²).

For the update k define R=λ/(c+λ−P). If QₖR≤1 then [completion of the square](RCSchur.lean#L36) gives

    E(P uᵢ²) ≤ c ‖uᵢ‖² + λ ‖Dₖuᵢ‖².

Indeed with m=Qₖuᵢ the pointwise inequality 2λuᵢm ≤ (c+λ−P)uᵢ² + λ R m² integrates using E(R m²)≤E(m²). Apply the same argument in the opposite direction with l. The [affine upper bound](RCBinary.lean#L35) on the reciprocal needs only

    QₖB, QₗB ≤ η(c+λ−1) / [λ(1−c+η)].

At c=8/17 and η=1/34 this equals 1/76. This c is stepC(1/16), giving (1+√(1/16))⁻²=16/25.

For separated blocks ⟨uᵢ,uₖ⟩=‖Dₖuᵢ‖². With weights a=wᵢ, b=wⱼ, the coefficient a²+b²−ab of the signed pair is at most ab/(2c). Any separated partner with weight z has coefficient a²+z²−az ≥ 3a²/4. Since λ/(2c)=3/4, the assigned separated squares cover the entire extra cost even after tilting. [Injectivity](RCTwo.lean#L30) prevents reusing a directed term, including at the periodic seam. The [cycle sum](RCCycle.lean#L17) yields both unweighted curvature and the weighted comparison. Reflection positivity and log-convexity then eliminate the equal-time prefactor before refinement.

### Evidence

Public ASTERISM record `checked:45b56a42db3e940303841615bc58819dca498bd8d5fca8b5f64ff063b0102486` for [ContinuousMap.toLp_denseRange](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean) supplies density for continuous functions on a compact normal Borel domain with finite weakly regular measure, the stated second-countability alternative, compatible normed coefficients and 1≤p<∞. [physical_dense](RCBridge.lean#L12) first divides by the strictly positive square root Wilson density and undoes the coordinate permutation. The graph record for [norm_sub_sq_real](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/InnerProductSpace/Basic.lean) is `checked:6bf7a3a183889d515e887112b54349501e1e91daf9a472ff257a7e881bf73169`. It expands the squared norm of a difference in a real inner product space. Both public records mark verification local under Lean 4.34.1 and list propext, Classical.choice and Quot.sound. These are supporting results.

Independent local verification used Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the unchanged project dependency pins. The [offline worker](rescue_replay.py) checked the existing cache and the previous source manifests, compiled the new modules and completed 11 kernel replays. The [audit](RCAudit.lean) checked 54 declarations including the two public helpers and four typed applications. Only propext, Classical.choice and Quot.sound appeared in the [axiom reports](rescue-replay.txt). Three separate source reviews examined cost accounting, the schedule and hypothesis scope. [Source manifest](rescue-modules.sha256) SHA-256 db62862f29eb2612981128ce6e116991c1b14eb295a552bb3cec1e4bf28e638d. This is a targeted local check. No project ledger status has changed.

## 2. Which obligation this removes

The implication to decay no longer needs a single strict angle at every collar. The old pinned test also implies [AveragedTest at the same positive c](RCBinary.lean#L155). The separate exceptional-weight criterion trades a stronger bound on one sector for conditional control of the other. No strict separation of the criteria on actual Wilson laws has been proved.

## 3. What remains unproved

Neither the required spatial bound nor conditional rarity has been established along the interacting trajectory. The first positive separation needs a uniform bound. The iterated upper limits need not be limits or nonzero. Continuum existence, identification of generating observables, nontriviality, physical reconstruction, an unconditional Hamiltonian gap and the general compact simple group extension remain open.

## 4. Next smallest decisive question

Fix one side of an actual collar and refresh the opposite side. Does the 15/34 test fail for an entire conditional slice? [some_good](RCBinary.lean#L179) proves the proposed criterion impossible in that case, even if the slice has very small global probability. An explicit violating spatial observable on each point of such a slice would eliminate this certificate at those parameters. A surviving candidate needs both conditional bounds, uniformly over all held-fixed data, on arbitrarily large compatible lattices along the chosen trajectory.
