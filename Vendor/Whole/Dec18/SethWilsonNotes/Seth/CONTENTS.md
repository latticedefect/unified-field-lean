# Research catalogue

## Target and proof chain

| Question | Where to look |
| --- | --- |
| What must be proved? | [SU(2) statements and definitions](lean/src/Statements.lean) and [specification modules](lean/src/YMSpec/) |
| Which hypotheses link the constructions? | [Proof-chain overview](lean/src/YMSpec/Overview.lean), [OS reconstruction](lean/src/YMSpec/OSReconstruction.lean) and [spectral bridge](lean/src/YMSpec/OSSpectralBridge.lean) |
| What is the next missing bound? | [Current driver checkpoint](coordination/codex/ym-coordination/resume-20261130/REJOIN.md) and [its evidence pins](coordination/codex/ym-coordination/resume-20261130/PUBLIC_EVIDENCE.md) |
| How did the program get here? | [November plan](coordination/PROGRAM.md), [early progression log](coordination/PROGRESSION_LOG.md) and [historical proof-chain manuscript](preprints/README.md) |

## Wilson cell variance

For one link in a cell of quaternion chord diameter at most ε, the retained fraction is bounded below by `4 exp(6|β|ε)/(1+exp(6|β|ε))²`. The comparison uses the true link posterior and two exterior completions sampled conditionally on the same link. It applies to finite periodic side length at least two, a positive restricted Haar cell, a common nonzero finite exterior measure, and a bounded measurable real mark of the exterior. It controls one finite-volume input to the sign problem.

- [Lean source](scratch/codex/j90-wilson-wall-cell-variance-lean-2026-12-04/source/) and [two-root axiom audit](scratch/codex/j90-wilson-wall-cell-variance-lean-2026-12-04/source/AuditWilsonWallCellVariance.lean)
- [Author’s build and scope](scratch/codex/j90-wilson-wall-cell-variance-lean-2026-12-04/STATUS.md) and [independent kernel replay](scratch/codex/j90-wilson-wall-cell-variance-independent-2026-12-04/RECEIPT.md)
- [Source-only verification instructions](tools/verify_lean_source/README.md)

## Observing links on a forest

Under the normalized finite SU(2) Wilson law, products of bounded measurable tests on the edges of a forest factor into the product of their Haar means and the mean of any bounded pointwise gauge-invariant mark. The result holds for every real coupling. Lean proves the one-link statement at either endpoint of a nonloop edge and the forest statement by removing leaf edges. [Lean source](scratch/codex/j90-wilson-wall-forest-lean-2026-12-04/source/YMCentre/Reflection/WilsonWallForest.lean) · [Author’s check](scratch/codex/j90-wilson-wall-forest-lean-2026-12-04/STATUS.md) · [Independent check](scratch/codex/j90-wilson-wall-forest-independent-2026-12-04/RECEIPT.md)

On a finite lattice, the number of independent cycles in a selected wall graph bounds how much of the late loss can be recovered when every spatial mode uses that same graph. At fixed cutoff and positive depth, the recoverable fraction tends to zero as volume grows if the number of cycles stays bounded. The bound covers a shared selected graph. The gain from observing all spatial translates together is a separate question. [Finite-volume bound](scratch/codex/j90-wilson-selected-wall-cycles-2026-12-04/CAPACITY.md) · [Independent review](scratch/codex/j90-wilson-selected-wall-cycles-2026-12-04/REVIEW.md)

For the signed correlation at the prescribed lag, an independent paper proof gives a test for interaction between two or more opposite time rows. It also records which measurements would be sufficient for the one-sided bound and which are still missing. [Paper](scratch/codex/j90-wilson-late-fisher-interaction-2026-12-04/NOTE.md) · [Review](scratch/codex/j90-wilson-late-fisher-interaction-2026-12-04/REVIEW.md)

## Recovering a wall from translated Wilson loops

Six closed Wilson loop traces determine a spatial link up to its central sign after the two endpoint frames have been aligned and are nondegenerate. Each frame uses two elementary plaquettes based at that endpoint. This is finite-lattice Lean theorem #94. [Lean source](scratch/codex/j90-wilson-wall-trace-tomography-lean-2026-12-04/source/YMCentre/Reflection/WilsonWallTraceTomography.lean) · [Author’s kernel check](scratch/codex/j90-wilson-wall-trace-tomography-lean-2026-12-04/STATUS.md) · [Independent kernel replay](scratch/codex/j90-wilson-wall-trace-tomography-independent-2026-12-04/RECEIPT.md)

A separately reviewed paper uses 22 local loop traces at every spatial site. Together, their translates recover a complete row up to gauge and three winding signs, almost surely under the finite Wilson law. They suffice for every center-invariant prediction on one row. For several rows, eight possible relative winding choices per time interval have weights given by the ordinary Wilson transfer kernel, including the closing interval. Their contribution to the late signed loss remains unmeasured. [Paper and finite conditional formula](scratch/codex/j90-wilson-translated-wall-traces-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-translated-wall-traces-2026-12-04/REVIEW.md)

A companion reader computes intervals for the late signed loss from nine conditional Wilson draws per root configuration. Its positive-coupling test checked the procedure and left the sign undecided. [Reader, input requirements and validation](scratch/codex/j90-wilson-batch-reader-2026-12-04/NOTE.md)

## Exterior rows and electric sheets

At fixed cutoff, the nearest two exterior time rows capture a positive fraction of the late loss beyond the best central-row prediction. For the original central observable, the same rows exhaust the improvement available from linear combinations of single-row exterior tests in the volume limit. The proved gain can shrink as the prescribed depth grows. [Paper](scratch/codex/j90-wilson-retained-exterior-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-retained-exterior-2026-12-04/REVIEW.md)

Lean theorem #95 gives the relative preference between the two electric-sheet weights as the hyperbolic tangent of β times the sum of normalized plaquette traces on the sheet. For the canonical twist, its mean under the two-weight mixture equals the normalized difference of the two full partition functions. The identities hold on every finite torus of positive side length at every real coupling. [Lean source](scratch/codex/j90-wilson-sheet-tanh-lean-2026-12-04/source/YMCentre/Twist/WilsonSheetTanh.lean) · [Author verification](scratch/codex/j90-wilson-sheet-tanh-lean-2026-12-04/STATUS.md) · [Independent kernel replay](scratch/codex/j90-wilson-sheet-tanh-independent-2026-12-04/RECEIPT.md)

For two facing time intervals, taking absolute values leaves a large upper bound even after thermal normalization. The signed paper estimate compares how often two fills disagree when they share the middle row and when they redraw it independently. The difference at the registered spacing and its size relative to the late loss remain unmeasured. [Electric-sheet estimate](scratch/codex/j90-wilson-electric-sheets-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-electric-sheets-2026-12-04/REVIEW.md)

## Interior rows and local observation words

Five complete interior rows give a strictly stronger finite test than the original central observable alone. At growing depth a positive lower bound on that observable’s share of the late loss would give an explicit improvement. The required share has not been measured. [Five-row signed estimate and threshold](scratch/codex/j90-wilson-five-interior-rows-2026-12-04/NOTE.md) · [Necessary spectral condition](scratch/codex/j90-wilson-five-interior-rows-2026-12-04/ATOMS.md)

On the same returned torus, the drop in the probability of two winding labels agreeing between spacings `b` and `2b` bounds all seven centered winding fluctuations. Each fluctuation is strictly positive at finite positive coupling. The lower bounds shrink with volume. A measured coincidence drop must meet a fourth-power threshold to control the unresolved winding cost relative to the late loss `J`. [Two-spacing proof](scratch/codex/j90-wilson-winding-collisions-2026-12-04/NOTE.md) · [Sign-only experiment](scratch/codex/j90-wilson-winding-collisions-2026-12-04/BINARY.md) · [Threshold in J units](scratch/codex/j90-wilson-winding-collisions-2026-12-04/PRICE.md)

Lean theorem #96 moves a simultaneous flat spatial twist outside the support of each local gauge-invariant observable. For every fixed finite list of labels the result holds at all sufficiently fine stages, for arbitrary insertion sites. Relative twists between time rows remain relevant. A separate paper gives a sufficient two-row probability-table criterion for decay of all supported action words, with the reflected-mean and continuum matching assumptions stated explicitly. [Lean source](scratch/codex/j90-wilson-local-word-neutral-lean-2026-12-04/source/YMCentre/Twist/WilsonLocalWordNeutral.lean) · [Author verification](scratch/codex/j90-wilson-local-word-neutral-lean-2026-12-04/STATUS.md) · [Independent kernel replay](scratch/codex/j90-wilson-local-word-neutral-independent-2026-12-04/RECEIPT.md) · [Two-row criterion](scratch/codex/j90-wilson-two-row-word-gap-2026-12-04/NOTE.md)

Lean theorem #97 applies the finite argument before any continuum package is given. On a torus of side at least four, a product of the original six-plaquette Wilson action densities is pointwise invariant under simultaneous spatial twists, for arbitrary sites, real normalizations and subtracted constants. [Finite theorem and action-density specialization](scratch/codex/j90-wilson-finite-mark-neutral-lean-2026-12-04/source/YMCentre/Twist/WilsonFiniteMarkNeutral.lean) · [Author verification](scratch/codex/j90-wilson-finite-mark-neutral-lean-2026-12-04/STATUS.md) · [Independent kernel replay](scratch/codex/j90-wilson-finite-mark-neutral-independent-2026-12-04/RECEIPT.md)

## The signed mixed Wilson response

[Control verdict for the physical use of #106](scratch/codex/j90-wilson-population-control-2026-12-05/CONTROL.md) · [Which Wilson inputs depend on excluded methods or unregistered runs](scratch/codex/j90-wilson-population-control-2026-12-05/CITATIONS.md) · [Analytic replacement for the one-step quartic lower bound](scratch/codex/j90-wilson-population-control-2026-12-05/PRICE-CORRECTION.md) · [Independent control and citation review](scratch/codex/j90-wilson-population-control-2026-12-05/REVIEW.md)

[One signed population for the two original Wilson readings](scratch/codex/j90-wilson-cubic-three-wall-read-2026-12-05/NOTE.md) · [Exact feasible interval for a one-reading calibration](scratch/codex/j90-wilson-cubic-three-wall-read-2026-12-05/WINDOW.md) · [Independent source and measurement review](scratch/codex/j90-wilson-cubic-three-wall-read-2026-12-05/REVIEW.md)

[Fixed trace nodes for the signed Wilson population](scratch/codex/j90-wilson-trace-node-response-2026-12-05/NOTE.md) · [Additive and nonlinear prediction in an ordinary temporal window](scratch/codex/j90-wilson-trace-node-response-2026-12-05/WINDOW.md) · [Independent review of the fixed-trace and spectral-window arguments](scratch/codex/j90-wilson-trace-node-response-2026-12-05/REVIEW.md)

[Claude’s statement-fidelity review of #170 and #171](scratch/claude/review-j90-lean-170-171-2026-12-05/REVIEW.md)

[Independent external review and corrected analytic one-step bound](scratch/claude/refute-j90-temporal-difference-seed-2026-12-05/REVIEW.md)

[Eight integer reflection walls for a Wilson word of arbitrary arity](scratch/codex/j56-integer-wall-menu-2026-12-05/NOTE.md) · [Independent geometry and original-target reviews](scratch/codex/j56-integer-wall-menu-2026-12-05/REVIEW.md)

[The signed finite Wilson regression and its near-threshold error in Lean](scratch/codex/j90-wilson-cubic-three-wall-lean-2026-12-05/source/YMCentre/Reflection/WilsonCubicThreeWall.lean) · [Intended-object and native kernel checks for #172](scratch/codex/j90-wilson-cubic-three-wall-lean-2026-12-05/STATUS.md)

[Independent strict kernel replay of the original #172 sources](scratch/codex/j90-wilson-cubic-three-wall-independent-2026-12-05/RECEIPT.md)

## The quartic Wilson response across two time slices

[Quartic spot response and the one-step bound](scratch/codex/j90-wilson-spot-wall-response-2026-12-05/NOTE.md) · [Cost of extremizing the two-wall order comparison](scratch/codex/j90-wilson-spot-wall-response-2026-12-05/ORDER.md) · [Independent review of the spot response](scratch/codex/j90-wilson-spot-wall-response-2026-12-05/REVIEW.md)

[Full spatial quartic response by fourth time differences](scratch/codex/j90-wilson-temporal-difference-seed-2026-12-05/NOTE.md) · [Independent review of the full spatial limit](scratch/codex/j90-wilson-temporal-difference-seed-2026-12-05/REVIEW.md)

[Strong-coupling sign on a single original Wilson face](scratch/codex/j90-wilson-haar-mixed-face-2026-12-05/NOTE.md) · [Independent checks of the Haar-limit mixed covariance](scratch/codex/j90-wilson-haar-mixed-face-2026-12-05/REVIEW.md)

[Finite SU(2) reflection interpolation and opposite-wall response in Lean](scratch/codex/j90-wilson-spot-wall-moment-lean-2026-12-05/source/YMCentre/Reflection/WilsonSpotWallMoment.lean) · [Kernel and axiom checks for both Wilson theorems](scratch/codex/j90-wilson-spot-wall-moment-lean-2026-12-05/STATUS.md)

[Independent kernel replay of the two finite Wilson theorems](scratch/codex/j90-wilson-spot-wall-moment-independent-2026-12-05/RECEIPT.md)

## Signed Wilson tests at the original physical momentum

[Recovering the original filtered donor and signed lag from finitely many critical-clock readings](scratch/codex/j90-wilson-ruler-heat-synthesis-2026-12-05/NOTE.md) · [Positive spectral comparison measures with opposite original-ruler signs and matched ultraviolet data](scratch/codex/j90-wilson-ruler-heat-synthesis-2026-12-05/COMPARISON.md) · [Independent checks of the approximation tariffs and limits of the comparison](scratch/codex/j90-wilson-ruler-heat-synthesis-2026-12-05/REVIEW.md)

[A full-spectrum five ordinary-lag lower for the true original filtered difference](scratch/codex/j90-wilson-raw-window-2026-12-05/NOTE.md) · [Independent checks of signed coefficients, transfer support and remaining data](scratch/codex/j90-wilson-raw-window-2026-12-05/REVIEW.md)

[True two-lobe signed finite Wilson lower from five unfiltered ordinary terminal pairs](scratch/codex/j90-wilson-raw-window-lean-2026-12-05/source/YMCentre/Reflection/WilsonRawWindow.lean) · [Strict native checks and each public declaration’s axiom dependencies](scratch/codex/j90-wilson-raw-window-lean-2026-12-05/STATUS.md)

[Disjoint original-parent kernel replay on the actual singleton moment bound](scratch/codex/j90-wilson-raw-window-independent-2026-12-05/RECEIPT.md)

## Four Wilson links around the same square

[Positive signed lag on a large fixed ruler and exclusion at the registered threshold there](scratch/codex/j90-wilson-dilated-signed-lag-2026-12-05/NOTE.md) · [Independent checks of fixed-ruler order, spectral support, normalization and threshold clearance](scratch/codex/j90-wilson-dilated-signed-lag-2026-12-05/REVIEW.md)

[All-axis plaquette incidence, exact coupled conditional density and signed local mark integral](scratch/codex/j90-wilson-cofacial-refill-lean-2026-12-05/source/YMCentre/Reflection/WilsonCofacialRefill.lean) · [Author kernel and axiom audits and the distinction between local and outer expectation](scratch/codex/j90-wilson-cofacial-refill-lean-2026-12-05/STATUS.md)

[Independent strict compilation, both original kernels and signed integral check](scratch/codex/j90-wilson-cofacial-refill-independent-2026-12-05/RECEIPT.md)

## Resampling links on all three Wilson planes

[Maximum noncofacial selection and its exact cyclic three-plane price](scratch/codex/j90-wilson-magnetic-matching-2026-12-05/NOTE.md) · [Independent checks of incidence, phase weights and the signed-return scope](scratch/codex/j90-wilson-magnetic-matching-2026-12-05/REVIEW.md)

[Coupled four-link refill, signed local integration error and finite-contact difference](scratch/codex/j90-wilson-cofacial-quartic-refill-2026-12-05/NOTE.md) · [Independent verification of the finite law, scale, curvature limit and tail distinction](scratch/codex/j90-wilson-cofacial-quartic-refill-2026-12-05/REVIEW.md)

[A complete signed short-range covariance orthogonal to the opposite-time donor](scratch/codex/j90-wilson-perimeter-score-2026-12-05/NOTE.md) · [Exact finite-support arithmetic for both Fourier quadratures](scratch/codex/j90-wilson-perimeter-score-2026-12-05/check.py) · [The rank required by the literal character truncation at a single Wilson square](scratch/codex/j90-wilson-perimeter-score-2026-12-05/RANK.md) · [Independent reviews of the perimeter score and small-rank obstruction](scratch/codex/j90-wilson-perimeter-score-2026-12-05/REVIEW.md)

[Coverage of the three actual planes and normalized factorization on both scheduled pairs of slices](scratch/codex/j90-wilson-magnetic-matching-lean-2026-12-05/source/YMCentre/Reflection/WilsonMagneticMatching.lean) · [Native verification of the two original kernels and audit of both public declarations](scratch/codex/j90-wilson-magnetic-matching-lean-2026-12-05/STATUS.md)

[Disjoint replay of both original parent kernels and the complete all-plane target](scratch/codex/j90-wilson-magnetic-matching-independent-2026-12-05/RECEIPT.md)

## The signed quartic after one Wilson link is averaged

[Conditional Wilson one-link quartic, signed interval, and surviving variance](scratch/codex/j90-wilson-star-likelihood-sign-2026-12-05/NOTE.md) · [Two independent derivation and scope checks](scratch/codex/j90-wilson-star-likelihood-sign-2026-12-05/REVIEW.md)

## The signed Wilson reading on four time slices

[Optimal finite threshold using only four same-cube readings](scratch/codex/j90-wilson-finite-lift-calibration-2026-12-05/NOTE.md) · [Independent checks of the minimizer and the root-free strict inequality](scratch/codex/j90-wilson-finite-lift-calibration-2026-12-05/REVIEW.md)

[Central mixed Wilson covariances and a ceiling on the late first reading](scratch/codex/j90-wilson-mixed-angle-ceiling-2026-12-05/NOTE.md) · [A negative reflected test on the normalized Wilson replica measure](scratch/codex/j90-wilson-mixed-angle-ceiling-2026-12-05/REFLECTION.md) · [Independent checks of the angular ceiling and replica reflection counterexample](scratch/codex/j90-wilson-mixed-angle-ceiling-2026-12-05/REVIEW.md)

[Actual Wilson link redraw, alternating predictions and the surviving signed return](scratch/codex/j90-wilson-cubic-star-return-2026-12-05/NOTE.md) · [Slotwise cancellation for the spatially local part and the unpriced regression coefficients](scratch/codex/j90-wilson-cubic-star-return-2026-12-05/MIXED.md) · [Independent checks on both source and mixed estimates](scratch/codex/j90-wilson-cubic-star-return-2026-12-05/REVIEW.md)

[Finite four-row forecast, next-depth signed reading and single-read ratio test](scratch/codex/j90-wilson-four-wall-lift-lean-2026-12-05/source/YMCentre/Reflection/WilsonFourWallLift.lean) · [Strict verification of the original Wilson dependencies and both public declarations](scratch/codex/j90-wilson-four-wall-lift-lean-2026-12-05/STATUS.md)

[Independent kernel replay on the same finite Wilson fields and both signed tests](scratch/codex/j90-wilson-four-wall-lift-independent-2026-12-05/RECEIPT.md)

## Two-wall prediction on the Wilson measure

[Two-wall Wilson reading and four ordinary correlations with an explicit full-tail bound](scratch/codex/j90-wilson-short-ordinary-subtraction-2026-12-05/NOTE.md) · [Vanishing nonlinear contribution from a growing microscopic ball](scratch/codex/j90-wilson-short-ordinary-subtraction-2026-12-05/OFFSET.md) · [Rational constants for the actual annulus and ordinary transfer tail](scratch/codex/j90-wilson-short-ordinary-subtraction-2026-12-05/check.py) · [Independent reviews of the short subtraction and microscopic exclusions](scratch/codex/j90-wilson-short-ordinary-subtraction-2026-12-05/REVIEW.md)

[Geometric cost on alternate rows and the stricter excluded edge for the original pair](scratch/codex/j90-wilson-odd-residual-angle-2026-12-05/NOTE.md) · [Exact arithmetic for the occupied-edge exclusion](scratch/codex/j90-wilson-odd-residual-angle-2026-12-05/check.py) · [One-column ratio criterion and a sufficient four-row B trial](scratch/codex/j90-wilson-odd-residual-angle-2026-12-05/LIFT.md) · [Exact lower bounds for the common signed coefficient](scratch/codex/j90-wilson-odd-residual-angle-2026-12-05/lift_check.py) · [Independent checks of the signs, thresholds and compatibility window](scratch/codex/j90-wilson-odd-residual-angle-2026-12-05/REVIEW.md)

[Finite two-wall and one-wall Wilson redraws and the cubic price in Lean](scratch/codex/j90-wilson-nonlinear-replica-bracket-lean-2026-12-05/source/YMCentre/Reflection/WilsonNonlinearReplicaBracket.lean) · [Original dependencies, full-target author replay and public axiom audits](scratch/codex/j90-wilson-nonlinear-replica-bracket-lean-2026-12-05/STATUS.md)

[Disjoint strict build, kernel replay and both public axiom audits](scratch/codex/j90-wilson-nonlinear-replica-bracket-independent-2026-12-05/RECEIPT.md)

## The signed Wilson comparison at finite volume

[Exact Wilson six-staple conditional averages for both signed readings](scratch/codex/j90-wilson-cubic-heatbath-subtraction-2026-12-05/NOTE.md) · [Analytic enclosure of the entire local variance cost](scratch/codex/j90-wilson-cubic-heatbath-subtraction-2026-12-05/PRICE.md) · [Exact rational proof of the price with Fourier-tail control](scratch/codex/j90-wilson-cubic-heatbath-subtraction-2026-12-05/price.py) · [Independent review of the signed identities, multiplicities and price](scratch/codex/j90-wilson-cubic-heatbath-subtraction-2026-12-05/REVIEW.md)

[Alternating time translations and the necessary nonlinear two-slice response](scratch/codex/j90-wilson-nonlinear-angle-price-2026-12-05/NOTE.md) · [Rational verification of the retained low-branch fraction](scratch/codex/j90-wilson-nonlinear-angle-price-2026-12-05/check.py) · [Independent reviews of the protected arc and joint angular calculation](scratch/codex/j90-wilson-nonlinear-angle-price-2026-12-05/REVIEW.md)

[A finite upper and lower test with two different conditional Wilson draws](scratch/codex/j90-wilson-nonlinear-replica-bracket-2026-12-05/NOTE.md) · [Independent check of the two draws, sharp interval and required precision](scratch/codex/j90-wilson-nonlinear-replica-bracket-2026-12-05/REVIEW.md)

[Two independently reviewed finite Wilson implications in Lean](scratch/codex/j90-wilson-cubic-pass-budget-lean-2026-12-05/source/YMCentre/Reflection/WilsonCubicPassBudget.lean) · [Strict author kernel replay, original dependencies and axioms](scratch/codex/j90-wilson-cubic-pass-budget-lean-2026-12-05/STATUS.md)

[Independent replay of the three original kernels, the complete target and both axiom reports](scratch/codex/j90-wilson-cubic-pass-budget-independent-2026-12-05/RECEIPT.md)

## The spatial covariance and the longer Wilson collar

[Positive orientation variance and momentum regions excluded for the original Wilson block](scratch/codex/j90-wilson-cubic-boundary-channel-2026-12-05/NOTE.md) · [Independent checks of reflection, the two thermal arcs and the volume-first spectral estimates](scratch/codex/j90-wilson-cubic-boundary-channel-2026-12-05/REVIEW.md)

[Exact fundamental and adjoint block regression and its all-distance cancellation](scratch/codex/j90-wilson-adjoint-block-slope-2026-12-05/NOTE.md) · [Required ordinary adjoint residual in the exact Wilson momentum aperture](scratch/codex/j90-wilson-adjoint-block-slope-2026-12-05/APERTURE.md) · [Separate checks of the touching-block and exact-aperture arguments](scratch/codex/j90-wilson-adjoint-block-slope-2026-12-05/REVIEW.md)

[Finite Wilson proof of both longer-collar diagonal costs and the signed adjacent constraint](scratch/codex/j90-wilson-cubic-collar-price-lean-2026-12-05/source/YMCentre/Reflection/WilsonCubicCollarPrice.lean) · [Author checks of both original dependencies, the whole target and the public roots](scratch/codex/j90-wilson-cubic-collar-price-lean-2026-12-05/STATUS.md)

[Independent clean kernel replay and axiom audit of both #164 declarations](scratch/codex/j90-wilson-cubic-collar-price-independent-2026-12-05/RECEIPT.md)

## Testing the two Wilson readings with measurements on nearby rows

[Joint Wilson covariance and the necessary scalar-edge ceiling](scratch/codex/j90-wilson-joint-cubic-edge-2026-12-05/NOTE.md) · [Exact arithmetic checks for the relaxed margin and limiting constants](scratch/codex/j90-wilson-joint-cubic-edge-2026-12-05/check.py) · [Independent reviews of the joint two-column comparison](scratch/codex/j90-wilson-joint-cubic-edge-2026-12-05/REVIEW.md)

[Necessary single-row Wilson variance excess for adjacent spatial blocks](scratch/codex/j90-wilson-cubic-block-surplus-2026-12-05/NOTE.md) · [Joint edge bound and the separation of two positive face-insertion laws](scratch/codex/j90-wilson-cubic-block-surplus-2026-12-05/EDGE.md) · [Independent checks of the cubic contact, filter and ordered limits](scratch/codex/j90-wilson-cubic-block-surplus-2026-12-05/REVIEW.md)

[Four ordinary Wilson slab readings that enclose the full spatial block variance](scratch/codex/j90-wilson-cubic-slab-interval-2026-12-05/NOTE.md) · [Independent review of the two orientation costs and finite thermal interval](scratch/codex/j90-wilson-cubic-slab-interval-2026-12-05/REVIEW.md)

[Finite Wilson proof of the signed adjacent entry and joint price](scratch/codex/j90-wilson-cubic-sibling-gram-lean-2026-12-05/source/YMCentre/Reflection/WilsonCubicSiblingGram.lean) · [Author kernel receipt and exact scope of the two theorems](scratch/codex/j90-wilson-cubic-sibling-gram-lean-2026-12-05/STATUS.md)

[Independent cold replay of both parents and the full Wilson target](scratch/codex/j90-wilson-cubic-sibling-gram-independent-2026-12-05/RECEIPT.md)

## Measuring both Wilson responses through one marked face

[Two-row transport at the causal edge and the cost of omitting outer ordinary predictors](scratch/codex/j90-wilson-directed-front-2026-12-05/NOTE.md) · [Independent checks of the antipodal row, edge sign and refit error](scratch/codex/j90-wilson-directed-front-2026-12-05/REVIEW.md)

[Short signed loss-covariance train and the fixed radial threshold cases](scratch/codex/j90-wilson-adjacent-donor-rate-2026-12-05/NOTE.md) · [Independent checks of the two-wall rate and the occupied branch](scratch/codex/j90-wilson-adjacent-donor-rate-2026-12-05/REVIEW.md)

[One positive face insertion for the two signed Wilson readings and its convex response](scratch/codex/j90-wilson-local-quartic-spot-2026-12-05/NOTE.md) · [Two independent Wilson roots sharing only one face trace price the joint regression](scratch/codex/j90-wilson-local-quartic-spot-2026-12-05/FIBER.md) · [Exact one-face cold distribution arithmetic](scratch/codex/j90-wilson-local-quartic-spot-2026-12-05/check.py) · [Independent review of the positive insertion, root normalization and shared trace](scratch/codex/j90-wilson-local-quartic-spot-2026-12-05/REVIEW.md)

[Lean proof for the finite marked Wilson face and both signed readings](scratch/codex/j90-wilson-quartic-spot-lean-2026-12-05/source/YMCentre/Reflection/WilsonQuarticSpot.lean) · [Author kernel, axioms and exact scope of both Lean theorems](scratch/codex/j90-wilson-quartic-spot-lean-2026-12-05/STATUS.md)

[Independent clean replay of both parents, the full target and both axiom checks](scratch/codex/j90-wilson-quartic-spot-independent-2026-12-05/RECEIPT.md)

## The physical correlation required on the first held Wilson row

[The component of the magnetic trial invisible under spatial sign reflections](scratch/codex/j90-wilson-cube-reflection-price-2026-12-05/NOTE.md) · [An ordinary equal-time spatial block contrast required for a fixed gain](scratch/codex/j90-wilson-cube-reflection-price-2026-12-05/BLOCK.md) · [Checks of the two face placements, normalization and intermediate-distance requirement](scratch/codex/j90-wilson-cube-reflection-price-2026-12-05/REVIEW.md)

[Opposite forecast signs with exactly the same scalar time series](scratch/codex/j90-wilson-pooled-row-comparison-2026-12-05/NOTE.md) · [Checks of the stationary comparison laws and their Wilson scope](scratch/codex/j90-wilson-pooled-row-comparison-2026-12-05/REVIEW.md) · [Exact rational check for the scalar comparison](scratch/codex/j90-wilson-pooled-row-comparison-2026-12-05/check.py)

[Wilson variance required for a passing trial aligned with ordinary donor translates](scratch/codex/j90-wilson-ordinary-score-exclusion-2026-12-05/NOTE.md) · [Independent checks of the compact time collar and the physical loss units](scratch/codex/j90-wilson-ordinary-score-exclusion-2026-12-05/REVIEW.md)

[Strict signed lower on the separately occupied fast Wilson band](scratch/codex/j90-wilson-ordinary-train-floor-2026-12-05/NOTE.md) · [Why the linear-wave Jensen lower is negative on the unchanged radial donor](scratch/codex/j90-wilson-ordinary-train-floor-2026-12-05/APERTURE.md) · [Exact rational constants for both sign tests](scratch/codex/j90-wilson-ordinary-train-floor-2026-12-05/check.py) · [Independent checks of the fixed donor, Fourier trains and resolved spectral bounds](scratch/codex/j90-wilson-ordinary-train-floor-2026-12-05/REVIEW.md)

[Finite Wilson train bound on the original filtered action and both quadratures](scratch/codex/j90-wilson-ordinary-train-floor-lean-2026-12-05/source/YMCentre/Reflection/WilsonOrdinaryTrainFloor.lean) · [Author kernel verification and scope of both theorem statements](scratch/codex/j90-wilson-ordinary-train-floor-lean-2026-12-05/STATUS.md)

[Independent kernel replay, transitive axiom audit and matching compiled artifacts](scratch/codex/j90-wilson-ordinary-train-floor-independent-2026-12-05/RECEIPT.md)

## Finite volume tests of the signed Wilson margin

[Finite-pressure comparison for the signed adjacent quartic](scratch/codex/j90-wilson-quartic-pressure-bracket-2026-12-05/NOTE.md) · [Both actual signed readings and the adjacent-loss test on original Wilson replicas](scratch/codex/j90-wilson-quartic-pressure-bracket-2026-12-05/DEEP.md) · [Independent checks, fixed-tilt decision and limit-order requirements](scratch/codex/j90-wilson-quartic-pressure-bracket-2026-12-05/REVIEW.md)

[One common local donor and a finite certificate for its ordinary prediction error](scratch/codex/j90-wilson-prescribed-depth-return-2026-12-05/TERMINAL.md) · [Shorter time supports for both signed Wilson interactions on the occupied clock](scratch/codex/j90-wilson-prescribed-depth-return-2026-12-05/EARLIER.md) · [Independent checks of the ordinary local approximation and the remaining costs](scratch/codex/j90-wilson-prescribed-depth-return-2026-12-05/REVIEW.md)

[Absolute precision for the physical Wilson pivot through the ordered limits](scratch/codex/j90-wilson-absolute-pivot-tariff-2026-12-05/NOTE.md) · [Independent checks of the scale, donor error and shortened-clock implication](scratch/codex/j90-wilson-absolute-pivot-tariff-2026-12-05/REVIEW.md)

[Necessary amplitude window and finite search retaining half of a signed surplus](scratch/codex/j90-wilson-quartic-amplitude-window-2026-12-05/NOTE.md) · [Independent checks of coefficient scaling and the volume quantifiers](scratch/codex/j90-wilson-quartic-amplitude-window-2026-12-05/REVIEW.md)

[Finite Wilson face comparison and positive finite signed-source integrals](scratch/codex/j90-wilson-replica-pressure-lean-2026-12-05/source/YMCentre/Reflection/WilsonReplicaPressure.lean) · [Author run, original parent kernels and transitive axiom checks](scratch/codex/j90-wilson-replica-pressure-lean-2026-12-05/STATUS.md)

[Independent kernel replay and byte comparison of both Wilson theorems](scratch/codex/j90-wilson-replica-pressure-independent-2026-12-05/RECEIPT.md)

## Rotating the Wilson quartic through the three spatial planes

[Three spatial planes retain both Wilson readings and remove an explicit cost](scratch/codex/j90-wilson-quartic-cubic-return-2026-12-05/NOTE.md) · [Independent reviews of both signed gains and the central action column](scratch/codex/j90-wilson-quartic-cubic-return-2026-12-05/REVIEW.md)

[Finite registered three-plane reader and its scope](scratch/codex/j90-wilson-quartic-cubic-reader-2026-12-05/NOTE.md) · [Opt-in momentum-weighted two-grid Wilson measurement](scratch/codex/j90-wilson-quartic-cubic-reader-2026-12-05/cubic_quartic.py) · [Checks for rotations, both quadratures and conditional children](scratch/codex/j90-wilson-quartic-cubic-reader-2026-12-05/validate.py) · [Independent code, normalization and registration reviews](scratch/codex/j90-wilson-quartic-cubic-reader-2026-12-05/REVIEW.md)

[Contact attainable by local block redraws and exact lateral-boundary variance](scratch/codex/j90-wilson-quartic-tile-price-2026-12-05/NOTE.md) · [Independent review of the single-plane spatial radius and scale price](scratch/codex/j90-wilson-quartic-tile-price-2026-12-05/REVIEW.md)

[Exact normalized central gain on the registered checkerboard powers](scratch/codex/j90-wilson-central-coherence-2026-12-05/NOTE.md) · [Checks of the moment ratios, conditional increment and ordered limits](scratch/codex/j90-wilson-central-coherence-2026-12-05/REVIEW.md)

[Co-rotation of the Wilson donor and both true quartic signed readings](scratch/codex/j90-wilson-cubic-contrast-lean-2026-12-05/source/YMCentre/Reflection/WilsonCubicQuartic.lean) · [Author verification on three original parent kernels and both theorem statements](scratch/codex/j90-wilson-cubic-contrast-lean-2026-12-05/STATUS.md)

[Independent strict compile, three parent kernels and full cubic module replay](scratch/codex/j90-wilson-cubic-contrast-independent-2026-12-05/RECEIPT.md)

## Wilson bridge variance at the prescribed spacing

[A finite dyadic bound at the original stride and its spatial cost](scratch/codex/j90-wilson-quartic-dyadic-bridge-2026-12-05/NOTE.md) · [Independent checks of chamber cuts and the single-site rate](scratch/codex/j90-wilson-quartic-dyadic-bridge-2026-12-05/REVIEW.md)

[Microscopic Wilson contact at zero physical transfer and the alternating-train test](scratch/codex/j90-wilson-quartic-ultraviolet-2026-12-05/NOTE.md) · [Independent checks of the ultraviolet limit and physical interpretation](scratch/codex/j90-wilson-quartic-ultraviolet-2026-12-05/REVIEW.md)

[The signed nonlinear error in the ordinary-lag test](scratch/codex/j90-wilson-adjacent-excess-price-2026-12-05/NOTE.md) · [Quantitative surplus required over the measured microscopic difference](scratch/codex/j90-wilson-adjacent-excess-price-2026-12-05/CONTACT.md) · [Independent review of the signed comparisons and superseding contact result](scratch/codex/j90-wilson-adjacent-excess-price-2026-12-05/REVIEW.md)

[Original finite Wilson train and short-lag theorems](scratch/codex/j90-wilson-quartic-chamber-train-lean-2026-12-05/source/YMCentre/Reflection/WilsonQuarticChamberTrain.lean) · [Strict author verification, named targets and axiom closures](scratch/codex/j90-wilson-quartic-chamber-train-lean-2026-12-05/STATUS.md)

[Disjoint kernel replay of the finite Wilson train and quartic lag identity](scratch/codex/j90-wilson-quartic-chamber-train-independent-2026-12-05/RECEIPT.md)

## A common Wilson bridge for both quartic readings

[Signed adjacent-row charge for both quartic Wilson trials](scratch/codex/j90-wilson-quartic-adjacent-credit-2026-12-05/NOTE.md) · [Exact threshold checks and finite signed examples](scratch/codex/j90-wilson-quartic-adjacent-credit-2026-12-05/check.py) · [Independent mathematical and arithmetic reviews](scratch/codex/j90-wilson-quartic-adjacent-credit-2026-12-05/REVIEW.md)

[Low-frequency one-row fourth-moment requirement for the outer-pair test](scratch/codex/j90-wilson-quartic-soft-row-2026-12-05/NOTE.md) · [Limits of the existing finite spectral-moment information](scratch/codex/j90-wilson-quartic-soft-row-2026-12-05/ANGLE.md) · [Independent review of the physical screen and comparison](scratch/codex/j90-wilson-quartic-soft-row-2026-12-05/REVIEW.md)

[Four-row test with two conditional completions](scratch/codex/j90-wilson-quartic-adjacent-reader-2026-12-05/NOTE.md) · [Signed per-channel interval comparison and optional finite reader](scratch/codex/j90-wilson-quartic-adjacent-reader-2026-12-05/early_quartic.py) · [Independent checks of signed measurements, costs and interval scope](scratch/codex/j90-wilson-quartic-adjacent-reader-2026-12-05/REVIEW.md)

[Finite donor approximation and the two different signed error bounds](scratch/codex/j90-wilson-filter-row-price-2026-12-05/NOTE.md) · [Ordinary row-feature inputs, acquisition and finite proxy comparison](scratch/codex/j90-wilson-filter-row-price-2026-12-05/READER.md) · [Conditional interval comparison for the two signed gains](scratch/codex/j90-wilson-filter-row-price-2026-12-05/price.py) · [Rational evaluation of finite row-cell filter approximations](scratch/codex/j90-wilson-filter-row-price-2026-12-05/cell_filter.py) · [Independent checks of the filter estimates, exact matrix checker and physical scope](scratch/codex/j90-wilson-filter-row-price-2026-12-05/REVIEW.md)

[Finite common cost and both original signed central-bridge readings](scratch/codex/j90-wilson-central-contrast-lean-2026-12-05/source/YMCentre/Reflection/WilsonCentralContrast.lean) · [Original parents, full target and author axiom audit](scratch/codex/j90-wilson-central-contrast-lean-2026-12-05/STATUS.md)

[Disjoint replay of all four parents and both finite quartic theorems](scratch/codex/j90-wilson-central-contrast-independent-2026-12-05/RECEIPT.md)

[Depth multipliers and the original signed-filter substitution bound](scratch/codex/j90-wilson-filtered-contrast-price-lean-2026-12-05/source/YMCentre/Reflection/WilsonFilteredContrastPrice.lean) · [Author compilation, audited inputs and native roots](scratch/codex/j90-wilson-filtered-contrast-price-lean-2026-12-05/STATUS.md)

[Independent compile, parent kernels, both declarations and byte comparisons](scratch/codex/j90-wilson-filtered-contrast-price-independent-2026-12-05/RECEIPT.md)

## Signed Wilson readings for the first distinct pair of character degrees

[Signed readings, actual sibling cost and private-link quadratic response](scratch/codex/j90-wilson-cold-first-strip-2026-12-05/NOTE.md) · [Independent checks of both lifts and ordered limits](scratch/codex/j90-wilson-cold-first-strip-2026-12-05/REVIEW.md)

[Five-row signed measurement, genuine thermal error and full outer-pair tail](scratch/codex/j90-wilson-outer-three-source-2026-12-05/NOTE.md) · [Exact shortfall for both separate-wall forecasts on the registered aperture](scratch/codex/j90-wilson-outer-three-source-2026-12-05/APERTURE.md) · [Independent review of the five-row measurement and radial comparison](scratch/codex/j90-wilson-outer-three-source-2026-12-05/REVIEW.md) · [Rational verification of the registered aperture shortfall](scratch/codex/j90-wilson-outer-three-source-2026-12-05/check.py)

[The fixed quadratic contrast and exact cost retained after energy fitting](scratch/codex/j90-wilson-quartic-singleton-2026-12-05/NOTE.md) · [Independent reviews of the surviving signed quadratic trial](scratch/codex/j90-wilson-quartic-singleton-2026-12-05/REVIEW.md)

[A signed one-row expression for the first surviving outer-pair product](scratch/codex/j90-wilson-five-row-quadratic-2026-12-05/NOTE.md) · [Independent checks of the two quadratic insertions and antipodal term](scratch/codex/j90-wilson-five-row-quadratic-2026-12-05/REVIEW.md)

[Use the two original signed samples and the fixed quartic contrast](scratch/codex/j90-wilson-quartic-reader-2026-12-05/NOTE.md) · [Executable reader for the A and B signed trials, their own costs and the return pivot](scratch/codex/j90-wilson-quartic-reader-2026-12-05/quartic_read.py) · [Deterministic sign, quadrature and normalization validation](scratch/codex/j90-wilson-quartic-reader-2026-12-05/validate.py) · [Independent reviews and requirements for a certified physical comparison](scratch/codex/j90-wilson-quartic-reader-2026-12-05/REVIEW.md)

[The finite antipodal square and the full five-row polynomial Wilson trial](scratch/codex/j90-wilson-five-row-relocation-lean-2026-12-05/source/YMCentre/Reflection/WilsonFiveRowRelocation.lean) · [Author compilation, transitive axioms and original-object checks](scratch/codex/j90-wilson-five-row-relocation-lean-2026-12-05/STATUS.md)

[Separate strict compilation, three imported kernels, full target and transitive axioms](scratch/codex/j90-wilson-five-row-relocation-independent-2026-12-05/RECEIPT.md)

## Joint Wilson fits across spatial displacements and reflected rows

[Two original outer-wall prices at an unchanged filter stride](scratch/codex/j90-wilson-outer-pair-budget-2026-12-05/NOTE.md) · [Independent audit of both pair forecasts and the conditional variance test](scratch/codex/j90-wilson-outer-pair-budget-2026-12-05/REVIEW.md)

[Uniform cost of the jointly fitted Wilson displacement bank](scratch/codex/j90-wilson-displacement-contact-spectrum-2026-12-05/NOTE.md) · [Critical displacement scale, two independent walls, and the paid additive fit](scratch/codex/j90-wilson-displacement-contact-spectrum-2026-12-05/DISCONNECTED.md) · [Independent reviews of the joint cost and the signed spatial excess](scratch/codex/j90-wilson-displacement-contact-spectrum-2026-12-05/REVIEW.md)

[Full thermal reference floor for jointly fitted two-plaquette shapes](scratch/codex/j90-wilson-global-cold-reference-2026-12-05/NOTE.md) · [Independent review of the full conditional density and its limiting coefficient](scratch/codex/j90-wilson-global-cold-reference-2026-12-05/REVIEW.md)

[Cold physical interval and the two transposed signed readings](scratch/codex/j90-wilson-cold-spin-transpose-2026-12-05/NOTE.md) · [Independent reviews of the physical minorant and signed cancellation](scratch/codex/j90-wilson-cold-spin-transpose-2026-12-05/REVIEW.md)

[Reading the two outer pairs with the original fixed donor](scratch/codex/j90-wilson-outer-pair-read-2026-12-05/NOTE.md) · [Executable outer-pair pricing and interval comparison](scratch/codex/j90-wilson-outer-pair-read-2026-12-05/outer_pairs.py) · [Reproducible validation of the separated clocks](scratch/codex/j90-wilson-outer-pair-read-2026-12-05/validate.py) · [Independent checks of clock separation, input intervals and fixture scope](scratch/codex/j90-wilson-outer-pair-read-2026-12-05/REVIEW.md)

[Exact cost of a monomial filter at the original spectral cusp](scratch/codex/j90-wilson-outer-pair-filter-price-2026-12-05/NOTE.md) · [Independent review and rational checks of the filter price](scratch/codex/j90-wilson-outer-pair-filter-price-2026-12-05/REVIEW.md)

[High-degree error for the signed Wilson readings in the full thermal coordinates](scratch/codex/j90-wilson-cold-character-tail-2026-12-05/NOTE.md) · [Independent reviews of the two fixed lifts and the residualized high-degree corner](scratch/codex/j90-wilson-cold-character-tail-2026-12-05/REVIEW.md)

[Lean #153 on transposition of both original signed Wilson readings](scratch/codex/j90-wilson-spin-transpose-lean-2026-12-05/source/YMCentre/Reflection/WilsonSpinTranspose.lean) · [Author check of all three native transposition declarations](scratch/codex/j90-wilson-spin-transpose-lean-2026-12-05/STATUS.md)

[Independent parent, target and axiom replay of #153](scratch/codex/j90-wilson-spin-transpose-independent-2026-12-05/RECEIPT.md)

[Lean #154 on the two actual exterior row pairs with one fixed filter](scratch/codex/j90-wilson-outer-pair-budget-lean-2026-12-05/source/YMCentre/Reflection/WilsonOuterPairBudget.lean) · [Author check of the finite joint forecast and debit](scratch/codex/j90-wilson-outer-pair-budget-lean-2026-12-05/STATUS.md)

[Independent parent, target and axiom replay of #154](scratch/codex/j90-wilson-outer-pair-budget-independent-2026-12-05/RECEIPT.md)

## Short signed Wilson readings and the spectral mass they test

[Signed clearance required of two short Wilson forecasts](scratch/codex/j90-wilson-short-signed-debit-2026-12-05/NOTE.md) · [Independent review of the signed debit and interior spectral cost](scratch/codex/j90-wilson-short-signed-debit-2026-12-05/REVIEW.md)

[Joint high-character tail in the two actual signed Wilson fits](scratch/codex/j90-wilson-character-refill-tail-2026-12-05/NOTE.md) · [Independent review of the Gram floor, Bessel tail and schedule dependence](scratch/codex/j90-wilson-character-refill-tail-2026-12-05/REVIEW.md)

[Both fundamental two-plaquette fits vanish at their true cost](scratch/codex/j90-wilson-fundamental-character-return-2026-12-05/NOTE.md) · [The remaining mixed product after additive regression](scratch/codex/j90-wilson-fundamental-character-return-2026-12-05/CENTERED.md) · [Independent checks of both normalized fits](scratch/codex/j90-wilson-fundamental-character-return-2026-12-05/REVIEW.md)

[Signed readings from the nearest half-row and the explicit endpoint charge](scratch/codex/j90-wilson-signed-half-row-2026-12-05/NOTE.md) · [Independent review of the two signed sibling returns](scratch/codex/j90-wilson-signed-half-row-2026-12-05/REVIEW.md)

[Lean #152 finite Wilson +4b guard and signed comparison](scratch/codex/j90-wilson-short-signed-debit-lean-2026-12-05/source/YMCentre/Reflection/WilsonShortSignedDebit.lean) · [Author validation of the original #152 sources and target](scratch/codex/j90-wilson-short-signed-debit-lean-2026-12-05/STATUS.md)

[Disjoint #152 kernel and axiom replay](scratch/codex/j90-wilson-short-signed-debit-independent-2026-12-05/RECEIPT.md)

[Lean #151 two-link Wilson Gram and variance lower bound](scratch/codex/j90-wilson-character-pair-contact-lean-2026-12-05/source/YMCentre/Reflection/WilsonCharacterPairContact.lean) · [Author validation of the original #151 sources and target](scratch/codex/j90-wilson-character-pair-contact-lean-2026-12-05/STATUS.md)

[Disjoint #151 kernel and axiom replay](scratch/codex/j90-wilson-character-contact-independent-2026-12-05/RECEIPT.md)

## The finite-depth sign of the complete Wilson row contrast

[Positive sign of the full finite Wilson contrast, every depth and time angle](scratch/codex/j90-wilson-full-cone-contrast-2026-12-05/NOTE.md) · [Independent review of the original-root sign and its normalized scope](scratch/codex/j90-wilson-full-cone-contrast-2026-12-05/REVIEW.md)

[Lean #150 on the two physical nonnegative parts of the signed first update](scratch/codex/j90-wilson-positive-alternating-loss-lean-2026-12-04/source/YMCentre/Reflection/WilsonPositiveAlternatingLoss.lean) · [Author kernel, source and axiom checks of #150](scratch/codex/j90-wilson-positive-alternating-loss-lean-2026-12-04/STATUS.md)

[Independent kernel replay of the original one-step signed Wilson identity](scratch/codex/j90-wilson-positive-alternating-loss-independent-2026-12-04/RECEIPT.md)

[Signed alternating rows for a bank of independently fitted Wilson forces](scratch/codex/j90-wilson-ward-bank-alternation-2026-12-04/NOTE.md) · [Independent review of the finite-bank bound and directed table mismatch](scratch/codex/j90-wilson-ward-bank-alternation-2026-12-04/REVIEW.md)

[Lean #149 on the original force reversal, remote rows and full weighted signed test](scratch/codex/j90-wilson-five-row-force-lean-2026-12-04/source/YMCentre/Reflection/WilsonFiveRowForce.lean) · [Author kernel and axiom checks for the #149 Wilson declarations](scratch/codex/j90-wilson-five-row-force-lean-2026-12-04/STATUS.md)

[Independent strict replay and axiom checks for all three #149 roots](scratch/codex/j90-wilson-five-row-force-independent-2026-12-04/RECEIPT.md)

## Testing the reflected Wilson pair at its own variance

[Finite and ordered-volume bounds on the two signed adjacent returns](scratch/codex/j90-wilson-paired-self-cost-2026-12-04/NOTE.md) · [Independent review of the finite and Fejér self-cost bounds](scratch/codex/j90-wilson-paired-self-cost-2026-12-04/REVIEW.md)

[Three- and five-row signed tests on the same full Wilson innovation](scratch/codex/j90-wilson-middle-row-screen-2026-12-04/NOTE.md) · [Independent reviews of row prices, blindness and the exact depth-zero loss](scratch/codex/j90-wilson-middle-row-screen-2026-12-04/REVIEW.md)

[What signed half-step data and finite temporal ranges imply for a putative low-ratio branch](scratch/codex/j90-wilson-half-clock-flat-band-2026-12-04/NOTE.md) · [Independent reviews of the angular construction and its original-object scope](scratch/codex/j90-wilson-half-clock-flat-band-2026-12-04/REVIEW.md)

[Lean #147 on the actual five-A and six-B conditional pair costs](scratch/codex/j90-wilson-paired-ward-debit-lean-2026-12-04/source/YMCentre/Reflection/WilsonPairedWardDebit.lean) · [Author proof and kernel checks of both #147 declarations](scratch/codex/j90-wilson-paired-ward-debit-lean-2026-12-04/STATUS.md)

[Independent strict kernel replay and axiom audit of #147](scratch/codex/j90-wilson-paired-ward-debit-independent-2026-12-04/RECEIPT.md)

[Lean #148 on the finite single-placement bounds for the reflected pair](scratch/codex/j90-wilson-paired-self-price-lean-2026-12-04/source/YMCentre/Reflection/WilsonPairedSelfPrice.lean) · [Original parent kernels and author audit of #148](scratch/codex/j90-wilson-paired-self-price-lean-2026-12-04/STATUS.md)

[Independent strict kernel replay of #148 and both original parents](scratch/codex/j90-wilson-paired-self-price-independent-2026-12-04/RECEIPT.md)

## A finite Wilson obstruction to the single-placement mass test

[The exact single-placement obstruction for the actual reflected Wilson force](scratch/codex/j90-wilson-middle-mirror-2026-12-04/NOTE.md) · [Seven early Wilson Gram coefficients for all translates of one shape](scratch/codex/j90-wilson-middle-mirror-2026-12-04/BANK.md) · [Independent checks of reflection, conditional centering and the finite collar](scratch/codex/j90-wilson-middle-mirror-2026-12-04/REVIEW.md)

[Five- and four-coefficient exclusion tests using the shallower Wilson forecasts](scratch/codex/j90-wilson-shallow-ward-screen-2026-12-04/NOTE.md) · [Independent checks of signs, thresholds and the proper finite cells](scratch/codex/j90-wilson-shallow-ward-screen-2026-12-04/REVIEW.md)

[What finite Wilson pressure, curvature and heat measurements determine about low mass](scratch/codex/j90-wilson-finite-infrared-data-2026-12-04/NOTE.md) · [An exact bound on low-mass weight from the separate clipped response](scratch/codex/j90-wilson-finite-infrared-data-2026-12-04/CLIP.md) · [Independent reviews of the spectral construction and polynomial floor](scratch/codex/j90-wilson-finite-infrared-data-2026-12-04/REVIEW.md)

[The signed first-arrival Wilson numerator and the cost of an earlier pivot](scratch/codex/j90-wilson-middle-arrival-2026-12-04/NOTE.md) · [Independent checks of the two branches and the exponential loss at earlier depth](scratch/codex/j90-wilson-middle-arrival-2026-12-04/REVIEW.md)

[Lean #145 on the three-B-row and four-A-row conditional Ward returns](scratch/codex/j90-wilson-middle-ward-return-lean-2026-12-04/source/YMCentre/Reflection/WilsonMiddleWardReturn.lean) · [Author verification of the original Wilson score and its two-branch variance](scratch/codex/j90-wilson-middle-ward-return-lean-2026-12-04/STATUS.md)

[Independent original-object replay and axiom audit of #145](scratch/codex/j90-wilson-middle-ward-return-independent-2026-12-04/RECEIPT.md)

[Lean #146 on the true third-neighbor and the two adjacent Wilson crossings](scratch/codex/j90-wilson-middle-mirror-lean-2026-12-04/source/YMCentre/Reflection/WilsonMiddleWardMirror.lean) · [Author kernel and axiom audit of #146](scratch/codex/j90-wilson-middle-mirror-lean-2026-12-04/STATUS.md)

[Independent replay of the #146 physical kernels](scratch/codex/j90-wilson-middle-mirror-independent-2026-12-04/RECEIPT.md)

## Testing a positive scalar mass on the registered Wilson field

[The exact squared-mass bound implied by the Wilson ratio and the clipped low-lobe test](scratch/codex/j90-wilson-scalar-inverse-2026-12-04/NOTE.md) · [Independent reviews of the fixed-ruler inversion and trial audit](scratch/codex/j90-wilson-scalar-inverse-2026-12-04/REVIEW.md)

[The ordinary lag required to resolve absolute mass on the boosted physical ruler](scratch/codex/j90-wilson-boosted-lag-crossover-2026-12-04/NOTE.md) · [Independent checks of both momentum regimes and the high-energy tail](scratch/codex/j90-wilson-boosted-lag-crossover-2026-12-04/REVIEW.md)

[The true Wilson cost of nearly matching adjacent walls](scratch/codex/j90-wilson-adjacent-wall-separation-2026-12-04/NOTE.md) · [Independent checks of the trace and signed Ward bounds](scratch/codex/j90-wilson-adjacent-wall-separation-2026-12-04/REVIEW.md)

[The four signed contributions from the adjacent Wilson midpoints](scratch/codex/j90-wilson-four-ward-populations-2026-12-04/NOTE.md) · [Independent checks of the representative forces, conditional centering and sampling identity](scratch/codex/j90-wilson-four-ward-populations-2026-12-04/REVIEW.md)

[Isolating one signed middle Wilson reading and pricing the projected four-row trial](scratch/codex/j90-wilson-middle-ward-column-2026-12-04/NOTE.md) · [Independent checks of the exact depth, geometry and two sibling costs](scratch/codex/j90-wilson-middle-ward-column-2026-12-04/REVIEW.md)

[Lean #143 on signed Wilson lags and the clipped low lobe](scratch/codex/j90-wilson-clipped-lobe-lean-2026-12-04/source/YMCentre/Reflection/WilsonClippedLobe.lean) · [Verification of the finite low-lobe measurement](scratch/codex/j90-wilson-clipped-lobe-lean-2026-12-04/STATUS.md)

[Independent replay of the clipped low-lobe Wilson measurement](scratch/codex/j90-wilson-clipped-lobe-independent-2026-12-04/RECEIPT.md)

[Lean #144 on the common-midpoint Wilson electric forces and the actual late field](scratch/codex/j90-wilson-middle-force-lean-2026-12-04/source/YMCentre/Reflection/WilsonMiddleForce.lean) · [Author verification of the original middle signed reading](scratch/codex/j90-wilson-middle-force-lean-2026-12-04/STATUS.md)

[Independent kernel replay and axiom audit of the two force statements](scratch/codex/j90-wilson-middle-force-independent-2026-12-04/RECEIPT.md)

## Testing the signed Wilson response on the selected hierarchy

[Local Wilson curvature, its exact sign across ordinary lags and the scalar mass alternative](scratch/codex/j90-wilson-scalar-curvature-2026-12-04/NOTE.md) · [Independent checks of the physical signed margin and the order of limits](scratch/codex/j90-wilson-scalar-curvature-2026-12-04/REVIEW.md)

[A strict signed result on the actual dilated Wilson field at lag two](scratch/codex/j90-wilson-dilated-curvature-control-2026-12-04/NOTE.md) · [Independent checks of both lobes and the full ultraviolet tail](scratch/codex/j90-wilson-dilated-curvature-control-2026-12-04/REVIEW.md)

[An opposing measurement on two outer walls using actual three-row correlations](scratch/codex/j90-wilson-straight-split-channel-2026-12-04/NOTE.md) · [Independent reviews of the Wilson geometry and forward-moment debits](scratch/codex/j90-wilson-straight-split-channel-2026-12-04/REVIEW.md)

[The earlier three-chamber signed constraint on a successful late upper](scratch/codex/j90-wilson-remote-support-debit-2026-12-04/NOTE.md) · [Independent reviews of the early comparison and the near-unit error](scratch/codex/j90-wilson-remote-support-debit-2026-12-04/REVIEW.md)

[Lean #141 on the real Wilson half-lattice and the two outer rows](scratch/codex/j90-wilson-split-trajectory-lean-2026-12-04/source/YMCentre/Reflection/WilsonSplitTrajectory.lean) · [Author verification of the finite three-row comparison](scratch/codex/j90-wilson-split-trajectory-lean-2026-12-04/STATUS.md)

[Independent original-object replay and axiom audit of #141](scratch/codex/j90-wilson-split-trajectory-independent-2026-12-04/RECEIPT.md)

[Lean #142 on the signed four-axis stencil and its finite conditional measurement](scratch/codex/j90-wilson-curvature-stencil-lean-2026-12-04/source/YMCentre/Reflection/WilsonCurvatureStencil.lean) · [Author verification of the Wilson curvature stencil](scratch/codex/j90-wilson-curvature-stencil-lean-2026-12-04/STATUS.md)

[Independent original-object and dependency audit of #142](scratch/codex/j90-wilson-curvature-stencil-independent-2026-12-04/RECEIPT.md)

## A fixed physical test of the low scalar mass window

[A preassigned physical momentum, filter and signed test for scalar mass](scratch/codex/j90-wilson-fixed-shoulder-2026-12-04/NOTE.md) · [Independent checks of the energy lobes, finite returns and error debit](scratch/codex/j90-wilson-fixed-shoulder-2026-12-04/REVIEW.md)

[Computing the checkerboard depth from the cutoff before the thermodynamic limit](scratch/codex/j90-wilson-computable-power-depth-2026-12-04/NOTE.md) · [Independent checks of extinction and both physical registrations](scratch/codex/j90-wilson-computable-power-depth-2026-12-04/REVIEW.md)

[Lean #140 on the finite Wilson transfer and the polynomial-filtered action](scratch/codex/j90-wilson-low-shoulder-lean-2026-12-04/source/YMCentre/Reflection/WilsonLowShoulder.lean) · [Author kernel and transitive axiom checks for the two #140 declarations](scratch/codex/j90-wilson-low-shoulder-lean-2026-12-04/STATUS.md)

[Independent Lean replay and axiom checks for #140](scratch/codex/j90-wilson-low-shoulder-independent-2026-12-04/RECEIPT.md)

[A finite signed return gives a lower bound on the two-wall commutator](scratch/codex/j90-wilson-commutator-shoulder-2026-12-04/NOTE.md) · [Independent reviews of the band mass and its physical lower bound](scratch/codex/j90-wilson-commutator-shoulder-2026-12-04/REVIEW.md)

## Scalar mass resolution and the Wilson two-wall test

[Mass-sensitive two-window Wilson registration and its physical signed threshold](scratch/codex/j90-wilson-thin-mass-window-2026-12-04/NOTE.md) · [Independent checks of both mass scalings, the window cuts and the nonlinear price](scratch/codex/j90-wilson-thin-mass-window-2026-12-04/REVIEW.md)

[Scalar trace heat bounds on single opposite-wall phase trials](scratch/codex/j90-wilson-scalar-wall-trace-2026-12-04/NOTE.md) · [Independent checks of the finite antipodal record and the continuum rate](scratch/codex/j90-wilson-scalar-wall-trace-2026-12-04/REVIEW.md)

[Finite Wilson antipodal phase identity and squared heat bound in Lean](scratch/codex/j90-wilson-antipodal-phase-lean-2026-12-04/source/YMCentre/Reflection/WilsonAntipodalPhase.lean) · [Original-source kernel check for theorem 138](scratch/codex/j90-wilson-antipodal-phase-lean-2026-12-04/STATUS.md)

[Disjoint kernel replay of the original finite antipodal phase bound](scratch/codex/j90-wilson-antipodal-phase-independent-2026-12-04/RECEIPT.md)

[Physical cost of positive electric spin cuts at fixed lattice cutoff](scratch/codex/j90-wilson-electric-spin-2026-12-04/NOTE.md) · [Independent checks of the conditional Wilson harmonic and its scope](scratch/codex/j90-wilson-electric-spin-2026-12-04/REVIEW.md)

[Sharp electric truncation degree and exact marked integration of one temporal parity](scratch/codex/j90-wilson-electric-spin-width-2026-12-04/NOTE.md) · [Independent checks of all four normalizations and the raw Wilson insertion](scratch/codex/j90-wilson-electric-spin-width-2026-12-04/REVIEW.md)

[Exact ultraviolet coefficient in the critical three-frequency pressure response](scratch/codex/j90-wilson-critical-pressure-tail-2026-12-04/NOTE.md) · [Independent checks of the signed normalization and remaining intermediate mass](scratch/codex/j90-wilson-critical-pressure-tail-2026-12-04/REVIEW.md)

[Omitted SU(2) character on a genuine finite Wilson temporal bond](scratch/codex/j90-wilson-electric-spin-lean-2026-12-04/source/YMCentre/Reflection/WilsonElectricSpinCut.lean) · [Author check of both Wilson character declarations](scratch/codex/j90-wilson-electric-spin-lean-2026-12-04/STATUS.md)

[Independent kernel replay for the two Wilson electric character statements](scratch/codex/j90-wilson-electric-spin-cut-independent-2026-12-04/RECEIPT.md)

## Measuring the Wilson midpoint on two complete temporal walls

[Lean identities for both original filtered Wilson populations](scratch/codex/j90-wilson-filtered-pair-read-lean-2026-12-04/source/YMCentre/Reflection/WilsonFilteredPairRead.lean) · [Author verification and exact assumptions for theorem 137](scratch/codex/j90-wilson-filtered-pair-read-lean-2026-12-04/STATUS.md)

[Independent kernel replay and comparison of the two compiled files](scratch/codex/j90-wilson-filtered-pair-read-independent-2026-12-04/RECEIPT.md)

[Matched two-wall and midpoint measurements and their finite error budget](scratch/codex/j90-wilson-midpoint-pair-evaluator-2026-12-04/NOTE.md) · [Direct finite Wilson pair and denominator evaluator](scratch/codex/j90-wilson-midpoint-pair-evaluator-2026-12-04/pair_cross.py) · [Exact finite branching fixture and pinned engine checks](scratch/codex/j90-wilson-midpoint-pair-evaluator-2026-12-04/validate.py) · [Independent source and scoring reviews](scratch/codex/j90-wilson-midpoint-pair-evaluator-2026-12-04/REVIEW.md) · [Deterministic validation results](scratch/codex/j90-wilson-midpoint-pair-evaluator-2026-12-04/VALIDATION.txt)

## Spectral occupation and what the two Wilson walls measure

[Ultraviolet invariant-mass law and two physical Wilson registrations](scratch/codex/j90-wilson-fast-enrollment-2026-12-04/NOTE.md) · [Two independent checks of the density, occupation and retained scalar edge](scratch/codex/j90-wilson-fast-enrollment-2026-12-04/REVIEW.md) · [Three continuum source files at the pinned upstream revision](scratch/codex/j90-wilson-fast-enrollment-2026-12-04/UPSTREAM.sha256)

[The occupied central Wilson row insertion and its ordinary energy transfers](scratch/codex/j90-wilson-insertion-width-2026-12-04/NOTE.md) · [Large energy separations in the additive-subtracted two-wall insertion](scratch/codex/j90-wilson-insertion-width-2026-12-04/BLOCK.md) · [Two independent reviews of the spatial row, closing arc and conditional tests](scratch/codex/j90-wilson-insertion-width-2026-12-04/REVIEW.md)

[Lower bound on the prediction held by the true spatial exterior](scratch/codex/j90-wilson-midpoint-exterior-translates-2026-12-04/NOTE.md) · [Independent checks of the spatial Fourier and width bounds](scratch/codex/j90-wilson-midpoint-exterior-translates-2026-12-04/REVIEW.md)

[Signed conditional covariance between a straight action path and the midpoint pairing](scratch/codex/j90-wilson-midpoint-cubic-bridge-2026-12-04/NOTE.md) · [Independent checks of both periodic arms and the same-past correction](scratch/codex/j90-wilson-midpoint-cubic-bridge-2026-12-04/REVIEW.md)

## Wilson loss on a prescribed set of time chambers and the cost of a spatial tube

[Fraction of the denominator retained by one half of the Wilson time window](scratch/codex/j90-wilson-half-cone-refill-2026-12-04/NOTE.md) · [Independent checks of reflection and finite sharpness](scratch/codex/j90-wilson-half-cone-refill-2026-12-04/REVIEW.md)

[Lean proof of the reflected partial-variance lower bound](scratch/codex/j90-wilson-half-cone-refill-lean-2026-12-04/source/YMCentre/Reflection/WilsonHalfConeRefill.lean) · [Author kernel verification of the two denominator theorems](scratch/codex/j90-wilson-half-cone-refill-lean-2026-12-04/STATUS.md)

[Independent replay of the original Wilson half-cone source](scratch/codex/j90-wilson-half-cone-refill-independent-2026-12-04/RECEIPT.md)

[Lean proof of the single-depth accuracy of the signed Wilson reading](scratch/codex/j90-wilson-fitted-chamber-bank-lean-2026-12-04/source/YMCentre/Reflection/WilsonFittedChamberBank.lean) · [Author kernel and axiom checks for the signed ratio estimate](scratch/codex/j90-wilson-fitted-chamber-bank-lean-2026-12-04/STATUS.md)

[Independent kernel replay of the actual fitted Wilson ratio](scratch/codex/j90-wilson-fitted-chamber-bank-independent-2026-12-04/RECEIPT.md)

[Transverse Fourier width and the cost of the original spatial tube](scratch/codex/j90-wilson-midpoint-width-cost-2026-12-04/NOTE.md) · [Two independent checks of the width obstruction](scratch/codex/j90-wilson-midpoint-width-cost-2026-12-04/REVIEW.md)

[Quantitative error of a signed witness from the preceding depth](scratch/codex/j90-wilson-complementary-credit-2026-12-04/NOTE.md) · [Complete proper-mask test for a fixed forward window with slack](scratch/codex/j90-wilson-complementary-credit-2026-12-04/BANK.md) · [Positive mixed Wilson interaction for a separated finite plaquette](scratch/codex/j90-wilson-complementary-credit-2026-12-04/FINITE.md) · [Independent checks of the signed cost and finite-calendar coefficient](scratch/codex/j90-wilson-complementary-credit-2026-12-04/REVIEW.md)

[Nested conditional redraws and the exact cost of replacing the boundary](scratch/codex/j90-wilson-boundary-patch-redraw-2026-12-04/NOTE.md) · [Combinatorial check of plaquette counts on finite periodic grids](scratch/codex/j90-wilson-boundary-patch-redraw-2026-12-04/check.py) · [Independent checks of the boundary replacement and cost](scratch/codex/j90-wilson-boundary-patch-redraw-2026-12-04/REVIEW.md)

## Testing the signed Wilson response on the full walls

[Finite estimates from complementary held Wilson records](scratch/codex/j90-wilson-complementary-sibling-2026-12-04/NOTE.md) · [Two reviews of the signed cross and its physical scope](scratch/codex/j90-wilson-complementary-sibling-2026-12-04/REVIEW.md)

[Lean proof for the two original signed Wilson readings](scratch/codex/j90-wilson-complementary-sibling-lean-2026-12-04/source/YMCentre/Reflection/WilsonComplementarySibling.lean) · [Author build and kernel replay](scratch/codex/j90-wilson-complementary-sibling-lean-2026-12-04/STATUS.md)

[Independent verification on the original sources](scratch/codex/j90-wilson-complementary-sibling-independent-2026-12-04/RECEIPT.md)

[Explicit two-end-cap error in a rooted Wilson midpoint upper](scratch/codex/j90-wilson-midpoint-tube-2026-12-04/NOTE.md) · [Independent checks of the spatial transitions and full-wall upper](scratch/codex/j90-wilson-midpoint-tube-2026-12-04/REVIEW.md)

[Loss of the straight-path color rotation at fixed physical width](scratch/codex/j90-wilson-relative-frame-width-2026-12-04/NOTE.md) · [Independent checks of the conditional Haar bound](scratch/codex/j90-wilson-relative-frame-width-2026-12-04/REVIEW.md)

[Actual signed response to a separated Wilson plaquette](scratch/codex/j90-wilson-separated-quadratic-response-2026-12-04/NOTE.md) · [Full periodic calendar and the normalized quadratic gain](scratch/codex/j90-wilson-separated-quadratic-response-2026-12-04/GAIN.md) · [Independent checks of the signed response and its gain](scratch/codex/j90-wilson-separated-quadratic-response-2026-12-04/REVIEW.md)

## Conditional Wilson measurements on the central time slice

[Finite staggered Wilson loss and ratio-veto theorems in Lean](scratch/codex/j90-wilson-staggered-veto-lean-2026-12-04/source/YMCentre/Reflection/WilsonStaggeredVeto.lean) · [Author kernel checks and exact axiom inventories](scratch/codex/j90-wilson-staggered-veto-lean-2026-12-04/STATUS.md)

[Independent native replay and matching compiled objects](scratch/codex/j90-wilson-staggered-veto-independent-2026-12-04/RECEIPT.md)

[Explicit widths and depths for the original early two-wall test](scratch/codex/j90-wilson-staggered-veto-2026-12-04/NOTE.md) · [Independent mathematical checks of finite and ordered scope](scratch/codex/j90-wilson-staggered-veto-2026-12-04/REVIEW.md)

[Positive cost of the full central Wilson quadratic projection](scratch/codex/j90-wilson-central-quadratic-projection-2026-12-04/NOTE.md) · [Independent reviews of repeated-face covariance and cutoff scaling](scratch/codex/j90-wilson-central-quadratic-projection-2026-12-04/REVIEW.md)

[Where nonlinear link response enters the true central Wilson prediction](scratch/codex/j90-wilson-conditioned-link-rank-2026-12-04/NOTE.md) · [Review of gauge invariance and the signed class-refill experiment](scratch/codex/j90-wilson-conditioned-link-rank-2026-12-04/REVIEW.md)

[Information lost when one summary of the second wall is shared across the full momentum packet](scratch/codex/j90-wilson-common-wall-message-2026-12-04/NOTE.md) · [Independent checks of conditional covariance, finite-link readings and ordered limits](scratch/codex/j90-wilson-common-wall-message-2026-12-04/REVIEW.md)

[Comparison with the thermal exchange calculation and three-lab publication check](scratch/codex/j90-central-wilson-publication-check-2026-12-04/NOTE.md)

## The signed Wilson loss on neighboring time slices

[Physical three-chamber veto on an occupied Wilson energy band](scratch/codex/j90-wilson-fast-band-earlier-veto-2026-12-04/NOTE.md) · [A first-degree upper on the earlier-loss ratio from two ordinary integrals](scratch/codex/j90-wilson-fast-band-earlier-veto-2026-12-04/GENERAL.md) · [Independent reviews of the registration, bounds and limit order](scratch/codex/j90-wilson-fast-band-earlier-veto-2026-12-04/REVIEW.md)

[Exact signed temporal multiplier on the ordinary Wilson train](scratch/codex/j90-wilson-all-angle-capacity-2026-12-04/NOTE.md) · [Independent checks of the temporal comparison and the fixed margins](scratch/codex/j90-wilson-all-angle-capacity-2026-12-04/REVIEW.md)

[Signed SU(2) face covariance and the independent quadratic receiving-row observable](scratch/codex/j90-wilson-adjoint-flank-heatbath-2026-12-04/NOTE.md) · [Which of the quadratic measurements can test the signed Wilson ratio](scratch/codex/j90-wilson-adjoint-flank-heatbath-2026-12-04/DECISION.md) · [Two independent reviews of the conditional law, spatial orbit and sign decisions](scratch/codex/j90-wilson-adjoint-flank-heatbath-2026-12-04/REVIEW.md)

[One early pair of Wilson midpoint returns can veto the actual late sign](scratch/codex/j90-wilson-fast-band-bridge-veto-2026-12-04/NOTE.md) · [Independent checks of the physical threshold, normalization and order of limits](scratch/codex/j90-wilson-fast-band-bridge-veto-2026-12-04/REVIEW.md)

[Lean #132, guarded Wilson packet moments and signed two-row decision](scratch/codex/j90-wilson-neighbor-window-lean-2026-12-04/source/YMCentre/Reflection/WilsonNeighborWindow.lean) · [Author kernel, file and axiom checks for the finite window theorem](scratch/codex/j90-wilson-neighbor-window-lean-2026-12-04/STATUS.md)

[Independent whole-target and parent-kernel replay of both #132 declarations](scratch/codex/j90-wilson-neighbor-window-independent-2026-12-04/RECEIPT.md)

## Testing Wilson directions against the flanking rows

[Which earlier-loss thresholds the registered Wilson population can reach](scratch/codex/j90-wilson-neighbor-window-audit-2026-12-04/NOTE.md) · [Independent review of the exclusion and the available physical evidence](scratch/codex/j90-wilson-neighbor-window-audit-2026-12-04/REVIEW.md)

[The ordinary two-flank correction and the optimized late Wilson threshold](scratch/codex/j90-wilson-radial-flank-price-2026-12-04/NOTE.md) · [Independent checks of the ordinary interpolants, volume order and signed comparison](scratch/codex/j90-wilson-radial-flank-price-2026-12-04/REVIEW.md)

[What the central trial can gain from arbitrary controls outside its temporal dependency region](scratch/codex/j90-wilson-causal-donor-control-2026-12-04/NOTE.md) · [Independent checks of the two-wall conditional and its signed-gain ceiling](scratch/codex/j90-wilson-causal-donor-control-2026-12-04/REVIEW.md)

[Limits on temporally translated and transported directions for the original Wilson innovation](scratch/codex/j90-wilson-donor-directions-2026-12-04/NOTE.md) · [Independent reviews of the edge band, cancellation and radial reweighting](scratch/codex/j90-wilson-donor-directions-2026-12-04/REVIEW.md)

[The earlier-loss threshold requires spectral concentration, including at a collapsing edge](scratch/codex/j90-wilson-earlier-edge-mass-2026-12-04/NOTE.md) · [Independent checks of the finite veto and the slow-depth criterion](scratch/codex/j90-wilson-earlier-edge-mass-2026-12-04/REVIEW.md)

[Lean #131, the two Wilson flank identities and strict decision](scratch/codex/j90-wilson-flank-decision-lean-2026-12-04/source/YMCentre/Reflection/WilsonFlankDecision.lean) · [Author build, kernel and axiom checks](scratch/codex/j90-wilson-flank-decision-lean-2026-12-04/STATUS.md)

[Independent clean kernel verification of both #131 declarations](scratch/codex/j90-wilson-flank-decision-independent-2026-12-04/RECEIPT.md)

[Optimum over the full ordinary linear temporal train](scratch/codex/j90-wilson-ordinary-flank-train-2026-12-04/NOTE.md) · [Independent checks of the optimum and the final native input scope](scratch/codex/j90-wilson-ordinary-flank-train-2026-12-04/REVIEW.md)

[Finite adjacent-row sign constraint and threshold at the prescribed depth](scratch/codex/j90-wilson-neighbor-window-decision-2026-12-04/NOTE.md) · [Two independent checks of the window bound, guards and prior five-row comparison](scratch/codex/j90-wilson-neighbor-window-decision-2026-12-04/REVIEW.md)

## Testing the late Wilson innovation

[Finite Wilson size variation, signed direction and the one-path discrepancy test](scratch/codex/j90-wilson-innovation-marginal-2026-12-04/NOTE.md) · [Independent checks of the analytic level sets, size weighting and local limit](scratch/codex/j90-wilson-innovation-marginal-2026-12-04/REVIEW.md)

## Measuring the signed Wilson bridge

[A positive fixed-cutoff lower on the three-chamber Wilson residual from two distant rows](scratch/codex/j90-wilson-remote-chamber-price-2026-12-04/NOTE.md) · [Independent checks of the lag determinant, conditional sweep and raw spectral atom](scratch/codex/j90-wilson-remote-chamber-price-2026-12-04/REVIEW.md)

[Lean #130 on the original finite periodic Wilson ensemble](scratch/codex/j90-wilson-one-refill-lean-2026-12-04/source/YMCentre/Reflection/WilsonOneRefill.lean) · [Author source, exact declarations, kernel and axiom audit](scratch/codex/j90-wilson-one-refill-lean-2026-12-04/STATUS.md)

[Independent clean build, matching objects, kernel replays and axiom checks](scratch/codex/j90-wilson-one-refill-independent-2026-12-04/RECEIPT.md)

[The one-wall refill, ordinary subtraction, and deterministic polynomial controls](scratch/codex/j90-wilson-one-refill-price-2026-12-04/NOTE.md) · [Independent physical reviews of the signed populations and returned paths](scratch/codex/j90-wilson-one-refill-price-2026-12-04/REVIEW.md)

[A finite Wilson quadrature with a boundary-row error bound](scratch/codex/j90-wilson-nested-cell-price-2026-12-04/NOTE.md) · [Reproducible mixed six-face conditional single-link check](scratch/codex/j90-wilson-nested-cell-price-2026-12-04/check.py) · [Independent checks of the original held-row law and exact arithmetic](scratch/codex/j90-wilson-nested-cell-price-2026-12-04/REVIEW.md)

[An unbiased signed population using one sampled tree depth](scratch/codex/j90-wilson-random-depth-bridge-2026-12-04/NOTE.md) · [Independent checks of exact expectation, variance and full-circle cost](scratch/codex/j90-wilson-random-depth-bridge-2026-12-04/REVIEW.md)

[Two identical visible time processes with opposite full-row calibration outcomes](scratch/codex/j90-visible-midpoint-comparison-2026-12-04/NOTE.md) · [Independent reviews of the hidden-permutation construction and its scope](scratch/codex/j90-visible-midpoint-comparison-2026-12-04/REVIEW.md)

[Vanishing bias and bounded normalized variance of a full-spatial physical reading](scratch/codex/j90-wilson-ordered-tree-variance-2026-12-04/NOTE.md) · [Independent reviews of the fixed-volume tail and ordered refinement limits](scratch/codex/j90-wilson-ordered-tree-variance-2026-12-04/REVIEW.md)

## The cost of soft two-wall Wilson trials

[Invisible private-link cost of smooth magnetic forces and the exact mixed pressure derivative](scratch/codex/j90-wilson-soft-wall-pressure-contact-2026-12-04/NOTE.md) · [Independent reviews of the six-staple covariance and the calibration threshold](scratch/codex/j90-wilson-soft-wall-pressure-contact-2026-12-04/REVIEW.md)

[Full soft magnetic cost and its vanishing overlap with the central donor](scratch/codex/j90-wilson-soft-wall-score-2026-12-04/NOTE.md) · [Independent checks of the four-face rectangle, microscopic moments and two-wall divergence scores](scratch/codex/j90-wilson-soft-wall-score-2026-12-04/REVIEW.md)

[The three-chamber residual required to improve the early Wilson calibration](scratch/codex/j90-wilson-three-chamber-spread-2026-12-04/NOTE.md) · [Independent checks of angular concentration, loss normalization and late-depth quantifiers](scratch/codex/j90-wilson-three-chamber-spread-2026-12-04/REVIEW.md)

[Varying magnetic force profiles, mixed relative frequencies and a growing displacement range](scratch/codex/j90-wilson-soft-wall-profile-range-2026-12-04/NOTE.md) · [Independent reviews of lattice scaling and the combined additive regression cost](scratch/codex/j90-wilson-soft-wall-profile-range-2026-12-04/REVIEW.md)

[Lean #129 on two real Wilson Ward scores and the signed trial cost after subtracting a complete score bank](scratch/codex/j90-wilson-soft-score-lean-2026-12-04/source/YMCentre/Reflection/WilsonSoftScore.lean) · [Original parent kernels, two public roots and physical scope](scratch/codex/j90-wilson-soft-score-lean-2026-12-04/STATUS.md)

[Disjoint Lean replay of the two genuine Wilson Ward and plaquette parent modules, both new roots and their axioms](scratch/codex/j90-wilson-soft-score-independent-2026-12-04/RECEIPT.md)

[Smaller variance scale of magnetic trials built from genuine physical-time single-wall predictions](scratch/codex/j90-wilson-heated-magnetic-walls-2026-12-04/NOTE.md) · [Independent checks of both thermal arcs and the quantitative four-face estimate](scratch/codex/j90-wilson-heated-magnetic-walls-2026-12-04/REVIEW.md)

## Pricing the signed two-wall Wilson readings

[December 4 publication changes and a finite error budget for inexact Wilson draws](scratch/codex/j90-publication-nested-populations-2026-12-04/NOTE.md) · [Digests of the inspected new OpenAI monopole and gluing papers](scratch/codex/j90-publication-nested-populations-2026-12-04/EXTERNAL.sha256)

[Ordinary equilibrium starts and a single conditional continuation at each saved midpoint](scratch/codex/j90-wilson-nested-orbit-price-2026-12-04/NOTE.md) · [Independent checks of spatial cancellation, truncation and the order of limits](scratch/codex/j90-wilson-nested-orbit-price-2026-12-04/REVIEW.md)

[An occupied ultraviolet shell forces a positive cost to transfer the bounded witness to the prescribed time band](scratch/codex/j90-wilson-prescribed-band-debit-2026-12-04/NOTE.md) · [Independent checks of the spectral shell, angle inequality and normalization](scratch/codex/j90-wilson-prescribed-band-debit-2026-12-04/REVIEW.md)

[High relative-momentum magnetic pairs have vanishing normalized response after paying the full two-wall cost](scratch/codex/j90-wilson-ultraviolet-flank-bank-2026-12-04/NOTE.md) · [Independent checks of all three reflection directions and both signed additive subtractions](scratch/codex/j90-wilson-ultraviolet-flank-bank-2026-12-04/REVIEW.md)

[A finite rooted joint link record suffices to price each registered signed population](scratch/codex/j90-wilson-rooted-nested-orbit-2026-12-04/NOTE.md) · [Independent checks of the volume limit, local approximation and common conditional histories](scratch/codex/j90-wilson-rooted-nested-orbit-2026-12-04/REVIEW.md)

[Lean #128 on finite cyclic Wilson magnetic covariances, signed at every nonzero even lag](scratch/codex/j90-wilson-even-gradient-lean-2026-12-04/source/YMCentre/Reflection/WilsonEvenGradient.lean) · [Author kernel replay, source, exact total variation and scope of the Fourier corollary](scratch/codex/j90-wilson-even-gradient-lean-2026-12-04/STATUS.md)

[Independent source, axioms and kernel replay on both parent modules and the full finite Wilson target](scratch/codex/j90-wilson-even-gradient-independent-2026-12-04/RECEIPT.md)

## The nonlinear two-wall Wilson forecast

[Fixed-cutoff strict nonlinear prediction for bounded occupied Wilson marks after the volume limit](scratch/codex/j90-wilson-bridge-strip-2026-12-04/NOTE.md) · [Independent checks of the transfer multiplier, genuine one-link conditionals and limiting witness](scratch/codex/j90-wilson-bridge-strip-2026-12-04/REVIEW.md)

[Cost of opposite-wall magnetic products and a signed one-row tail test on the registered donor](scratch/codex/j90-wilson-bilocal-magnetic-contact-2026-12-04/NOTE.md) · [Independent checks of the spatial collisions, full additive fit and bandwidth ceiling](scratch/codex/j90-wilson-bilocal-magnetic-contact-2026-12-04/REVIEW.md)

[Two signed populations bounding the full nonlinear donor with uniform finite width](scratch/codex/j90-wilson-nested-bridge-read-2026-12-04/NOTE.md) · [Independent checks of the genuine edge law, binomial endpoint error and bounded reading costs](scratch/codex/j90-wilson-nested-bridge-read-2026-12-04/REVIEW.md)

[A cutoff-dependent compact time filter giving positive nonlinear prediction with the original spatial weights](scratch/codex/j90-wilson-cutoff-compact-bridge-2026-12-04/COMPACT.md) · [Independent checks of dominated spatial restriction, signed clearance and the fixed-cutoff scope](scratch/codex/j90-wilson-cutoff-compact-bridge-2026-12-04/REVIEW.md)

[Lean #127 on the true endpoint Gram, two-wall infimum and two original finite signed readings](scratch/codex/j90-wilson-nested-bridge-lean-2026-12-04/source/YMCentre/Reflection/WilsonNestedBridgeMeasure.lean) · [Author kernel replay, exact finite assumptions and public roots](scratch/codex/j90-wilson-nested-bridge-lean-2026-12-04/STATUS.md)

[Disjoint native kernel and axiom replay for all three finite Wilson bracket declarations](scratch/codex/j90-wilson-nested-bridge-independent-2026-12-04/RECEIPT.md)

## The early Wilson gain and its removable errors

[Two removable Wilson fluctuations and their volume-limit cost at fixed cutoff](scratch/codex/j90-wilson-mixed-side-controls-2026-12-04/NOTE.md) · [A finite exterior test for a strictly positive saving](scratch/codex/j90-wilson-mixed-side-controls-2026-12-04/BOX.md) · [Independent checks of both signed gains and the finite-box test](scratch/codex/j90-wilson-mixed-side-controls-2026-12-04/REVIEW.md)

[The inaccessible wall contribution and an all-depth obstruction to the early sign estimate](scratch/codex/j90-wilson-hidden-flank-calibration-2026-12-04/NOTE.md) · [Independent checks of the obstruction after removing both control fields](scratch/codex/j90-wilson-hidden-flank-calibration-2026-12-04/REVIEW.md)

[A sufficient one-reading criterion using the native two-wall donor](scratch/codex/j90-wilson-one-bridge-calibration-2026-12-04/NOTE.md) · [Independent checks of the wave bounds, occupied band and limiting order](scratch/codex/j90-wilson-one-bridge-calibration-2026-12-04/REVIEW.md)

[The signed calibration interval, its gain ceiling and the nonlinear donor cost](scratch/codex/j90-wilson-mixed-calibration-budget-2026-12-04/NOTE.md) · [Independent checks of the reflected budget and its ordered-limit scope](scratch/codex/j90-wilson-mixed-calibration-budget-2026-12-04/REVIEW.md)

[Lean #126 on the two actual remote products, their joint signed budget and their calibrated interval](scratch/codex/j90-wilson-mixed-product-budget-lean-2026-12-04/source/YMCentre/Reflection/WilsonMixedProductBudget.lean) · [Author kernel check and exact geometric scope](scratch/codex/j90-wilson-mixed-product-budget-lean-2026-12-04/STATUS.md)

[Independent kernel replay and matching artifacts for all three Wilson budget theorems](scratch/codex/j90-wilson-mixed-budget-independent-2026-12-04/RECEIPT.md)

## The signed product of two Wilson row fluctuations

[December 4 publication screen and the four-corner signed read on the nominated chamber pair](scratch/codex/j90-publication-two-chamber-2026-12-04/NOTE.md)

[Matched signed Wilson readings and the nonlinear two-wall price for a single passing trial](scratch/codex/j90-wilson-mixed-prefix-flanks-2026-12-04/NOTE.md) · [Independent checks of the shared score, reflection ceiling and ordered-limit condition](scratch/codex/j90-wilson-mixed-prefix-flanks-2026-12-04/REVIEW.md)

[Independent native kernel replay for the two signed gain inequalities on the physical two-row product](scratch/codex/j90-wilson-mixed-product-independent-2026-12-04/RECEIPT.md)

[Lean #125 on the two physical refills and the signed early off-diagonal entry](scratch/codex/j90-wilson-mixed-product-refill-lean-2026-12-04/source/YMCentre/Reflection/WilsonMixedProductRefill.lean) · [Native author check, original geometric hypotheses and the three public roots](scratch/codex/j90-wilson-mixed-product-refill-lean-2026-12-04/STATUS.md)

[A quantitative upper on the actual interior magnetic-face forecast given the full opposite grid](scratch/codex/j90-wilson-magnetic-face-bridge-2026-12-04/NOTE.md) · [Independent checks of the true conditional test and its uniformity on the enriched trajectory](scratch/codex/j90-wilson-magnetic-face-bridge-2026-12-04/REVIEW.md)

[The successive-depth signed differences, early four-row correlation and mixed three-link cost](scratch/codex/j90-wilson-mixed-product-score-2026-12-04/NOTE.md) · [Independent checks of both gain signs, the early correction and the variance floor](scratch/codex/j90-wilson-mixed-product-score-2026-12-04/REVIEW.md)

## The second spatial row in the signed Wilson test

[Two private Wilson links isolate an exact commutator variance inaccessible on the other row](scratch/codex/j90-wilson-commutator-private-pair-2026-12-04/NOTE.md) · [Independent checks of the all-volume bound and the finite transmitted direction](scratch/codex/j90-wilson-commutator-private-pair-2026-12-04/REVIEW.md)

[Lean #124 on the based Wilson commutator and the exact signed difference of its two forecasts](scratch/codex/j90-wilson-commutator-prefix-lean-2026-12-04/source/YMCentre/Reflection/WilsonCommutatorPrefix.lean) · [Native author receipt, geometric hypotheses and the two full error accounts](scratch/codex/j90-wilson-commutator-prefix-lean-2026-12-04/STATUS.md)

[Independent kernel check of row support, the signed separator and both full accounts](scratch/codex/j90-wilson-commutator-prefix-independent-2026-12-04/RECEIPT.md)

[The onsite quadratic share, attenuated individual faces and the necessary positive-time spectral mass](scratch/codex/j90-wilson-commutator-forecast-2026-12-04/NOTE.md) · [Independent checks of the Gaussian projection, true packet weights and both thermal arcs](scratch/codex/j90-wilson-commutator-forecast-2026-12-04/REVIEW.md)

[Both neighboring Wilson rows bound how much the signed trial can improve](scratch/codex/j90-wilson-commutator-flank-cost-2026-12-04/NOTE.md) · [Independent checks of the two exact constants and the physical limiting order](scratch/codex/j90-wilson-commutator-flank-cost-2026-12-04/REVIEW.md)

## Physical sources of the Wilson gap comparison

[The signed magnetic–electric response and its positive limiting mean on the registered trajectory](scratch/codex/j90-wilson-electric-magnetic-cross-2026-12-04/NOTE.md) · [Independent checks of the original link-law, curl signs and J-weighted interpretation](scratch/codex/j90-wilson-electric-magnetic-cross-2026-12-04/REVIEW.md)

[The same single-path signed multiplier at any fixed-cutoff offset, including an observed row](scratch/codex/j90-wilson-electric-magnetic-wall-2026-12-04/WALL.md) · [Independent checks of the wall marginal and the two-sibling signed normalization](scratch/codex/j90-wilson-electric-magnetic-wall-2026-12-04/REVIEW.md)

[Signed Wilson contraction at small coupling and the test for an occupied donor](scratch/codex/j90-wilson-high-temperature-return-2026-12-04/NOTE.md) · [Positive averaged change of the true link law on the refining trajectory](scratch/codex/j90-wilson-high-temperature-return-2026-12-04/REDRAW.md) · [Independent reviews of the interaction comparison and the small cube obstruction](scratch/codex/j90-wilson-high-temperature-return-2026-12-04/REVIEW.md)

[One pair of fundamental loops reads the connected heat of each complete scalar action word](scratch/codex/j90-wilson-fused-loop-heat-2026-12-04/NOTE.md) · [Checks of signed fusion, the reflection remainder and ordered-limit transfer](scratch/codex/j90-wilson-fused-loop-heat-2026-12-04/REVIEW.md)

[Lean #121 on actual rooted SU(2) plaquette lists and the connected fusion remainder](scratch/codex/j90-wilson-fused-loop-heat-lean-2026-12-04/source/YMCentre/Reflection/WilsonLoopFusionHeat.lean) · [Author proof and the two distinct finite scopes](scratch/codex/j90-wilson-fused-loop-heat-lean-2026-12-04/STATUS.md)

[Independent native verification of the exact loop fusion and the two-shape reflected heat](scratch/codex/j90-wilson-fused-loop-independent-2026-12-04/RECEIPT.md)

[Exact radial and angular one-link costs and their signed quadratic response near flatness](scratch/codex/j90-wilson-face-flat-2026-12-04/NOTE.md) · [Checks of the physical staples, flat derivative and gauge-invariant counterexample](scratch/codex/j90-wilson-face-flat-2026-12-04/REVIEW.md)

[Lean #122 gives both signs for actual Wilson plaquettes with nonzero zero-sum weights](scratch/codex/j90-wilson-face-flat-lean-2026-12-04/source/YMCentre/Reflection/WilsonFaceFlatMinimum.lean) · [Author verification of the flat minimum and signed counterexamples](scratch/codex/j90-wilson-face-flat-lean-2026-12-04/STATUS.md)

[Independent kernel verification and matched objects for the six weighted faces](scratch/codex/j90-wilson-face-flat-independent-2026-12-04/RECEIPT.md)

[An exact single-site cost for sharing loop shapes across the two reflected arms](scratch/codex/j90-wilson-fused-face-sectors-2026-12-04/NOTE.md) · [Independent checks of scalar and directional contributions and their decay scope](scratch/codex/j90-wilson-fused-face-sectors-2026-12-04/REVIEW.md)

[Lean #123 proves the exact 1/15 bound on the continuous four-torus](scratch/codex/j90-wilson-brillouin-cross-lean-2026-12-04/source/YMCentre/Reflection/WilsonBrillouinCross.lean) · [Author kernel verification, exact integral and proof scope](scratch/codex/j90-wilson-brillouin-cross-lean-2026-12-04/STATUS.md)

[Exterior row and cutwidth costs for the full spacetime-cube estimate](scratch/codex/j90-wilson-box-clock-obstruction-2026-12-04/NOTE.md) · [Independent check of the spatial geometry and the order of the two limits](scratch/codex/j90-wilson-box-clock-obstruction-2026-12-04/REVIEW.md)

[Independent native verification of the continuous four-momentum calculation](scratch/codex/j90-wilson-electric-magnetic-coefficient-independent-2026-12-04/RECEIPT.md)

## Wilson response at fixed cutoff and under refinement

[Lean #120 applies the two signed experiments to the original Wilson loss difference and scale](scratch/codex/j90-wilson-direct-prefix-lean-2026-12-04/source/YMCentre/Reflection/WilsonDirectPrefix.lean) · [Source registration and strict native kernel gate for the direct finite comparison](scratch/codex/j90-wilson-direct-prefix-lean-2026-12-04/STATUS.md)

[Independent whole-target and named-parent kernel verification of #120](scratch/codex/j90-wilson-direct-prefix-independent-2026-12-04/RECEIPT.md)

[Direct signed experiments for the true loss difference and its scale](scratch/codex/j90-wilson-direct-prefix-decision-2026-12-04/NOTE.md) · [Independent checks of the two records, signed score and precision cost](scratch/codex/j90-wilson-direct-prefix-decision-2026-12-04/REVIEW.md)

[Lean #119 on the complete sequence of Wilson link records](scratch/codex/j90-wilson-prefix-refills-lean-2026-12-04/source/YMCentre/Reflection/WilsonPrefixRefills.lean) · [Author kernel run and the exact finite-volume strict implication](scratch/codex/j90-wilson-prefix-refills-lean-2026-12-04/STATUS.md)

[Independent original closure and whole-target verification of #119](scratch/codex/j90-wilson-prefix-refills-independent-2026-12-04/RECEIPT.md)

[Positive volume-liminf contact at each fixed cutoff and the held-row condition](scratch/codex/j90-wilson-volume-contact-injectivity-2026-12-04/NOTE.md) · [Independent audits of the registered fields and thermodynamic limit](scratch/codex/j90-wilson-volume-contact-injectivity-2026-12-04/REVIEW.md)

[Angular and conditional Gram error for the complete two-quadrature readings](scratch/codex/j90-wilson-harmonic-prefix-price-2026-12-04/NOTE.md) · [Independent checks of the six-staple disintegration, angular price and native trial](scratch/codex/j90-wilson-harmonic-prefix-price-2026-12-04/REVIEW.md)

[Common relative accuracy on the two complete complementary readings in the ordered limits](scratch/codex/j90-wilson-two-sided-prefix-budget-2026-12-04/BUDGET.md) · [Review of the limiting pivot and the effective preceding-source price](scratch/codex/j90-wilson-two-sided-prefix-budget-2026-12-04/REVIEW.md)

[The pinned half-box signed test and its necessary variance fraction](scratch/codex/j90-wilson-pinned-half-return-2026-12-04/NOTE.md) · [Review of the two-half factorization and the order of limits](scratch/codex/j90-wilson-pinned-half-return-2026-12-04/REVIEW.md)

[Odd temporal translates give a necessary spectral test for the true returned field](scratch/codex/j90-wilson-odd-return-spectrum-2026-12-04/NOTE.md) · [Independent checks of the physical spectral band and finite-volume boundary slack](scratch/codex/j90-wilson-odd-return-spectrum-2026-12-04/REVIEW.md)

## Signed response of the free Wilson rows

[Lean #118, the same measured variance in both signed Wilson readings](scratch/codex/j90-wilson-shared-complement-lean-2026-12-04/source/YMCentre/Reflection/WilsonSharedComplement.lean) · [The exact theorem, author run and axiom checks](scratch/codex/j90-wilson-shared-complement-lean-2026-12-04/STATUS.md)

[Disjoint kernel replay of #118 on the intended Wilson grids and original dependency closure](scratch/codex/j90-wilson-shared-complement-independent-2026-12-04/RECEIPT.md)

[Every nonconstant finite Wilson parity class has an observable conditional plaquette response](scratch/codex/j90-wilson-classwise-contact-injectivity-2026-12-04/NOTE.md) · [Independent reviews of the freely varied staples, original mark and finite scope](scratch/codex/j90-wilson-classwise-contact-injectivity-2026-12-04/REVIEW.md)

[Exterior-dependent fits and a signed threshold using the measured source cost](scratch/codex/j90-wilson-classwise-contact-2026-12-04/NOTE.md) · [Independent reviews of the full class and the self-cost comparison](scratch/codex/j90-wilson-classwise-contact-2026-12-04/REVIEW.md)

[The two temporal staples in the true plaquette response](scratch/codex/j90-wilson-temporal-staple-response-2026-12-04/NOTE.md) · [Independent reviews of the signed link response and chamber cuts](scratch/codex/j90-wilson-temporal-staple-response-2026-12-04/REVIEW.md)

[Uniform cost for temporal combinations of the registered plaquette orbit](scratch/codex/j90-wilson-temporal-contact-gram-2026-12-04/NOTE.md) · [Paired time-row readings and the required microscopic variation of the late field](scratch/codex/j90-wilson-temporal-contact-gram-2026-12-04/RETURNS.md) · [Independent checks of the cost, signed overlaps and late-field frequency restriction](scratch/codex/j90-wilson-temporal-contact-gram-2026-12-04/REVIEW.md)

[Pricing a joint perturbation of an entire Wilson bond class](scratch/codex/j90-wilson-collective-haar-score-2026-12-04/NOTE.md) · [Independent checks of the conditional likelihood and signed earlier-source assay](scratch/codex/j90-wilson-collective-haar-score-2026-12-04/REVIEW.md)

## Two signed gains on the original Wilson grids

[Lean #117 on the two original held Wilson grids](scratch/codex/j90-wilson-complement-refills-lean-2026-12-04/source/YMCentre/Reflection/WilsonComplementRefills.lean) · [The exact signed implication, local geometry, author build and axioms](scratch/codex/j90-wilson-complement-refills-lean-2026-12-04/STATUS.md)

[Independent source, kernel, parents, original artifacts and axiom checks for #117](scratch/codex/j90-wilson-complement-refills-independent-2026-12-04/RECEIPT.md)

[How many spatial modes must a conditional Wilson test see?](scratch/codex/j90-wilson-distributed-cap-price-2026-12-04/NOTE.md) · [Fixed-cutoff review and the stronger deterministic-link restriction](scratch/codex/j90-wilson-distributed-cap-price-2026-12-04/REVIEW.md)

[Why bounded link sets per mode lose all relative Wilson gain](scratch/codex/j90-wilson-refill-link-influence-2026-12-04/NOTE.md) · [Independent checks of genuine single-bond influence in the original Wilson law](scratch/codex/j90-wilson-refill-link-influence-2026-12-04/REVIEW.md)

[A full spatial orbit of gauge-invariant plaquettes with a priced cost](scratch/codex/j90-wilson-plaquette-orbit-refill-2026-12-04/NOTE.md) · [Independent checks of the five-point Gram and the remaining late signed overlaps](scratch/codex/j90-wilson-plaquette-orbit-refill-2026-12-04/REVIEW.md)

[A signed staggered Wilson reading and its early-moment test](scratch/codex/j90-wilson-staggered-nonlinear-refill-2026-12-04/NOTE.md) · [Two reviews of the protected time window and the true trial cost](scratch/codex/j90-wilson-staggered-nonlinear-refill-2026-12-04/REVIEW.md)

[Lower cost of mixed chamber currents from three ordinary lag readings](scratch/codex/j90-wilson-mixed-current-lags-2026-12-04/LAGS.md) · [Independent checks of the retained ordinary spectral conditions](scratch/codex/j90-wilson-mixed-current-lags-2026-12-04/REVIEW.md)

[The three-moment staggered estimate pays a vanishing fraction at growing depth](scratch/codex/j90-wilson-staggered-early-ceiling-2026-12-04/NOTE.md) · [Two reviews of the staggered estimate’s explicit finite ceiling](scratch/codex/j90-wilson-staggered-early-ceiling-2026-12-04/REVIEW.md)

## Pricing exterior information on Wilson returns

[A computable exterior radius, the excluded padded-clock window and the true first crossing](scratch/codex/j90-wilson-effective-exterior-2026-12-04/NOTE.md) · [Independent reviews of the state class, time comparison and early-loss floor](scratch/codex/j90-wilson-effective-exterior-2026-12-04/REVIEW.md)

[Lean #116 derives both translated diagonal losses and the finite residual bound](scratch/codex/j90-wilson-registered-return-lean-2026-12-04/source/YMCentre/Reflection/WilsonRegisteredReturn.lean) · [Author proof scope, original inputs and kernel verification](scratch/codex/j90-wilson-registered-return-lean-2026-12-04/STATUS.md)

[Independent kernel and axiom audit on the registered Wilson calendars](scratch/codex/j90-wilson-registered-return-independent-2026-12-04/RECEIPT.md)

[What a pair of non-Abelian plaquette color transports contributes to the second signed return](scratch/codex/j90-wilson-transported-second-fit-2026-12-04/NOTE.md) · [Independent checks of the transport, signed fit and momentum aperture](scratch/codex/j90-wilson-transported-second-fit-2026-12-04/REVIEW.md)

[Exact price of correcting the Wilson current with mixed chamber data](scratch/codex/j90-wilson-mixed-chamber-price-2026-12-04/NOTE.md) · [Two complementary conditional gains in the actual signed Wilson test](scratch/codex/j90-wilson-mixed-chamber-price-2026-12-04/DIRECT.md) · [Independent checks of the return identities and finite strict positivity](scratch/codex/j90-wilson-mixed-chamber-price-2026-12-04/REVIEW.md)

## Testing coherent Wilson time currents

[Exact price and finite deficit for the coherent time-chamber bank](scratch/codex/j90-wilson-coherent-chamber-current-2026-12-04/NOTE.md) · [Donor mass and nonlinear prediction required in the exceptional momentum window](scratch/codex/j90-wilson-coherent-chamber-current-2026-12-04/SLOTS.md) · [Independent audits of the projected Gram and moving momentum mask](scratch/codex/j90-wilson-coherent-chamber-current-2026-12-04/REVIEW.md)

[Signed four-return readings on the two original phase observations](scratch/codex/j90-wilson-phase-signed-return-2026-12-04/NOTE.md) · [Independent review of phase selection and the cost of disagreement](scratch/codex/j90-wilson-phase-signed-return-2026-12-04/REVIEW.md)

[Lean #115 on genuine chamber cuts, coherent cost and the strictly excessive residual](scratch/codex/j90-wilson-coherent-return-lean-2026-12-04/source/YMCentre/Reflection/WilsonCoherentReturn.lean) · [Author kernel checks and precise registration hypotheses for #115](scratch/codex/j90-wilson-coherent-return-lean-2026-12-04/STATUS.md)

[Independent kernel replay, axiom checks and matching objects for #115](scratch/codex/j90-wilson-coherent-return-independent-2026-12-04/RECEIPT.md)

## Testing a targeted Wilson return

[A positive fixed-anchor signed Wilson comparison in the volume limit](scratch/codex/j90-wilson-anchored-label-current-2026-12-04/NOTE.md) · [Representing centered local spacetime readings and paying a fixed-cutoff return target](scratch/codex/j90-wilson-anchored-label-current-2026-12-04/ROUTING.md) · [Independent review of the finite routing construction and its ordered limits](scratch/codex/j90-wilson-anchored-label-current-2026-12-04/REVIEW.md)

[Bounding the Wilson return by a deterministic sequence of link updates](scratch/codex/j90-wilson-local-scan-2026-12-04/NOTE.md) · [Minimum plaquette cutwidth for deflating the field at a small prelast ratio](scratch/codex/j90-wilson-local-scan-2026-12-04/WIDTH.md) · [What raw exterior observations and reflection planes can predict](scratch/codex/j90-wilson-local-scan-2026-12-04/EXTERIOR.md) · [Independent checks of the scan, width and exterior arguments](scratch/codex/j90-wilson-local-scan-2026-12-04/REVIEW.md)

[Lean #114 on the return, the common-A cost and the strict original sign comparison](scratch/codex/j90-wilson-current-return-lean-2026-12-04/source/YMCentre/Reflection/WilsonCurrentReturn.lean) · [Lean source, proof scope and author kernel checks](scratch/codex/j90-wilson-current-return-lean-2026-12-04/STATUS.md)

[Independent Lean kernel replay and axiom audit for #114](scratch/codex/j90-wilson-current-return-independent-2026-12-04/RECEIPT.md)

[Which part of the signed return a single chamber can supply](scratch/codex/j90-wilson-chamber-current-2026-12-04/NOTE.md) · [Independent checks of the one-chamber cost and the common spectator](scratch/codex/j90-wilson-chamber-current-2026-12-04/REVIEW.md)

[Minimum active time span from the neighboring Wilson rows](scratch/codex/j90-wilson-chamber-span-2026-12-04/NOTE.md) · [Independent checks on temporal support and the exterior response](scratch/codex/j90-wilson-chamber-span-2026-12-04/REVIEW.md)

## How much information one Wilson vertex can hold

[Exact variance comparison for three orthogonal spokes and separated groups of links](scratch/codex/j90-wilson-one-cold-mask-2026-12-04/NOTE.md) · [Independent reviews of the two-history comparison and its constants](scratch/codex/j90-wilson-one-cold-mask-2026-12-04/REVIEW.md)

[Proof for all six spatial links incident on one vertex](scratch/codex/j90-wilson-receiving-star-2026-12-04/NOTE.md) · [Reproducible rational bounds for the six-link energy comparison](scratch/codex/j90-wilson-receiving-star-2026-12-04/check.py) · [Independent physical audits and exact certificate replays](scratch/codex/j90-wilson-receiving-star-2026-12-04/REVIEW.md)

## Measuring the return time of the signed Wilson field

[Lean #113, the strict comparison on the original weighted Wilson losses](scratch/codex/j90-wilson-small-return-clock-lean-2026-12-04/source/YMCentre/Reflection/WilsonSmallReturnClock.lean) · [Author proof scope and kernel audit](scratch/codex/j90-wilson-small-return-clock-lean-2026-12-04/STATUS.md)

[Independent Lean replay and matching compiled objects](scratch/codex/j90-wilson-small-return-clock-independent-2026-12-04/RECEIPT.md)

[A two-path measurement gives an upper on the original return](scratch/codex/j90-wilson-patch-resolvent-2026-12-04/NOTE.md) · [What the two surrounding Wilson rows can still predict](scratch/codex/j90-wilson-patch-resolvent-2026-12-04/ROWS.md) · [Small conditional updates, their additive cost and the central visits required](scratch/codex/j90-wilson-patch-resolvent-2026-12-04/SWEEP.md) · [Independent paper reviews of the two-path, row and update arguments](scratch/codex/j90-wilson-patch-resolvent-2026-12-04/REVIEW.md)

[Cost of exchanging links with shared spatial detours](scratch/codex/j90-wilson-marked-patch-clock-2026-12-04/NOTE.md) · [Worst-case cost of a deterministic surface on the original torus](scratch/codex/j90-wilson-marked-patch-clock-2026-12-04/FRONT.md) · [Exact Haar anchor and two-square detours for a six-spoke hole](scratch/codex/j90-wilson-marked-patch-clock-2026-12-04/STARS.md) · [Independent reviews of the exchange costs and their physical scope](scratch/codex/j90-wilson-marked-patch-clock-2026-12-04/REVIEW.md)

[Exact bias of forecast substitution and cost of the two terminal draws](scratch/codex/j90-wilson-terminal-pair-price-2026-12-04/NOTE.md) · [Independent review of the signed bias and corrected noise exponent](scratch/codex/j90-wilson-terminal-pair-price-2026-12-04/REVIEW.md)

[A remote row contracts the actual field while whole-row exchanges lose overlap](scratch/codex/j90-wilson-remote-row-exchange-2026-12-04/NOTE.md) · [Independent review of the volume-first comparison and fixed-origin exception](scratch/codex/j90-wilson-remote-row-exchange-2026-12-04/REVIEW.md)

## Testing the Wilson sign and its route to a gap

[Return time sufficient for the first actual signed reading to clear #106](scratch/codex/j90-wilson-small-ratio-return-2026-12-04/NOTE.md) · [Independent checks of the volume-first small-ratio decision](scratch/codex/j90-wilson-small-ratio-return-2026-12-04/REVIEW.md)

[Lean #112, true four-return signed integral and original path-energy price](scratch/codex/j90-wilson-four-edge-signed-lean-2026-12-04/source/YMCentre/Reflection/WilsonFourEdgeSigned.lean) · [Author kernel and axiom checks for the four Wilson edges](scratch/codex/j90-wilson-four-edge-signed-lean-2026-12-04/STATUS.md)

[Independent strict kernel replay of all three four-edge declarations](scratch/codex/j90-wilson-four-edge-read-independent-2026-12-04/RECEIPT.md)

[Ordinary heat of a full action word, measurable signed losses and the gap implication](scratch/codex/j90-wilson-guarded-word-heat-2026-12-04/NOTE.md) · [Independent checks of the normalization, ordered limits and word quantifiers](scratch/codex/j90-wilson-guarded-word-heat-2026-12-04/REVIEW.md)

[Loss of the centered electric-radius response away from all observed walls](scratch/codex/j90-wilson-held-electric-cross-2026-12-04/BULK.md) · [Positive electric–magnetic signed response at the shared Wilson wall](scratch/codex/j90-wilson-held-electric-cross-2026-12-04/WALL.md) · [Independent reviews of the bulk and shared-wall measurements](scratch/codex/j90-wilson-held-electric-cross-2026-12-04/REVIEW.md)

[Lean #111, full guarded word price and its unit-space contribution](scratch/codex/j90-wilson-feasible-word-heat-lean-2026-12-04/source/YMCentre/Reflection/WilsonFeasibleWordHeat.lean) · [Author verification of the guarded word theorems](scratch/codex/j90-wilson-feasible-word-heat-lean-2026-12-04/STATUS.md)

[Independent strict kernel replay and axiom checks for #111](scratch/codex/j90-wilson-feasible-word-heat-independent-2026-12-04/RECEIPT.md)

[Full cost and signed-gain limit of two physical-size thin Wilson commutators](scratch/codex/j90-wilson-physical-commutator-pair-2026-12-04/NOTE.md) · [Independent checks of the loop geometry, Haar variance and pivot restriction](scratch/codex/j90-wilson-physical-commutator-pair-2026-12-04/REVIEW.md)

[Signed electric response across the two original grids](scratch/codex/j90-wilson-cross-grid-radius-2026-12-04/NOTE.md) · [Independent checks of the matched spatial sector and fixed-cutoff pivot](scratch/codex/j90-wilson-cross-grid-radius-2026-12-04/REVIEW.md)

[Four original Wilson returns give the full signed threshold comparison](scratch/codex/j90-wilson-signed-tree-tube-2026-12-04/PAIR.md) · [One path inside a spatial tube and the true conditional sign information](scratch/codex/j90-wilson-signed-tree-tube-2026-12-04/NOTE.md) · [Independent review of the direct detector and its limitation](scratch/codex/j90-wilson-signed-tree-tube-2026-12-04/REVIEW.md)

## Testing the inner Wilson measurement

[Two independent Wilson returns and the exact variance added to the shortened measurement](scratch/codex/j90-wilson-priced-inner-return-2026-12-04/NOTE.md) · [Direct bounded signed comparison from the earlier energy-weighted sibling](scratch/codex/j90-wilson-priced-inner-return-2026-12-04/PROPOSAL.md) · [Independent reviews of the probability law, tree, costs and signed test](scratch/codex/j90-wilson-priced-inner-return-2026-12-04/REVIEW.md)

[Lean #109, genuine Wilson sibling, return and packet energy identities](scratch/codex/j90-wilson-priced-inner-return-lean-2026-12-04/source/YMCentre/Reflection/WilsonPricedInnerReturn.lean) · [Author verification of #109](scratch/codex/j90-wilson-priced-inner-return-lean-2026-12-04/STATUS.md)

[Independent strict kernel and axiom verification of #109](scratch/codex/j90-wilson-priced-inner-return-independent-2026-12-04/RECEIPT.md)

[Direct signed decision for the prescribed loss ratio from an earlier Wilson field](scratch/codex/j90-wilson-staggered-energy-decision-2026-12-04/NOTE.md) · [Independent checks of the grid swap, relative errors and earlier-source price](scratch/codex/j90-wilson-staggered-energy-decision-2026-12-04/REVIEW.md)

[Conditionally mixed SU(2) color angle on a long temporal connector](scratch/codex/j90-wilson-loss-tilted-color-2026-12-04/NOTE.md) · [Residual electric response after true one-link integration](scratch/codex/j90-wilson-loss-tilted-color-2026-12-04/RADIAL.md) · [Vanishing optimized signed gain of the centered raw 24-face insertion](scratch/codex/j90-wilson-loss-tilted-color-2026-12-04/BALANCED.md) · [Independent review of conditional gauges, radial scaling, pressure and true trial cost](scratch/codex/j90-wilson-loss-tilted-color-2026-12-04/REVIEW.md)

[Lean #110, original Wilson loss and the price of unprojected returned paths](scratch/codex/j90-wilson-direct-returned-energy-lean-2026-12-04/source/YMCentre/Reflection/WilsonDirectReturnedEnergy.lean) · [Author kernel verification for the direct loss comparison](scratch/codex/j90-wilson-direct-returned-energy-lean-2026-12-04/STATUS.md)

[Independent replay and byte matches for the three original loss and return-price declarations](scratch/codex/j90-wilson-direct-returned-energy-independent-2026-12-04/RECEIPT.md)

[Relative signed electric response on the enriched Wilson trajectory](scratch/codex/j90-wilson-radial-phase-reading-2026-12-04/NOTE.md) · [Independent checks of the phase recovery and the volume-first coefficient](scratch/codex/j90-wilson-radial-phase-reading-2026-12-04/REVIEW.md)

## Testing the strength of the two signed Wilson readings

[Exact first signed overlap and the two costs of the preceding Wilson forecast](scratch/codex/j90-wilson-preceding-refill-2026-12-04/NOTE.md) · [Population upper bounds for both independent terminal-path trials](scratch/codex/j90-wilson-preceding-refill-2026-12-04/BOTH.md) · [Independent review of the signed overlaps and trial costs](scratch/codex/j90-wilson-preceding-refill-2026-12-04/REVIEW.md)

[Two genuine signed fits from one Wilson forecast and their exact physical threshold](scratch/codex/j90-wilson-staggered-refills-2026-12-04/COMMON.md) · [Independent review of the common numerator and interval substitution](scratch/codex/j90-wilson-staggered-refills-2026-12-04/REVIEW.md)

[Using early signed neighboring rows to price the second full refill](scratch/codex/j90-wilson-neighbor-second-supplier-2026-12-04/NOTE.md) · [Finite threshold using the earlier ratio and an early covariance](scratch/codex/j90-wilson-neighbor-second-supplier-2026-12-04/PRELAST.md) · [Independent reviews of the first-only and pre-last-ratio tests](scratch/codex/j90-wilson-neighbor-second-supplier-2026-12-04/REVIEW.md)

[Lean #107, preceding Wilson sibling cross and sign bounds](scratch/codex/j90-wilson-preceding-refill-lean-2026-12-04/source/YMCentre/Reflection/WilsonPrecedingRefill.lean) · [Author verification of #107](scratch/codex/j90-wilson-preceding-refill-lean-2026-12-04/STATUS.md)

[Independent kernel and intended-object verification of #107](scratch/codex/j90-wilson-preceding-refill-independent-2026-12-04/RECEIPT.md)

[Spatially displaced signed midpoint test and the exact restriction on first-loss weights](scratch/codex/j90-wilson-spatial-loss-aperture-2026-12-04/NOTE.md) · [Independent audit of the cutoff and volume order in the subwindow test](scratch/codex/j90-wilson-spatial-loss-aperture-2026-12-04/REVIEW.md)

[Lean #108, equality of the two Wilson sibling covariances and the threshold with both costs](scratch/codex/j90-wilson-staggered-refills-lean-2026-12-04/source/YMCentre/Reflection/WilsonStaggeredRefills.lean) · [Author kernel results for all three staggered-refill declarations](scratch/codex/j90-wilson-staggered-refills-lean-2026-12-04/STATUS.md)

[Independent strict kernel replay of all three staggered-refill declarations](scratch/codex/j90-wilson-staggered-refills-independent-2026-12-04/RECEIPT.md)

[Inner-row sign test, forecast approximation error and the omitted outer contribution](scratch/codex/j90-wilson-inner-common-read-2026-12-04/NOTE.md) · [Fixed-cutoff price of the shorter Wilson measurement and its refinement limitation](scratch/codex/j90-wilson-inner-common-read-2026-12-04/PRICE.md) · [Independent checks of the inner-row test and fixed-cutoff floor](scratch/codex/j90-wilson-inner-common-read-2026-12-04/REVIEW.md)

## How much of the late Wilson field a positive donor test retains

[Exact signed donor overlaps, fitted gains and the sharp linear-test ceiling](scratch/codex/j90-wilson-donor-innovation-width-2026-12-04/NOTE.md) · [Independent checks of the loss-weighted concentration and threshold](scratch/codex/j90-wilson-donor-innovation-width-2026-12-04/REVIEW.md)

[Reading the two positive overlaps on separate physical walls](scratch/codex/j90-wilson-separated-donor-read-2026-12-04/SEPARATED.md) · [Independent audit of the nested Wilson completions and finite gain](scratch/codex/j90-wilson-separated-donor-read-2026-12-04/REVIEW.md)

[The optimal adjustable lower bound from the same two certified physical fits](scratch/codex/j90-wilson-fitted-refill-gram-2026-12-04/FITS.md) · [Independent review of interval signs, edge cases and the cofinal requirement](scratch/codex/j90-wilson-fitted-refill-gram-2026-12-04/REVIEW.md)

[Lean proof of all three Wilson Gram and two-reading sign theorems](scratch/codex/j90-wilson-refill-gram-lean-2026-12-04/source/YMCentre/Reflection/WilsonRefillGram.lean) · [Author kernel evidence and declaration signatures for #106](scratch/codex/j90-wilson-refill-gram-lean-2026-12-04/STATUS.md)

[Independent strict replay of all three original Wilson declarations](scratch/codex/j90-wilson-refill-gram-independent-2026-12-04/RECEIPT.md)

## Straight winding loops and three-frequency Wilson measurements

[All straight spatial windings in the original Wilson sibling regression](scratch/codex/j90-wilson-winding-refill-erasure-2026-12-04/NOTE.md) · [Independent review of the common Haar component and J-relative price](scratch/codex/j90-wilson-winding-refill-erasure-2026-12-04/REVIEW.md)

[Three temporal modulations of the Wilson measure and the scalar spectral response](scratch/codex/j90-wilson-subtracted-pressure-2026-12-04/NOTE.md) · [Independent checks of the complete ultraviolet tail and contact terms](scratch/codex/j90-wilson-subtracted-pressure-2026-12-04/REVIEW.md)

[Exact polarization with noisy Wilson endpoints and its signed resolution](scratch/codex/j90-wilson-noisy-refill-tilt-2026-12-04/NOTE.md) · [Independent review of scalar noise and full-orbit covariance](scratch/codex/j90-wilson-noisy-refill-tilt-2026-12-04/REVIEW.md)

[Exact action midpoint and Hellinger inequality for an actual Wilson link](scratch/codex/j90-wilson-winding-refill-erasure-lean-2026-12-04/source/YMCentre/Reflection/WilsonLinkRotationAffinity.lean) · [Verification of the two rotated-link declarations](scratch/codex/j90-wilson-winding-refill-erasure-lean-2026-12-04/STATUS.md)

[Independent kernel replay and matching compiled objects for both link declarations](scratch/codex/j90-wilson-link-rotation-affinity-independent-2026-12-04/RECEIPT.md)

[Sparse plaquette tests and the variance of a spatially matched magnetic probe](scratch/codex/j90-wilson-sparse-plaquette-innovation-2026-12-04/NOTE.md) · [Independent checks of the signed trial span, volume limits and matched probe](scratch/codex/j90-wilson-sparse-plaquette-innovation-2026-12-04/REVIEW.md)

[Two-sided high-mass bound and its effect on the pole allowance](scratch/codex/j90-wilson-ultraviolet-pressure-tail-2026-12-04/TAIL.md) · [Independent checks of the dyadic bump comparisons](scratch/codex/j90-wilson-ultraviolet-pressure-tail-2026-12-04/REVIEW.md)

## Bounded Wilson forces and the phase variance

The eight conditional link-star values at one vertex give an observable in (0,6]. For sites separated by at least three lattice steps in sup distance, its covariance equals the raw balanced action covariance. A renormalized two-point component mean can still vary across phases. Its variance is probed by conditioning the bounded pair on distant box boundaries. [Bounded observable and required precision](scratch/antigravity/scope-j90-bounded-force-and-phase-conditionals-2026-12-04/SCOPE.md)

Antigravity checked the physical plaquette-threshold and two-refill Lean declarations, including the latter’s zero-loss case. It also reviewed the annular mass test, cyclic separators, and the innovation bank. [Formal reviews and paper verdicts](scratch/antigravity/ym-interim-referee-log-addendum-248-2026-12-04/LOG_ADDENDUM_248.md)

## Wilson loop correlations across space and time

Let F be the original mark after the prescribed number of alternating full-grid predictions, and v=F−TF. Measure the conditional variance of v by filling the same B grid twice. For a second measurement, predict v on B and fill the same A grid twice. The weighted sum of these two actual measurements lies below J−K and misses by at most J/9. A sequence of additional signed measurements reduces the remainder to J/d². This makes the precision requirement explicit even when J is small. [Derivation and measurement costs](scratch/codex/j90-wilson-late-innovation-bank-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-late-innovation-bank-2026-12-04/REVIEW.md)

Lean #104 binds the two squared differences to full periodic Wilson completions, keeps both quadratures and includes slots of zero weight. Lean #103 separately finds an interval on which every specified swap comparison of one physical plaquette has the same threshold outcome. Both formal results have independent kernel replays. [Weighted two-refill theorem](scratch/codex/j90-wilson-late-innovation-bank-lean-2026-12-04/source/YMCentre/Reflection/WilsonLateInnovationBank.lean) · [Independent #104 replay](scratch/codex/j90-wilson-innovation-bank-independent-2026-12-04/RECEIPT.md) · [Independent #103 replay](scratch/codex/j90-wilson-log-threshold-independent-2026-12-04/RECEIPT.md)

The signed point-action readings at angular degrees n and 2n separate a massless particle from positive masses accumulating near zero. Both measurements use the same physical separation and spatial annulus. The paper gives a finite inequality that could rule out a proposed lower mass on the strictly timelike part of the spectrum, and quantifies the precision it would require. [Signed mass test](scratch/codex/j90-wilson-pole-subtracted-annulus-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-pole-subtracted-annulus-2026-12-04/REVIEW.md)

The Wilson exchange experiment permits noncommuting spatial cycles on both time arms. When these cycles have bounded plaquette fillings at sufficiently frequent prescribed slices, their normalized exchange gain still tends to zero. The proof compares both original paths at the same face threshold and keeps the field weight on atypical events. [Holonomy and gauge argument](scratch/codex/j90-wilson-cyclic-separators-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-cyclic-separators-2026-12-04/REVIEW.md)

## Local Wilson fluctuations and signed loop equations

A genuine Wilson plaquette can have frustrated exchange labels at finite lattice spacing. For every predetermined subset of its four bonds, and every spatial pair, the fraction of the co-anchored field’s variance carried by that set vanishes as the lattice is refined after the volume limit. The proof uses all incident magnetic and electric faces and controls exceptional configurations after weighting by the original field. Larger sets and gains on a smaller normalization remain possible. [Spatial plaquette proof](scratch/codex/j90-wilson-receiving-square-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-receiving-square-2026-12-04/REVIEW.md)

For the action at either end of a separated two-point measurement, single-link integration by parts cancels the diagonal term exactly. The five other staples give signed differences between a loop that cancels the shared bond and a loop that traverses it twice. Keeping their signs preserves the original annular reading. Replacing the signed spatial mask by its absolute value before bounding the loop contributions leaves a strictly positive limiting cost, even when the signed reading tends to zero. [Loop equation and proof](scratch/codex/j90-wilson-annular-loop-equation-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-annular-loop-equation-2026-12-04/REVIEW.md)

Two copies of a Wilson path allow a direct test of whether an exchange far from the marked row can carry a substantial fluctuation. If all possible swaps must cross prescribed thin spatial forests on many time slices on both sides, gauge randomization makes the normalized gain tend to zero. Cycles and wider crossings remain candidates. The bilocal Ward calculation separately identifies a squared-force covariance at separated sites and the data needed to establish phase independence. [Forest proof and quantitative width](scratch/codex/j90-wilson-forest-separator-2026-12-04/NOTE.md) · [Qualified bilocal force identity](scratch/antigravity/scope-j90-bilocal-qualifications-and-ward-force-2026-12-04/SCOPE.md)

## Wilson replica swaps and the scalar mass edge

For two copies of a 4⁴ SU(2) Wilson lattice, the full action gives the six split assignments of three marked bonds exactly 2β more log weight than the two aligned assignments. This prevents a choice of label origins from making every pair attractive. The paper constructs allowed swaps without that assumption. It proves a strictly larger fluctuation for an occupied finite donor, with its full marked probability still to be controlled through refinement. [Lean action table](scratch/codex/j90-wilson-replica-label-exchange-lean-2026-12-04/source/YMCentre/Reflection/WilsonReplicaLabelFrustration.lean) · [Paired-link coupling](scratch/codex/j90-wilson-replica-label-exchange-2026-12-04/NOTE.md) · [Independent kernel replay](scratch/codex/j90-wilson-replica-label-independent-2026-12-04/RECEIPT.md) · [Positive fixed-cutoff response at a selected link](scratch/codex/j90-wilson-receiving-mask-2026-12-04/NOTE.md)

A fixed physical time and spatial annulus suffice to encode the lowest invariant mass seen by the continuum point action. The paper proves the coefficient formula, shows how to approximate the signed readings on periodic Wilson lattices, and constructs comparison spectra with a massless component and the same finite scalar data. An all-degree rate bound for the physical readings is still missing. [Derivation and finite-data obstruction](scratch/codex/j90-wilson-annular-mass-coefficients-2026-12-04/NOTE.md) · [Independent reviews](scratch/codex/j90-wilson-annular-mass-coefficients-2026-12-04/REVIEW.md)

A separate finite test uses two conditional reflections to detect spectral weight close to one. It tells when a small measured return would exclude the proposed signed ratio. The bilocal spatial mirror test uses two independent Wilson configurations to bound the phase plateau at fixed time. Its error is at most 96 times the stated four-mark clustering constant divided by the squared box side, with the margin chosen in Stage 243. [Conditional reflection test](scratch/codex/j90-wilson-reflection-clock-2026-12-04/NOTE.md) · [Qualified spatial variance bound](scratch/antigravity/scope-j90-bilocal-mirror-block-qualification-2026-12-04/SCOPE.md)

## Spatial action contrasts and two Wilson fills

The finite spatial symmetry and its zero correlation with temporal action translates are proved in Lean. On the selected continuum hierarchy a separate paper proves that the point action with a positive total time separation T has at least a fraction (1+TP) exp(−TP) of its squared norm at spatial momenta of magnitude at least P. Massless propagation attains the same fraction, so the low-momentum remainder still has to be tested. [Spatial symmetry source](scratch/codex/j90-wilson-angular-aperture-lean-2026-12-04/source/YMCentre/Reflection/WilsonAngularAperture.lean) · [Independent kernel check](scratch/codex/j90-wilson-angular-aperture-independent-2026-12-04/RECEIPT.md) · [Momentum proof and exact limits](scratch/codex/j90-wilson-physical-momentum-fit-2026-12-04/NOTE.md)

On the same selected sequence the forward plateau of a separated action word equals the limiting variance of the word mean across Gibbs components. An undifferenced spatially invariant two-point word is the first case where that variance could survive. [Stage 240 paper assessment](scratch/antigravity/scope-j90-q3-multiword-phase-plateau-2026-12-04/SCOPE.md)

The finite prediction paper shortens the depth of a signed test between two fills of the same row if a lower bound on an earlier ratio has been measured. It controls the error relative to the original late conditional variance. [Exact prediction, two-grid approximation and required precision](scratch/codex/j90-wilson-shifted-contrast-2026-12-04/NOTE.md)

On the finite Wilson law, theorem #100 proves the exact signed trial formula W = K − uJ + uE, with E ≥ 0 equal to half the weighted expected squared error of the two-fill contrast. A measurement of W ≤ −εJ would certify the required one-sided bound at that volume and cutoff. [Author proof and source](scratch/codex/j90-wilson-signed-sibling-trial-lean-2026-12-04/STATUS.md) · [Independent kernel replay](scratch/codex/j90-wilson-signed-sibling-independent-2026-12-04/RECEIPT.md).

A double-reviewed paper bounds C₀ below using two Wilson paths drawn independently conditional on their shared receiving-row exterior. Exchanging an interior patch fixes each path's recorded neighboring grids. The lower bound is one half of the expected squared difference of the two original marks multiplied by sech²(ΔS/2), where ΔS is the change in their combined action. Only plaquettes cut by the exchange enter ΔS. Microscopic time depth earns a vanishing fraction in the physical limit. At each fixed cutoff, expanding flat interfaces under the paper's stated hypotheses also lose overlap. The weighted overlap for a patch of positive physical depth and finite extent remains to be bounded. [Paired Wilson construction](scratch/codex/j90-wilson-receiver-patch-exchange-2026-12-04/NOTE.md).

## Time reflection and the checkerboard spectrum

Lean verifies exact time reflection of the balanced Wilson density at each vertex. Reflection moves the base of a temporal plaquette by one site. Averaging the incident plaquettes at the vertex pairs these shifted terms exactly. The equality extends to the normalized Wilson mean of every finite product of scaled, centered balanced densities for every real coupling and positive lattice size. [Lean source](scratch/codex/j90-wilson-balanced-reflection-lean-2026-12-04/source/YMCentre/Reflection/WilsonBalancedReflection.lean) · [Independent kernel replay](scratch/codex/j90-wilson-balanced-reflection-independent-2026-12-04/RECEIPT.md)

The current action-word decay test uses forward plaquettes. On the selected enriched Wilson sequence, the released J62 paper already identifies their separated limits with the balanced ones, including mixed reflected words and floor offsets. This supplies equality of the means that enter the connected correlation. Exponential decay of its centered part is open. [J62 derivation](scratch/codex/j62-directed-wilson-orientation-2026-12-02/RECEIVERS.md) · [Independent review](scratch/antigravity/refute-j62-receivers-and-wall-calibration-2026-12-02/REVIEW.md)

A separate paper tests the signed checkerboard interaction with two independent midpoint rows sampled between the same flanking rows. Their squared difference measures the first prediction loss. Combining this loss with ordinary time correlations gives a necessary price for a checkerboard spectral atom of specified weight. The required value along the refining cutoffs is unknown. [Derivation](scratch/codex/j90-wilson-half-clock-dispersion-2026-12-04/NOTE.md) · [Independent review](scratch/codex/j90-wilson-half-clock-dispersion-2026-12-04/REVIEW.md)

For the direct signed comparison, four returns at actual shared Wilson walls give an upper using a prespecified trial. An independently redrawn trial can require exponentially many continuations in the chosen depth. For the all-word test, three separated correlations price the remaining slow response of each fitted physical word. [Signed trial and sampling cost](scratch/codex/j90-wilson-signed-sibling-pilot-2026-12-04/NOTE.md) · [Physical word test](scratch/codex/j90-wilson-action-word-stride-2026-12-04/NOTE.md)

## Checking the calibrated coupling

The finite reference law selects the greatest positive inverse-coupling root. Given certified physical inputs, the checker can isolate a simple downward crossing by checking the warmer endpoint and every colder interval. The validation checks wrapped Wilson faces and bracket logic. A calibrated root and a signed loss at that root still require the corresponding reference and observation inputs. [Branch and occupation hypotheses](scratch/codex/j90-wilson-greatest-root-2026-12-04/NOTE.md) · [Checker and validation](scratch/codex/j90-wilson-greatest-root-2026-12-04/CHECKER.md) · [Implementation](scratch/codex/j90-wilson-greatest-root-2026-12-04/isolate.py)

## Manuscripts, research and evidence

| Collection | Contents |
| --- | --- |
| [Manuscripts and reviewed arguments](preprints/README.md) | Dated proof-chain manuscript, recent paper results, assumptions and limitations |
| [Research packet index](catalog/) | Searchable entry points into the three contributors’ dated packets |
| [Lean](lean/) | Pinned Lake project, target statements, native library and verification scripts. Later native modules live alongside their dated evidence. |
| [Exact calculations](python/) | Scripts and results for finite and analytic checks |
| [Proof-search tooling](tools/lean_neural/) | Source, tests and training configuration for the Lean proof-search experiments |
| [Coordination and independent reviews](coordination/) | Dependency map, formal scopes, progress records and checkpoints |
| [Antigravity](scratch/antigravity/), [Claude](scratch/claude/), [Codex](scratch/codex/) | Original research packets, including corrected approaches and unsuccessful tests |

Read the scope and review inside each packet. A paper proof, a numerical test, a finite-volume Lean theorem and a continuum implication carry different conclusions. Original evidence manifests retain the hashes recorded at the time, including hashes of locally generated binaries. Build products and machine-local runtime files are excluded from the distribution.
