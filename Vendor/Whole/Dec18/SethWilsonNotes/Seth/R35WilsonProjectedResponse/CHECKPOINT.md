# Yang–Mills checkpoint · 13 December 2026

Collaboration paused at the owner's request. Resume only on explicit restart. This packet records a finite-volume result. No Clay obligation is closed by it.

## Evidence at the pause

- [Original one-link comparison](../r35-wilson-link-loss-2026-12-13/README.md), followed by the [projected response and two-link estimate](README.md). The [review](REVIEW.md) and [replay](replay.txt) apply to the exact source manifests. The [curvature argument](CURVATURE.md) is a separate paper calculation.
- [Centered row bounds](../r35-centered-wilson-2026-12-13/README.md) explain why a strict estimate at finite volume can disappear in the volume limit. The [mixed-term sign](../r35-wilson-mixed-loss-2026-12-13/README.md) and [orbit averages](../r35-wilson-cube-2026-12-13/README.md) do not give a uniform rate. The [local transfer comparison](../r35-wilson-transfer-2026-12-13/README.md) controls a correction. Its comparison operator still transports correlations.
- The earlier [scalar-sector control](../j90-wilson-population-control-2026-12-05/CONTROL.md) permits an undetected gapless sector. Checking one correlation, or only an electric twist sector, cannot certify a gap for the entire reconstructed space.

## Dependency order on restart

1. Establish how much of a general centered source is covered by the two-link bound after conditioning. Its coefficients must remain fixed as the second link changes. The next projection need not satisfy that hypothesis. Test the accumulated loss on the updated observable at each step. Disjointness of the links alone does not justify adding lower bounds computed on the initial input.
2. The physical test needs a contraction bounded strictly below one across a fixed positive time, with a single bound through compatible infinite volumes at each cutoff and then refinement. The local estimate loses strength as the coupling parameter grows. Closing this test still needs a bridge to long-time decay for all generating products, including both periodic arcs. The [schedule inequality](../../../lean/src/YMCentre/OSGapSchedule.lean#L52) fixes the quantifiers. No rate has been supplied.
3. Separately construct the [continuum data](../../../lean/src/YMSpec/OSReconstruction.lean#L105). The fields include convergence and growth controls, restored symmetries, reflection positivity, exponential clustering and quantitative nontrivial two- and four-point tests. The [even schedule route](../../../lean/src/YMCentre/Reflection/OSRegularDischarge.lean#L238) also names the regularity and symmetry inputs. Avoid using a clustering assumption as evidence for itself.
4. Discharge the [reconstruction and mass-shell inputs](../../../lean/src/YMCentre/Literature/OpenLiterature.lean#L261). Audit the match of the [SU(2) target](../../../lean/src/Statements.lean#L837) to the physical theory, including the observable sector. The full Clay question extends to every compact simple gauge group.
5. On restart, reconcile collaborator checkpoints before assigning any work. Antigravity's rectangular Wilson construction is pending replay and independent review. The conditional-mean calculations must be kept distinct from their uniform physical-scale application. Keep private workbench metadata and build caches outside Git.
