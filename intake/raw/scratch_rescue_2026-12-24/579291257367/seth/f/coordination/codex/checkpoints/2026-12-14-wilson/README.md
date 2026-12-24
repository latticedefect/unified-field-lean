# Yang–Mills collaboration checkpoint · December 14, 2026

Research paused at the owner's request. This checkpoint preserves three lines of work since `4b716a3c3c60c136996cde49e0e55e5993605d31` on `yang-mills`. The volume limit precedes lattice refinement. All three tracks use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The full Clay problem remains open. No formal target or independent approval status changes with this archive.

## What was proved

| Track | Evidence and scope |
|---|---|
| A · Codex | The [block comparison](../../../../scratch/codex/r36-wilson-blocks-2026-12-14/RESULT.md) handles separated masks and reduces the neighboring interaction to an interface estimate. The [latest signed sum estimate](../../../../scratch/codex/r36-wilson-blocks-2026-12-14/SHORT.md) handles arbitrary real plaquette weights, overlapping marks and pinned exteriors under the finite SU(2) Wilson law. See the [exact applications](../../../../scratch/codex/r36-wilson-blocks-2026-12-14/SLAudit.lean), [replay](../../../../scratch/codex/r36-wilson-blocks-2026-12-14/short-replay.txt) and [source inventory](../../../../scratch/codex/r36-wilson-blocks-2026-12-14/README.md). |
| B · Claude | [Conditional means](../../../../scratch/claude/r35-p1-conditional-mean-lean-2026-12-13/README.md) have an author replay. [The continuum map](../../../../scratch/claude/continuum-map-2026-12-14/MAP.md) identifies the next estimate. The [pair calculation](../../../../scratch/claude/continuum-pair-lean-2026-12-14/README.md) relates the raw second moment to the lattice covariance times the normalization squared when the site mean is subtracted. Its [replay](../../../../scratch/claude/continuum-pair-lean-2026-12-14/replay.txt) checks the identity and necessary implications. [The radial counterexample](../../../../scratch/claude/r35-p1-radial-remainder-2026-12-13/CHAIN3_V.md) is a paper argument. |
| C · Antigravity | The [December 13 packet](../../../../scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/README.md) remains frozen. The [December 14 construction](../../../../scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/README.md) isolates the unrestricted rectangular spectral argument and relates purity to a mid-slice Hellinger estimate. See [dependency separation](../../../../scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/ADDENDUM_DEC13_SEPARATION.md), [review](../../../../scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/REVIEW.md) and [replay](../../../../scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/replay.txt). |

The earlier local reviews of Track A checked the recurrence and the centered row consequence. The latter uses four distinct links per covered plaquette, a constant offset and the explicit size condition. The comparison for arbitrary backgrounds has a weaker conclusion. The last replay reports five kernel checks, 49 axiom lists confined to the three standard axioms and nine typed applications. Independent review of the whole chain remains outstanding. Claude's author checks and Antigravity's recorded review are preserved with their original scope.

## Which previously open hypotheses were removed

- **A** — Predicting an incident sum without using the marked links now has a proved lower cost, even when marks share a face. A single row witnessing failure is separated from all covered affine plaquette sums within the stated budget. The [fixed-volume obstruction](../../../../scratch/codex/r36-wilson-blocks-2026-12-14/TWIST.md) rules out interchanging the limits in an overly uniform estimate.
- **B** — The one-point cancellation and two-point normalization follow from translation invariance and centering. The paper analysis rules out one proposed exterior-uniform radial lower bound. It leaves the trace question open.
- **C** — The finite-volume feature construction removes the older restricted spectral dependency. The normalized partition ratio still requires a quantitative estimate.

## What remains unproved

Neither the block argument nor the spectral alternative gives a physical decay rate uniform through both limits. A continuum construction still needs a common renormalization trajectory, nonzero two-point and connected four-point observables, and the requisite regularity and symmetries. Reconstruction, a positive relativistic spectral gap and extension beyond SU(2) remain open. None of the formalized conditional statements supplies those premises by itself.

## Next smallest decisive questions

| Track | First unresolved test on resumption |
|---|---|
| A | Can the centered variance of a covered signed sum be bounded by its incident energies with no marked-link count and adequate coupling dependence along refinement? General nonlinear predictors would remain a separate obligation. |
| B | Can the Wilson pair at physical distance one be proved strictly positive on the required schedule, and can the change of the normalized covariance ratio from one refinement to the next be bounded by a summable geometric sequence? |
| C | Can the mid-slice bound give a common θ below one with 80 u₀ ≤ θ while a L₀ stays bounded in physical units? |

**Preservation checks.** Run `shasum -a 256 -c coordination/codex/checkpoints/2026-12-14-wilson/SHA256SUMS` from the repository root. This covers the seven packet directories, including earlier source manifests and the two files omitted by collaborator manifests, the continuum map and the conditional-mean log. It also covers the Lean pins and the shared gate sources. Run `python3 -B scratch/codex/r36-wilson-blocks-2026-12-14/checkpoint.py --audit all` for the Track A source and dependency check. The pause check did not launch fresh project builds. Compiler objects, provider credentials, private cloud receipts and raw messages stay out of Git. See [the launch guide](../../../../tools/LAUNCH.md) before any later replay. The archived commands assume local prerequisites. In particular, rebuild the [purity doubling prerequisite](../../../../scratch/antigravity/coupled-purity-doubling-4d-lean-2026-12-08/candidate/YMCentre/IR/CoupledPurityDoubling4D.lean) before the spectral replay and use the current reservation procedure in place of historic lock arguments.
