# Where these files came from

Source: Seth Wilson's Yang–Mills repository, `scratch/codex/asterism-r35-a34-2026-12-13/`, rescued at `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/asterism-r35-a34-2026-12-13/` (commit 5e595429b).
Every Lean file was moved with its import lines rewritten to the tree's module names. No declaration was removed or renamed, no
statement was changed, no proof is `sorry`, and no file was a copy of a module already in the tree or deleted as a probe.
The audit files contain only `example`s and `#print axioms`. They were kept, not deleted: each `example` restates a result
of the packet in full and is the check the README and REVIEW notes cite.

## Repairs

`set_option maxSynthPendingDepth 3`, which his lakefile sets for every module and this library does not, was added to:
`A34Audit.lean`, `KernelContinuous.lean`, `KernelSplit.lean`, `TriangleEndpoint.lean`, `TriangleTransfer.lean`. Nothing else in them changed.

## Modules of his `src` that were not on disk

These packets import `YMIRBasin.ConcreteLinkIntegrate`, `YMIRBasin.ConcreteLinkBetaZero` and
`YMCentre.StrongCoupling.FourDStapleCollapse`. None of the three is in the `ym_branch` source, elsewhere in the repository or in its
git history. They were rebuilt under the same module names in `../YMIRBasin/` and `../YMCentre/StrongCoupling/`: the names and
statements are those the packets apply (`fourD_link_boltzmann_collapse` is quoted in full in his `LossAudit.lean`), the proofs are
new, and they are not his files. `YMCentre/StrongCoupling/SU2QuaternionLinear.lean` was brought from the `ym_branch` source with its
import lines rewritten.

## Notes

Moved unchanged, so their relative links still use his folder names, and the replay scripts, logs and JSON records they
mention were not among the rescued files: `GRAPH.md`, `OPERATOR.md`, `README.md`, `REVIEW.md`, `SPECTRUM.md`.

## Files

| source | now |
|---|---|
| `A34Audit.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.A34Audit` |
| `HaarPythagoras.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.HaarPythagoras` |
| `KernelAction.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelAction` |
| `KernelBlocks.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelBlocks` |
| `KernelContinuous.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelContinuous` |
| `KernelResidual.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelResidual` |
| `KernelSpace.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSpace` |
| `KernelSplit.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSplit` |
| `PolyGraph.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.PolyGraph` |
| `TriangleBessel.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBessel` |
| `TriangleBlocks.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBlocks` |
| `TriangleBound.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBound` |
| `TriangleBridge.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBridge` |
| `TriangleCharacter.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCharacter` |
| `TriangleContraction.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleContraction` |
| `TriangleCorner.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCorner` |
| `TriangleCornerInput.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCornerInput` |
| `TriangleDivergence.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDivergence` |
| `TriangleDual.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDual` |
| `TriangleDualBound.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDualBound` |
| `TriangleEndpoint.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleEndpoint` |
| `TriangleEnergy.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleEnergy` |
| `TriangleFourth.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFourth` |
| `TriangleFubini.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFubini` |
| `TriangleGram.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGram` |
| `TriangleGramCS.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGramCS` |
| `TriangleGraph.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGraph` |
| `TriangleKernel.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleKernel` |
| `TriangleLift.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleLift` |
| `TriangleLow.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleLow` |
| `TriangleOffBound.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOffBound` |
| `TriangleOperator.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOperator` |
| `TriangleProjection.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleProjection` |
| `TrianglePythagoras.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TrianglePythagoras` |
| `TriangleReproduce.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleReproduce` |
| `TriangleResidual.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleResidual` |
| `TriangleRoot.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleRoot` |
| `TriangleScalarCS.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleScalarCS` |
| `TriangleSchur.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSchur` |
| `TriangleSeries.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSeries` |
| `TriangleSpectrum.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSpectrum` |
| `TriangleSum.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSum` |
| `TriangleTransfer.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleTransfer` |
| `TriangleVacuum.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleVacuum` |
| `TriangleVariance.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleVariance` |
| `GRAPH.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35A34/GRAPH.md` |
| `OPERATOR.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35A34/OPERATOR.md` |
| `README.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35A34/README.md` |
| `REVIEW.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35A34/REVIEW.md` |
| `SPECTRUM.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35A34/SPECTRUM.md` |
