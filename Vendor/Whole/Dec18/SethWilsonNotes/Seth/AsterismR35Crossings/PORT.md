# Where these files came from

Source: Seth Wilson's Yang–Mills repository, `scratch/codex/asterism-r35-crossings-2026-12-13/`, rescued at `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/asterism-r35-crossings-2026-12-13/` (commit 5e595429b).
Every Lean file was moved with its import lines rewritten to the tree's module names. No declaration was removed or renamed, no
statement was changed, no proof is `sorry`, and no file was a copy of a module already in the tree or deleted as a probe.
The audit files contain only `example`s and `#print axioms`. They were kept, not deleted: each `example` restates a result
of the packet in full and is the check the README and REVIEW notes cite.

## Repairs

`set_option maxSynthPendingDepth 3`, which his lakefile sets for every module and this library does not, was added to:
`CrossSpecialize.lean`. Nothing else in them changed.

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
| `CrossAbsolute.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAbsolute` |
| `CrossAction.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAction` |
| `CrossAudit.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAudit` |
| `CrossCoarse.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCoarse` |
| `CrossContraction.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossContraction` |
| `CrossCubic.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCubic` |
| `CrossDispatch.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossDispatch` |
| `CrossDraw.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossDraw` |
| `CrossEdgeControl.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEdgeControl` |
| `CrossEnvelope.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEnvelope` |
| `CrossExpansion.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossExpansion` |
| `CrossFactor.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor` |
| `CrossFinal.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFinal` |
| `CrossFive.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFive` |
| `CrossHaar.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossHaar` |
| `CrossJoint.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJoint` |
| `CrossJointTransfer.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJointTransfer` |
| `CrossLabels.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLabels` |
| `CrossLeaf.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeaf` |
| `CrossLeafBound.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeafBound` |
| `CrossMeans.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossMeans` |
| `CrossPath.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPath` |
| `CrossPathWilson.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPathWilson` |
| `CrossPlacement.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPlacement` |
| `CrossPowers.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPowers` |
| `CrossProbe.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProbe` |
| `CrossProfile.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile` |
| `CrossQuartic.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossQuartic` |
| `CrossRecombine.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossRecombine` |
| `CrossReunite.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossReunite` |
| `CrossRoot.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossRoot` |
| `CrossSharp.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSharp` |
| `CrossSharpProfile.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSharpProfile` |
| `CrossSigns.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSigns` |
| `CrossSpecialize.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSpecialize` |
| `CrossThreshold.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold` |
| `CrossTriangleBound.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleBound` |
| `CrossTriangleSum.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleSum` |
| `CrossTriples.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriples` |
| `CrossWilson.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossWilson` |
| `CrossZero.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossZero` |
| `GRAPH.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35Crossings/GRAPH.md` |
| `OPERATOR.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35Crossings/OPERATOR.md` |
| `README.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35Crossings/README.md` |
| `REVIEW.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35Crossings/REVIEW.md` |
| `SPECTRUM.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35Crossings/SPECTRUM.md` |
