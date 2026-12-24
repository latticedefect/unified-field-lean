# Where these files came from

Source: Seth Wilson's Yang–Mills repository, `scratch/codex/asterism-r35-one-cycle-2026-12-13/`, rescued at `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/asterism-r35-one-cycle-2026-12-13/` (commit 5e595429b).
Every Lean file was moved with its import lines rewritten to the tree's module names. No declaration was removed or renamed, no
statement was changed, no proof is `sorry`, and no file was a copy of a module already in the tree or deleted as a probe.
The audit files contain only `example`s and `#print axioms`. They were kept, not deleted: each `example` restates a result
of the packet in full and is the check the README and REVIEW notes cite.

## Modules of his `src` that were not on disk

These packets import `YMIRBasin.ConcreteLinkIntegrate`, `YMIRBasin.ConcreteLinkBetaZero` and
`YMCentre.StrongCoupling.FourDStapleCollapse`. None of the three is in the `ym_branch` source, elsewhere in the repository or in its
git history. They were rebuilt under the same module names in `../YMIRBasin/` and `../YMCentre/StrongCoupling/`: the names and
statements are those the packets apply (`fourD_link_boltzmann_collapse` is quoted in full in his `LossAudit.lean`), the proofs are
new, and they are not his files. `YMCentre/StrongCoupling/SU2QuaternionLinear.lean` was brought from the `ym_branch` source with its
import lines rewritten.

## Notes

Moved unchanged, so their relative links still use his folder names, and the replay scripts, logs and JSON records they
mention were not among the rescued files: `BRIDGE.md`, `COEFFICIENT.md`, `ERASURES.md`, `EXTRA-REVIEW.md`, `JOINT.md`, `LOCAL.md`, `MOMENTS.md`, `PAIR-REVIEW.md`, `PAIR.md`, `PAIRAPP.md`, `PLAQUETTE.md`, `README.md`, `REVIEW.md`, `TAIL.md`, `WILSON.md`.

## Files

| source | now |
|---|---|
| `Audit.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Audit` |
| `ExtraAudit.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ExtraAudit` |
| `FaceErasures.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceErasures` |
| `FaceRemOff.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceRemOff` |
| `Gibbs.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Gibbs` |
| `GraphReadings.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphReadings` |
| `GraphSpectrum.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphSpectrum` |
| `LocalFace.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalFace` |
| `LocalOperator.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalOperator` |
| `LocalRemOff.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalRemOff` |
| `LocalTransfer.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalTransfer` |
| `LowBand.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LowBand` |
| `MainOff.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff` |
| `Moment.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Moment` |
| `OffBlock.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OffBlock` |
| `OneCycle.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle` |
| `PairApplication.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairApplication` |
| `PairAudit.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairAudit` |
| `PairEnergy.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairEnergy` |
| `PairNorm.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairNorm` |
| `PairReadings.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairReadings` |
| `PairScalar.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairScalar` |
| `PairScale.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairScale` |
| `PairTransfer.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairTransfer` |
| `PolyProjected.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyProjected` |
| `PolyWilson.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyWilson` |
| `ProjectedSpectrum.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedSpectrum` |
| `ProjectedWilson.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedWilson` |
| `SpectrumInput.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpectrumInput` |
| `SpinExpansion.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinExpansion` |
| `SpinMatrix.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinMatrix` |
| `SpinSupplier.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinSupplier` |
| `SpinTail.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinTail` |
| `SpinWeights.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinWeights` |
| `SpinWilson.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinWilson` |
| `UnitaryTail.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.UnitaryTail` |
| `WeightedTail.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WeightedTail` |
| `WilsonCharacters.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCharacters` |
| `WilsonCoefficient.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCoefficient` |
| `WilsonFace.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonFace` |
| `WilsonMainOff.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonMainOff` |
| `WilsonPlaquette.lean` | moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonPlaquette` |
| `BRIDGE.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/BRIDGE.md` |
| `COEFFICIENT.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/COEFFICIENT.md` |
| `ERASURES.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/ERASURES.md` |
| `EXTRA-REVIEW.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/EXTRA-REVIEW.md` |
| `JOINT.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/JOINT.md` |
| `LOCAL.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/LOCAL.md` |
| `MOMENTS.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/MOMENTS.md` |
| `PAIR-REVIEW.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/PAIR-REVIEW.md` |
| `PAIR.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/PAIR.md` |
| `PAIRAPP.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/PAIRAPP.md` |
| `PLAQUETTE.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/PLAQUETTE.md` |
| `README.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/README.md` |
| `REVIEW.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/REVIEW.md` |
| `TAIL.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/TAIL.md` |
| `WILSON.md` | moved to `Vendor/Whole/Dec18/SethWilsonNotes/Seth/AsterismR35OneCycle/WILSON.md` |
