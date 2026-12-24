# What happened to `r35-centered-wilson-2026-12-13` (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/r35-centered-wilson-2026-12-13/` at commit 5e595429b, from the scratch folders of Seth Wilson's Yang-Mills repository.

## Files

- `BRIDGE.md`: moved, unchanged
- `CENTER.md`: moved, unchanged
- `CenterAudit.lean`: deleted as a probe (33 `example`s restating or instantiating the theorems here, 219 `#print axioms`). Run against the moved modules before deletion: no error; every axiom reported is among propext, Classical.choice, Quot.sound.
- `CenterCap.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCap`
- `CenterCriterion.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCriterion`
- `CenterCycle.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCycle`
- `CenterDense.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterDense`
- `CenterFinite.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterFinite`
- `CenterLoss.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterLoss`
- `CenterOverlap.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterOverlap`
- `CenterPair.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterPair`
- `CenterProjection.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterProjection`
- `CenterRows.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterRows`
- `CenterScale.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterScale`
- `CenterSigned.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterSigned`
- `CenterVacuum.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterVacuum`
- `CutAffinity.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAffinity`
- `CutAnti.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAnti`
- `CutBase.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBase`
- `CutBoundary.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBoundary`
- `CutCollar.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCollar`
- `CutCovariance.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCovariance`
- `CutEstimate.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutEstimate`
- `CutExchange.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutExchange`
- `CutLag.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLag`
- `CutLayer.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLayer`
- `CutLocal.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLocal`
- `CutLoss.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLoss`
- `CutOdd.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutOdd`
- `CutOffsets.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutOffsets`
- `CutPlaquette.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutPlaquette`
- `CutProduct.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutProduct`
- `CutSign.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSign`
- `CutSlab.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSlab`
- `CutSupport.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSupport`
- `CutTriple.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutTriple`
- `CutVolume.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutVolume`
- `CutWeighted.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutWeighted`
- `PATCH.md`: moved, unchanged
- `README.md`: moved, unchanged
- `REVIEW.md`: moved, unchanged

## Repairs

- `set_option maxSynthPendingDepth 3` after the imports (his lakefile sets it for every module, this library does not): `CenterCriterion`, `CenterFinite`, `CenterOverlap`, `CenterRows`, `CenterScale`, `CenterSigned`, `CenterVacuum`, `CutPlaquette`.

No proof is left as `sorry`, nothing is renamed, and apart from the lines above only the import lines changed.

The notes keep the links of his repository, so links to `../r35-…-2026-12-13/`, `../../../lean/src/`, `replay.sh`, `replay.txt` and
`SHA256SUMS` and to the deleted audit file do not resolve here; the sibling folders are `../R35…/` and `../AsterismR35Crossings/`.
