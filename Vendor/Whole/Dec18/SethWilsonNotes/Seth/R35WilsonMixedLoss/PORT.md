# What happened to `r35-wilson-mixed-loss-2026-12-13` (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/r35-wilson-mixed-loss-2026-12-13/` at commit 5e595429b, from the scratch folders of Seth Wilson's Yang-Mills repository.

## Files

- `ContrastAudit.lean`: deleted as a probe (28 `example`s restating or instantiating the theorems here, 41 `#print axioms`). Run against the moved modules before deletion: no error; every axiom reported is among propext, Classical.choice, Quot.sound.
- `ContrastBalance.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastBalance`
- `ContrastBridge.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastBridge`
- `ContrastDeficit.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastDeficit`
- `ContrastFresh.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastFresh`
- `ContrastHarmonic.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastHarmonic`
- `ContrastKernel.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastKernel`
- `ContrastPaid.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastPaid`
- `ContrastSite.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastSite`
- `ContrastWitness.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastWitness`
- `README.md`: moved, unchanged
- `REVIEW.md`: moved, unchanged

## Repairs

- `set_option maxSynthPendingDepth 3` after the imports (his lakefile sets it for every module, this library does not): `ContrastDeficit`, `ContrastWitness`.

No proof is left as `sorry`, nothing is renamed, and apart from the lines above only the import lines changed.

The notes keep the links of his repository, so links to `../r35-…-2026-12-13/`, `../../../lean/src/`, `replay.sh`, `replay.txt` and
`SHA256SUMS` and to the deleted audit file do not resolve here; the sibling folders are `../R35…/` and `../AsterismR35Crossings/`.
