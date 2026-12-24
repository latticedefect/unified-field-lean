# What happened to `r35-wilson-ward-2026-12-13` (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/r35-wilson-ward-2026-12-13/` at commit 5e595429b, from the scratch folders of Seth Wilson's Yang-Mills repository.

## Files

- `README.md`: moved, unchanged
- `REVIEW.md`: moved, unchanged
- `WardAudit.lean`: deleted as a probe (26 `example`s restating or instantiating the theorems here, 55 `#print axioms`). Run against the moved modules before deletion: no error; every axiom reported is among propext, Classical.choice, Quot.sound.
- `WardBalance.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBalance`
- `WardBase.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBase`
- `WardCorrection.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardCorrection`
- `WardCross.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardCross`
- `WardFit.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardFit`
- `WardGram.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardGram`
- `WardIdentity.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardIdentity`
- `WardLocal.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardLocal`
- `WardResidual.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardResidual`
- `WardRow.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardRow`
- `WardScale.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardScale`
- `WardSeparated.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardSeparated`
- `WardWitness.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardWitness`

## Repairs

- `set_option maxSynthPendingDepth 3` after the imports (his lakefile sets it for every module, this library does not): `WardRow`, `WardScale`, `WardWitness`.

No proof is left as `sorry`, nothing is renamed, and apart from the lines above only the import lines changed.

The notes keep the links of his repository, so links to `../r35-…-2026-12-13/`, `../../../lean/src/`, `replay.sh`, `replay.txt` and
`SHA256SUMS` and to the deleted audit file do not resolve here; the sibling folders are `../R35…/` and `../AsterismR35Crossings/`.
