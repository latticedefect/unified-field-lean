# What happened to `r35-visible-wilson-2026-12-13` (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/r35-visible-wilson-2026-12-13/` at commit 5e595429b, from the scratch folders of Seth Wilson's Yang-Mills repository.

## Files

- `README.md`: moved, unchanged
- `REVIEW.md`: moved, unchanged
- `VisibleAudit.lean`: deleted as a probe (25 `example`s restating or instantiating the theorems here, 34 `#print axioms`). Run against the moved modules before deletion: no error; every axiom reported is among propext, Classical.choice, Quot.sound.
- `VisibleBalance.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleBalance`
- `VisibleCut.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleCut`
- `VisibleList.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleList`
- `VisibleRepeat.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleRepeat`
- `VisibleRow.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleRow`
- `VisibleScale.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleScale`

## Repairs

- `set_option maxSynthPendingDepth 3` after the imports (his lakefile sets it for every module, this library does not): `VisibleRow`, `VisibleScale`.

No proof is left as `sorry`, nothing is renamed, and apart from the lines above only the import lines changed.

The notes keep the links of his repository, so links to `../r35-…-2026-12-13/`, `../../../lean/src/`, `replay.sh`, `replay.txt` and
`SHA256SUMS` and to the deleted audit file do not resolve here; the sibling folders are `../R35…/` and `../AsterismR35Crossings/`.
