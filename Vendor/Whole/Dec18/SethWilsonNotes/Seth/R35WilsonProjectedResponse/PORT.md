# What happened to `r35-wilson-projected-response-2026-12-13` (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/r35-wilson-projected-response-2026-12-13/` at commit 5e595429b, from the scratch folders of Seth Wilson's Yang-Mills repository.

## Files

- `CHECKPOINT.md`: moved, unchanged
- `CURVATURE.md`: moved, unchanged
- `NextAdjacent.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextAdjacent`
- `NextAudit.lean`: deleted as a probe (24 `example`s restating or instantiating the theorems here, 61 `#print axioms`). Run against the moved modules before deletion: no error; every axiom reported is among propext, Classical.choice, Quot.sound.
- `NextAverage.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextAverage`
- `NextCollar.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextCollar`
- `NextCompare.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextCompare`
- `NextGlobal.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextGlobal`
- `NextNeighbor.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextNeighbor`
- `NextPhysical.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextPhysical`
- `NextReflected.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextReflected`
- `NextReflection.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextReflection`
- `NextResponse.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextResponse`
- `NextSecant.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextSecant`
- `NextSplit.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextSplit`
- `NextTilt.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextTilt`
- `NextTotal.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextTotal`
- `NextWilson.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextWilson`
- `README.md`: moved, unchanged
- `REVIEW.md`: moved, unchanged

## Repairs and modules outside this folder

- `NextPhysical.lean` uses `wilsonAction_updateLink_split`, a lemma of his `FourDStapleCollapse.lean`. That file is not on disk and the
  rebuilt one does not have the lemma. It is stated and proved in the new module `YMCentre/StrongCoupling/FourDStapleSplit.lean`, with
  the statement read off its use here, and `NextPhysical.lean` has one more import line for it.

No proof is left as `sorry`, nothing is renamed, and apart from the lines above only the import lines changed.

The notes keep the links of his repository, so links to `../r35-…-2026-12-13/`, `../../../lean/src/`, `replay.sh`, `replay.txt` and
`SHA256SUMS` and to the deleted audit file do not resolve here; the sibling folders are `../R35…/` and `../AsterismR35Crossings/`.
