# What happened to `r35-wilson-link-loss-2026-12-13` (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/seth/f/scratch/codex/r35-wilson-link-loss-2026-12-13/` at commit 5e595429b, from the scratch folders of Seth Wilson's Yang-Mills repository.

## Files

- `LossAudit.lean`: deleted as a probe (20 `example`s restating or instantiating the theorems here, 40 `#print axioms`). Run against the moved modules before deletion: no error; every axiom reported is among propext, Classical.choice, Quot.sound.
- `LossAxial.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossAxial`
- `LossBase.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossBase`
- `LossCombine.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossCombine`
- `LossDirection.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossDirection`
- `LossFrame.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossFrame`
- `LossGeometry.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossGeometry`
- `LossLink.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossLink`
- `LossNormalized.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossNormalized`
- `LossSigned.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossSigned`
- `LossWeyl.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossWeyl`
- `LossWilson.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossWilson`
- `README.md`: moved, unchanged
- `REVIEW.md`: moved, unchanged

## Repairs and modules outside this folder

- No repair in these files.
- `LossFrame` imports `YMCentre.Toy2D.NeutralMultiplicity`, which is not on disk. It was rebuilt at that path: `junctionTrace`,
  `centeredJunction` and their first and second Haar moments, the names listed in `LossAudit.lean`, with new proofs from
  `schur_junction_native`. It is not his file; the statements are read off their use in `LossFrame.lean`, so his wording can differ.
- `LossLink` uses `YMCentre.StrongCoupling.FourDStapleCollapse`, a rebuild by the Asterism port. Its main statement is the one
  `LossAudit.lean` quotes.

No proof is left as `sorry`, nothing is renamed, and apart from the lines above only the import lines changed.

The notes keep the links of his repository, so links to `../r35-…-2026-12-13/`, `../../../lean/src/`, `replay.sh`, `replay.txt` and
`SHA256SUMS` and to the deleted audit file do not resolve here; the sibling folders are `../R35…/` and `../AsterismR35Crossings/`.
