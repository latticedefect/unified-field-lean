# What happened to the rescued files (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/` at commit 5e595429b; packet `seth/f/scratch/claude/r35-p1-conditional-mean-lean-2026-12-13/`.
Modules are `Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35P1ConditionalMean.<File>`; the namespace is unchanged (`R35.P1`).

- `CondMean.lean`: moved to `.CondMean`; imports `../R35CenteredWilson/CenterSigned`.
- `CondMeanFloor.lean`: moved to `.CondMeanFloor`; also imports `../R35VisibleWilson/VisibleList`.
- `CondMeanMarkov.lean`: moved to `.CondMeanMarkov`.
- `README.md`: moved here.
- `CondMeanAudit.lean`: deleted as a probe (`#print axioms` only). Run once against the moved modules.

Repairs: none (only the import lines are rewritten). Proofs left as sorry: none. Renamings: none.
