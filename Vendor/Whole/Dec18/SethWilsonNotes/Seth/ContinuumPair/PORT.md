# What happened to the rescued files (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/` at commit 5e595429b; packet `seth/f/scratch/claude/continuum-pair-lean-2026-12-14/`.

- `candidate/YMCentre/Continuum/PairStep.lean`: moved to `Vendor.Whole.Dec18.SethWilsonNotes.Seth.ContinuumPair.PairStep`, only the import lines rewritten. It imports `YMSpec.OSReconstruction`, `YMSpec.V3Content` and `YMCentre.Reflection.ShiftedLogConvex` of `../`.
- `README.md`: moved here.
- `candidate/AuditPairStep.lean`: deleted as a probe (`#print axioms` only). Run against the moved module before deletion was recorded: 12 names, each on propext, Classical.choice, Quot.sound.

Repairs: none. Proofs left as sorry: none. Renamings: none.
