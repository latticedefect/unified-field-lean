# Check of the SethAsterism group (2026-12-24)

Covers AsterismR35A34, AsterismR35OneCycle, AsterismR35Crossings, AsterismR35Concavity and AsterismR35Discriminant.

- Source: the five `asterism-r35-*` folders are gone from `intake/raw/scratch_rescue_2026-12-24`.
- Contents: all 164 originals (136 Lean, 28 notes) at commit 5e595429b were compared in full with the files here. Every one is
  present at the same relative path. The 28 notes are identical. 130 Lean files differ only in import lines; six also have
  `set_option maxSynthPendingDepth 3` and its PORT comment. No declaration is missing or changed, and no `sorry`.
- Build: the six modules that no other module of the group imports (A34Audit, PairAudit, ExtraAudit, Audit, CrossAudit,
  R35Discriminant) import the other 130 between them. All six built after the last edits to the YMIRBasin files.
- Axioms printed by the audits: propext, Classical.choice, Quot.sound only.

## To correct

- The PORT.md files of A34, OneCycle and Crossings say `YMIRBasin/ConcreteLinkIntegrate` and `ConcreteLinkBetaZero` were rebuilt
  here with new proofs. Both files were replaced later the same day; the header in `ConcreteLinkIntegrate` now says it is his
  snapshot of 2026-11-23 plus two statements proved here. `FourDStapleCollapse` is still the rebuilt one.
- `Vendor.lean` does not import these modules yet.
