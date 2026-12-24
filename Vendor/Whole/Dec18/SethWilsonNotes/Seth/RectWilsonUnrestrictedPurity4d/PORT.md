# What happened to the rescued files (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/` at commit 5e595429b; packet `seth/f/scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/`.
Modules are `Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.<File>`; namespaces are unchanged (`YMCentre.Unrestricted`).

Moved from `candidate/YMCentre/Unrestricted/`, only the import lines rewritten:
- `FeatureCyclicIntegrals.lean`: moved to `.FeatureCyclicIntegrals`
- `FeatureKernelOp.lean`: moved to `.FeatureKernelOp`
- `FeatureMercer.lean`: moved to `.FeatureMercer`
- `FeatureSliceCov.lean`: moved to `.FeatureSliceCov`
- `FeatureSpectralTrace.lean`: moved to `.FeatureSpectralTrace`
- `MidSliceHellinger.lean`: moved to `.MidSliceHellinger`
- `MidSlicePurity4D.lean`: moved to `.MidSlicePurity4D`
- `SU2HadamardFeatures.lean`: moved to `.SU2HadamardFeatures`
- `UnrestrictedRectWilson.lean`: moved to `.UnrestrictedRectWilson`
- `UnrestrictedRectWilsonBase.lean`: moved to `.UnrestrictedRectWilsonBase`
- `WeakCouplingNegControls.lean`: moved to `.WeakCouplingNegControls`
- `WeakCouplingSeamAndPosControl.lean`: moved to `.WeakCouplingSeamAndPosControl`
- `WilsonUnrestrictedCapstone4D.lean`: moved to `.WilsonUnrestrictedCapstone4D`
- `README.md`, `REVIEW.md`, `ADDENDUM_DEC13_SEPARATION.md`: moved here.
- `audit/AuditUnrestrictedPurity4D.lean`: deleted as a probe (`#print axioms` and `example`s). Run once against the moved modules before this was written: 129 names reported, each within propext, Classical.choice, Quot.sound; the examples check.
- `chk/src/YMCentre/Unrestricted/*.lean` (13 files): deleted, byte-identical to the packet's.
- `chk/src/Ax.lean`: deleted as a probe (`#print axioms` only).

Repairs: none. Proofs left as sorry: none. Renamings: none.
