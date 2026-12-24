# What happened to the rescued files (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/` at commit 5e595429b; packet `seth/f/scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/`.
Modules are `Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.<File>`; namespaces are unchanged (`YMCentre.Spectral`).

Moved from `candidate/YMCentre/Spectral/`, only the import lines rewritten unless a repair is listed below:
- `CompactIntegralKernel.lean`: moved to `.CompactIntegralKernel`
- `CompactPSDTrace.lean`: moved to `.CompactPSDTrace`
- `CyclicSliceIntegrals.lean`: moved to `.CyclicSliceIntegrals`
- `KernelMercer.lean`: moved to `.KernelMercer`
- `PeriodicArcsCore.lean`: moved to `.PeriodicArcsCore`
- `PeriodicSliceBridge.lean`: moved to `.PeriodicSliceBridge`
- `RectangularWilsonBase.lean`: moved to `.RectangularWilsonBase`
- `SU2ConvSqrt.lean`: moved to `.SU2ConvSqrt`
- `WilsonPeriodicCov4D.lean`: moved to `.WilsonPeriodicCov4D`
- `WilsonSpectralCapstone4D.lean`: moved to `.WilsonSpectralCapstone4D`
- `README.md`, `REVIEW.md`: moved here.
- `audit/AuditRectWilsonSpectral.lean`: deleted as a probe (`#print axioms` and `example`s). Run once against the moved modules before this was written: 117 names reported, each within propext, Classical.choice, Quot.sound; the examples check.
- `chk/src/YMCentre/Spectral/{CompactIntegralKernel,PeriodicArcsCore}.lean`: deleted, byte-identical to the packet's.

Repairs: `PeriodicArcsCore` has `set_option maxHeartbeats 4000000`, the value the source project's lakefile sets for all its files (`periodic_cov_mixed_le` passes the default 200000).
Proofs left as sorry: none. Renamings: none.
