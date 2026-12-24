-- rh-lean intake 2026-11-17, changed from new-physics thesis_final @ 2a0272348 to compile at v4.33.1 / Mathlib 0df444a:
-- one import dropped (`YMClosure.BrandtAsAutomorphicForm`, needs FLT). Each change is marked `pin` at its line; the diff is intake/raw/thesis_final_2026-11-17/pin/YMClosure.diff.
/-
Copyright (c) 2026 Brandt-FCC-Kerr Framework.
Released under Apache 2.0 license.

Top-level import for the YM Banach closure project (chapter 15).
-/

import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.CMSZLatticeAtH167
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.BrandtAsCMSZBigraph
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.SpherePackingStubs
-- pin (rh-lean intake, 2026-11-17): `import YMClosure.BrandtAsAutomorphicForm` dropped (needs FLT).
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Theorem_YM1
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Theorem_YM2
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Theorem_YM3
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.ClayCorollary
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.CascadeAsProjectiveLimit
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.BCSK25SurfaceSumLink
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Cha21AreaLawComposition
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Viazovska_E8_Cascade_d8
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.CKMRV_Leech_Cascade_d24
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.CNS25_SigmaModel_FromBrandt
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangProof
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangFull
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangClose
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangAsano
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangNSpin
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.FourLevelPackage
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.IntegerMassGapPositivity
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.FoldUnfoldOperator
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.SpinCountsByDecide
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.StrongResolventContraction
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.HeckeOperatorsFromFLT
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.YangMillsAtLevel167
