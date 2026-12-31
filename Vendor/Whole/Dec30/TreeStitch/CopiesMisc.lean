import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec14.HeckeGauge.HeckeGauge
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Basic
import Vendor.Whole.Dec22.YangMillsTheta.SU3Torus
import Vendor.Whole.Dec24.D16Rung.Neighbours
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeDomain
import Vendor.Whole.Dec24.PrimeLayer.SatoTate
import Vendor.Whole.Dec25.CircleBox.SpaceWeight
import Vendor.Whole.Dec25.FixedBox.FlatVolume
import Vendor.Whole.Dec25.MagneticPath.SplitStep
import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.SpinCharacters.WeylCriterion
import Vendor.Whole.Dec25.ToricCode.FluxSwap
import Vendor.Whole.Dec25.WeakCoupling.BondMove
import Vendor.Whole.Dec25.WeakCoupling.MovedSlice
import Vendor.Whole.Dec26.ScratchAlpha.EdgeOfLight
import Vendor.Whole.Dec27.ColourClimb.TurnSwap
import Vendor.Whole.Dec27.DefectClimb.AxisField
import Vendor.Whole.Dec29.FractalFabric.Clog
import Vendor.Whole.Dec29.TwistedTorus.Field

/-!
# CopiesMisc: one definition written in two or three folders

Tom, 2026-12-30: "we have like 2-3 things of math that are the same thing". Gauge, gravity and shtuka definitions written twice: the plane list of Seth's twists and ScratchAlpha; the Haar measures of WeakCoupling, FixedBox and TwistedTorus; the cube root of unity of HeckeGauge and the SU(3) torus; the `ℤ → ℚ` cast of AbsoluteShtuka and D16Rung; the coupled points of GravityLaw and CircleBox; the slab cuts of MagneticPath and SpectralWeight; the Sato–Tate span of PrimeLayer and SpinCharacters; the integrality conditions of GlobalShtuka and HurwitzShtuka; the seam step of ToricCode and ColourClimb; the axis length of DefectClimb and the clog's. Each `copy_k : @A = @B := rfl` is checked by the kernel, so a theorem about one is a theorem about the other.
-/

namespace RH.TreeStitch.CopiesMisc

/-- `YMCentre.Twist.ends` and `RH.JitterbugPhase.plane` are one definition. -/
theorem copy_4 : @YMCentre.Twist.ends = @RH.JitterbugPhase.plane := rfl
/-- `RH.ToricCode.seamStep` and `RH.ColourClimb.seamStep` are one definition. -/
theorem copy_5 : @RH.ToricCode.seamStep = @RH.ColourClimb.seamStep := rfl
/-- `RH.AxisField.vv` and `RH.Clog.len` are one definition. -/
theorem copy_6 : @RH.AxisField.vv = @RH.Clog.len := rfl
/-- `RH.WeakCoupling.siteM` and `RH.TwistedTorus.siteHaar` are one definition. -/
theorem copy_7 : @RH.WeakCoupling.siteM = @RH.TwistedTorus.siteHaar := rfl
/-- `RH.HeckeGauge.centreSU3` and `RH.SU3Torus.ω` are one definition. -/
theorem copy_8 : @RH.HeckeGauge.centreSU3 = @RH.SU3Torus.ω := rfl
/-- `RH.AbsoluteShtuka.castVec` and `RH.D16Rung.toQ` are one definition. -/
theorem copy_9 : @RH.AbsoluteShtuka.castVec = @RH.D16Rung.toQ := rfl
/-- `RH.FixedBox.cfg` and `RH.WeakCoupling.linkM` are one definition. -/
theorem copy_10 : @RH.FixedBox.cfg = @RH.WeakCoupling.linkM := rfl
/-- `RH.GravityLaw.Root.coupC` and `RH.GravityLaw.CircleBox.potC` are one definition. -/
theorem copy_11 : @RH.GravityLaw.Root.coupC = @RH.GravityLaw.CircleBox.potC := rfl
/-- `RH.MagneticPath.cutL` and `RH.SpectralWeight.cut` are one definition. -/
theorem copy_12 : @RH.MagneticPath.cutL = @RH.SpectralWeight.cut := rfl
/-- `RH.PrimeLayer.stSpan` and `RH.SpinCharacters.spanChars` are one definition. -/
theorem copy_13 : @RH.PrimeLayer.stSpan = @RH.SpinCharacters.spanChars := rfl
/-- `RH.GlobalShtuka.IntCoords` and `RH.HurwitzShtuka.IntCoords` are one definition. -/
theorem copy_14 : @RH.GlobalShtuka.IntCoords = @RH.HurwitzShtuka.IntCoords := rfl
/-- `RH.GlobalShtuka.TwoSpans` and `RH.HurwitzShtuka.TwoSpans` are one definition. -/
theorem copy_15 : @RH.GlobalShtuka.TwoSpans = @RH.HurwitzShtuka.TwoSpans := rfl

end RH.TreeStitch.CopiesMisc

