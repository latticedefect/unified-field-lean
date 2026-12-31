import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTProducts
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.ShiftedLogConvex
import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec23.RotorLeeYang.SU2Rotor
import Vendor.Whole.Dec23.TransferOperator.SlabWeight
import Vendor.Whole.Dec24.GravityLaw.Root
import Vendor.Whole.Dec24.HeckeCoupling.MatchedGap
import Vendor.Whole.Dec24.OSFields.WilsonSymmetry
import Vendor.Whole.Dec25.CircleBox.Shared
import Vendor.Whole.Dec25.FixedBox.SmallBall
import Vendor.Whole.Dec26.GeneratorSquare.Walls
import Vendor.Whole.Dec30.FiveProved.RootIFlow

/-!
# SameGauge: one theorem proved in two or three folders

the gap from a small box twice, once on the gauge side (`RH.OneBox.uniformGap_of_smallBox`) and once on the gravity side (`RH.GravityLaw.CircleBox.ym_uniformGap`); the shift invariance of the lattice's Haar measure, action and expectation three times (Seth's `R35`, `YMCentre.Reflection`, `RH.OSFields`); the plaquette of SU(2) three times.

Each `same_statement` checks by `rfl` that the two theorems state the same thing, hypotheses and conclusion.
-/

namespace RH.TreeStitch.SameGauge

same_statement R35.Block.Reflected.measurePreserving_configShift YMCentre.Reflection.measurePreserving_configShift as same_1
same_statement R35.Block.Reflected.measurePreserving_configShift RH.OSFields.measurePreserving_configShift as same_2
same_statement R35.Block.Reflected.wilsonAction_configShift YMCentre.Reflection.wilsonAction_configShift as same_3
same_statement R35.Block.Reflected.wilsonAction_configShift RH.OSFields.wilsonAction_configShift as same_4
same_statement R35.Block.Reflected.wilsonExpectation_configShift YMCentre.Reflection.wilsonExpectation_configShift as same_5
same_statement R35.Block.Reflected.wilsonExpectation_configShift RH.OSFields.wilsonExpectation_configShift as same_6
same_statement RH.RotorLeeYang.plaq_eq RH.HeckeCoupling.plaq_two as same_7
same_statement RH.RotorLeeYang.plaq_eq RH.FixedBox.plaq_two as same_8
same_statement RH.OneBox.plaq_le_two RH.TransferOperator.plaq_le_two as same_11
same_statement RH.OneBox.uniformGap_of_smallBox RH.GravityLaw.CircleBox.ym_uniformGap as same_12

end RH.TreeStitch.SameGauge


-- Root I's `RH.GravityLaw.Root.root`, `RootI_quantised` and `RH.FiveProved.rootI_flow` print the same statement but are not the same term (not `rfl`); left out.
