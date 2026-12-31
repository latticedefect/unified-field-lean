import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge
import Vendor.Whole.Dec13.PhaseIndependence.PhaseJoins
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Vendor.Whole.Dec14.PrimonAverage.PrimonAverage
import Vendor.Whole.Dec14.ShellDoor.ShellDoor
import Vendor.Whole.Dec14.VertexWalks.VertexWalks
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Dec16.WilsonHecke.WilsonHecke
import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops
import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessRungs
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit
import Vendor.Whole.Dec23.DeuringBridge.HasseForms
import Vendor.Whole.Dec23.QueensKerr.CellRotations
import Vendor.Whole.Dec24.D16Rung.KneserCount
import Vendor.Whole.Dec24.GolayTheta.LeechForm
import Vendor.Whole.Dec24.InversionPath.Degree25
import Vendor.Whole.Dec24.NiemeierClasses.GolayCode
import Vendor.Whole.Dec24.PlaneJoins.CascadeCounts
import Vendor.Whole.Dec24.PrimeLayer.SatoTate
import Vendor.Whole.Dec24.RungCount.RungCount
import Vendor.Whole.Dec25.PositiveGeometry.AssociahedronHecke
import Vendor.Whole.Dec25.SpinCharacters.WeylCriterion
import Vendor.Whole.Dec26.JitterbugPhase.LightPlace
import Vendor.Whole.Dec27.PastExtremal.Serre
import Vendor.Whole.Dec29.SupersingularQ.Hasse
import Vendor.Whole.Dec30.OneRule.FifthTurn
import Vendor.Whole.Dec30.OpenEnd.SerreExchange
import Vendor.Whole.Dec30.OpenEnd.ShellJoins
import Vendor.Whole.Dec30.TwinLink.PentagramTurn
import Vendor.Whole.Dec30.TwinLink.SpinFrames
import Vendor.Whole.Nov18.H4Fold.H4Fold
import Vendor.Whole.Nov18.JitterbugStates
import Vendor.Whole.Nov21.GeometricClock.GeometricClock

/-!
# SameNumber: one theorem proved in two or three folders


Each `same_statement` checks by `rfl` that the two theorems state the same thing, hypotheses and conclusion.
-/

namespace RH.TreeStitch.SameNumber

same_statement RH.InversionPath.inv_goldenRatio_eq RH.OneRule.inv_phi as same_1
same_statement RH.InversionPath.inv_goldenRatio_eq RH.TwinLink.inv_phi as same_2
same_statement RH.InversionPath.inv_goldenRatio_eq RH.Connect.H4Fold.inv_gold_eq as same_3
same_statement RH.InversionPath.inv_goldenRatio_eq RH.JitterbugStates.inv_gold_eq as same_4
same_statement RH.ClassGaugeBridge.continuous_su2Char RH.PrimeLayer.continuous_su2Char as same_5
same_statement RH.ClassGaugeBridge.continuous_su2Char RH.PositiveGeometry.continuous_char as same_6
same_statement RH.ClassGaugeBridge.continuous_su2Char RH.SpinCharacters.continuous_su2Char' as same_7
same_statement RH.PrimonAverage.continuous_plancherel RH.PastExtremal.plancherel_continuous as same_8
same_statement RH.PrimonAverage.continuous_plancherel RH.OpenEnd.SerreExchange.plancherel_cont as same_9
same_statement RH.PrimonAverage.plancherel_nonneg RH.PastExtremal.plancherel_nonneg as same_10
same_statement RH.PrimonAverage.plancherel_nonneg RH.OpenEnd.SerreExchange.plancherel_nonneg as same_11
same_statement RH.WilsonHecke.rapidity_pos RH.YangMillsTheta.rapidity_pos' as same_14
same_statement RH.WilsonHecke.rapidity_pos RH.JitterbugPhase.rap_pos as same_15
same_statement RH.BoostRotation.vacuum_eq RH.BrandtLoops.two_sqrt_mul_cosh as same_16
same_statement RH.PhaseIndependence.no_single_frobenius_of_no_finite RH.GeometricClock.no_single_frobenius as same_17
same_statement RH.ShtukaFamily.exists_zeta5040 RH.ShellDoor.exists_zeta as same_18
same_statement RH.AlphaDigits.BR_pow RH.VertexWalks.BR_pow as same_19
same_statement RH.CodeLadder.dot_self_sub_wt RH.PlaneJoins.four_dvd_dot_sub_wt as same_20
same_statement RH.CodeLadder.wt_le_dot_self RH.RootlessRungs.wt_le_dot as same_21
same_statement RH.HeckeAngleLaw.continuous_haar RH.PrimeLayer.continuous_haar as same_23
same_statement RH.HeckeAngleLaw.su2Char_add_two_sub RH.OpenEnd.ShellJoins.char_diff as same_24
same_statement RH.LeechLattice.leechVec_injective RH.GolayTheta.leechVec_injective as same_25
same_statement RH.LeechLattice.weight_eq_wt RH.NiemeierClasses.weight_eq_wt as same_26
same_statement RH.QueensKerr.cos_pi_div_five' RH.TwinLink.cos_pi_div_five_gold as same_29

end RH.TreeStitch.SameNumber

