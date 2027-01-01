import Vendor.Whole.Dec31.DeepLine.DeepEquiv
import Vendor.Whole.Dec31.DeepLine.AlmostDeep
import Vendor.Whole.Dec31.DeepLine.Moments
import Vendor.Whole.Dec31.DeepLine.CharJoin

/-!
# DeepLine: the axioms of the November chain's headline theorems

The chain rests on the truncated explicit formula with the contour at `Re s = ¼` (`RH.DeepLine.explicitFormulaQuarter`,
`DeepLine.Quarter`), GRH (`RH.DeepLine.grhChi`) and the zero counts (`DeepLine.Zeros`). The headline theorems below take no
hypothesis beyond the characters'.
-/

set_option autoImplicit false

#print axioms RH.DeepLine.ExplicitPull.psi_bound
#print axioms RH.DeepLine.SmoothedPsi.avgPsi_bound
#print axioms RH.DeepLine.SmoothedPsi.avgPsi_littleO_primitive
#print axioms RH.DeepLine.EulerLog.avgEulerLog_tendsto_primitive
#print axioms RH.DeepLine.TwistedPsi.avgPsiT_littleO_primitive
#print axioms RH.DeepLine.DeepEquiv.sharpEuler_iff_psiLittleO_primitive
#print axioms RH.DeepLine.DeepEquiv.deepRH_iff
#print axioms RH.DeepLine.AlmostDeep.deepRH_almost_every_primitive
#print axioms RH.DeepLine.perron_sharp
#print axioms RH.DeepLine.explicitFormulaQuarter
#print axioms RH.DeepLine.recip_bound
#print axioms RH.DeepLine.zeroCount_holds
#print axioms RH.DeepLine.Moments.slow_variation
#print axioms RH.DeepLine.Moments.moment_one_le
#print axioms RH.DeepLine.Moments.psiLittleO_of_subGaussian
#print axioms RH.DeepLine.Moments.deepRH_of_subGaussian
#print axioms RH.DeepLine.CharJoin.tail_tendsto
#print axioms RH.DeepLine.CharJoin.offZeros_iff
#print axioms RH.DeepLine.CharJoin.deepRHChar_iff
#print axioms RH.DeepLine.CharJoin.deepRHChar_of_subGaussian
#print axioms RH.DeepLine.CharJoin.deepRHPrimitive_iff
