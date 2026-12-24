import Vendor.FLT.Definitions.Def_ModularCurve_CoeffSemilinearAut
import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import Vendor.FLT.Theorems.Thm_ModularCurve_smul_charLGeomPlaceOfPoint_of_smul_jqModC
import P2M.Util
namespace P2MW.S_ModularCurve_arithFrobC_smul_charLGeomPlaceOfPoint
-- PORT: removed instNontrivialSubtypeUnitsWithZeroMultip…: in Vendor/P2M's copy of Def_AlgebraicCurve_RatFuncPlaceInfty this fact is the theorem nontrivial_valueGroup_inftyValuation, not an instance (and: PORT: anonymous instance names follow the module root (Definitions -> Vendor))
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open AlgebraicCurve ModularCurve

theorem solution
    (q : ℕ) {K : Type*} [Field K] [Fact q.Prime] [CharP K q] [PerfectField K] (a : K) :
    ModularCurve.arithFrobC q K 1 • ModularCurve.charLGeomPlaceOfPoint K a
      = ModularCurve.charLGeomPlaceOfPoint K (a ^ q) :=

  ModularCurve.smul_charLGeomPlaceOfPoint_of_smul_jqModC (ModularCurve.arithFrobC q K 1)
    (ModularCurve.arithFrobC_smul_jq q K 1) a
