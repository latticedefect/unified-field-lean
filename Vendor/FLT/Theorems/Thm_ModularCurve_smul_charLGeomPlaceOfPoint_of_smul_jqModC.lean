import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import Vendor.FLT.Definitions.Def_AlgebraicCurve_BaseChangeGalois
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_smul_charLGeomPlaceOfPoint_of_smul_jqModC
-- PORT: removed instNontrivialSubtypeUnitsWithZeroMultip…: in Vendor/P2M's copy of Def_AlgebraicCurve_RatFuncPlaceInfty this fact is the theorem nontrivial_valueGroup_inftyValuation, not an instance (and: PORT: anonymous instance names follow the module root (Definitions -> Vendor))
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open AlgebraicCurve ModularCurve
theorem ModularCurve.smul_charLGeomPlaceOfPoint_of_smul_jqModC {K : Type*} [Field K]
    (g : SemilinearAut K (modularFunctionFieldC K 1))
    (hg : g • (⟨jqModC K, jqModC_mem K 1⟩ : modularFunctionFieldC K 1)
      = ⟨jqModC K, jqModC_mem K 1⟩) (a : K) :
    g • charLGeomPlaceOfPoint K a = charLGeomPlaceOfPoint K (SemilinearAut.baseAut g a) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_smul_charLGeomPlaceOfPoint_of_smul_jqModC.solution
