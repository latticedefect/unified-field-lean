import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_eq_charLGeomPlaceOfPoint_of_ord_pos
-- PORT: removed instNontrivialSubtypeUnitsWithZeroMultip…: in Vendor/P2M's copy of Def_AlgebraicCurve_RatFuncPlaceInfty this fact is the theorem nontrivial_valueGroup_inftyValuation, not an instance (and: PORT: anonymous instance names follow the module root (Definitions -> Vendor))
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open AlgebraicCurve ModularCurve
theorem ModularCurve.eq_charLGeomPlaceOfPoint_of_ord_pos
    {k : Type*} [Field k] {v : Place k ↥(modularFunctionFieldC k 1)} {c : k}
    (h : 0 < v.ord ((⟨jqModC k, jqModC_mem k 1⟩ : modularFunctionFieldC k 1)
      - algebraMap k (modularFunctionFieldC k 1) c)) :
    v = charLGeomPlaceOfPoint k c := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_eq_charLGeomPlaceOfPoint_of_ord_pos.solution
