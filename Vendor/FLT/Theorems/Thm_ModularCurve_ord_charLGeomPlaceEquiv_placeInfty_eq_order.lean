import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import Vendor.P2M.Definitions.Def_AlgebraicCurve_RatFuncPlaceInfty
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_ord_charLGeomPlaceEquiv_placeInfty_eq_order
-- PORT: removed instNontrivialSubtypeUnitsWithZeroMultip…: in Vendor/P2M's copy of Def_AlgebraicCurve_RatFuncPlaceInfty this fact is the theorem nontrivial_valueGroup_inftyValuation, not an instance (and: PORT: anonymous instance names follow the module root (Definitions -> Vendor))
attribute [-simp] AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none

open AlgebraicCurve ModularCurve
theorem ModularCurve.ord_charLGeomPlaceEquiv_placeInfty_eq_order (k : Type*) [Field k] [DecidableEq (RatFunc k)]
    (g : ↥(modularFunctionFieldC k 1)) :
    (charLGeomPlaceEquiv k (AlgebraicCurve.RationalFunctionField.placeInfty k)).ord g
      = (g : LaurentSeries k).order := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_ord_charLGeomPlaceEquiv_placeInfty_eq_order.solution
