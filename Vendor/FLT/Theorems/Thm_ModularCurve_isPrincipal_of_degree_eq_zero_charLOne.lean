import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import Vendor.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Pic0_forall_isPrincipal_of_ringEquiv
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_RationalFunctionField_isPrincipal_of_degree_eq_zero
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_isPrincipal_of_degree_eq_zero_charLOne
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicCurve ModularCurve
theorem ModularCurve.isPrincipal_of_degree_eq_zero_charLOne {k : Type*} [Field k] (D : Divisor k (modularFunctionFieldC k 1)) (hD : Divisor.degree D = 0) : D.IsPrincipal := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_isPrincipal_of_degree_eq_zero_charLOne.solution
