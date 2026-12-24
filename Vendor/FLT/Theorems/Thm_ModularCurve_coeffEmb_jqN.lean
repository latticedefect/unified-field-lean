import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_LaurentCoeff
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_coeffEmb_jqN

open ModularCurve
theorem ModularCurve.coeffEmb_jqN (L : Type*) [Field L] [Algebra ℚ L] (N : ℕ) [NeZero N] :
    coeffEmb L (jqN N) = jqNModC L N := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_coeffEmb_jqN.solution
