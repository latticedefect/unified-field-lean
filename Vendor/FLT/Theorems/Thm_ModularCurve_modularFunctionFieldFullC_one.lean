import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_X0ModL
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_modularFunctionFieldFullC_one
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve
theorem ModularCurve.modularFunctionFieldFullC_one (K : Type*) [Field K] :
    modularFunctionFieldFullC K 1 = modularFunctionFieldC K 1 := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_modularFunctionFieldFullC_one.solution
