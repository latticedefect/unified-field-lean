import Mathlib
import Vendor.FLT.Definitions.Def_Gamma0HeckeOperatorHom
import Vendor.FLT.Definitions.Def_ModularCurve_PeriodHomPair
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_periodHomPair_injective
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem ModularCurve.periodHomPair_injective (N : ℕ) [NeZero N] :
    Function.Injective (ModularCurve.periodHomPair N) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_periodHomPair_injective.solution
