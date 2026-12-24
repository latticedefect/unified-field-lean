import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_PeriodHomPair
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_range_periodHomPair_le_parabolicHoms
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
theorem ModularCurve.range_periodHomPair_le_parabolicHoms (N : ℕ) [NeZero N] :
    LinearMap.range (ModularCurve.periodHomPair N)
      ≤ ModularCurve.Period.parabolicHoms ℂ (CongruenceSubgroup.Gamma0 N) ℂ := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_range_periodHomPair_le_parabolicHoms.solution
