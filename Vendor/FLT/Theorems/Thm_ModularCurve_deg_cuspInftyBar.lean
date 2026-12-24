import Vendor.FLT.Definitions.Def_ModularCurve_AtkinLehner
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_deg_cuspInftyBar
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve AlgebraicCurve

theorem ModularCurve.deg_cuspInftyBar (N : ℕ) [NeZero N] : (cuspInftyBar N).deg = 1 := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_deg_cuspInftyBar.solution
