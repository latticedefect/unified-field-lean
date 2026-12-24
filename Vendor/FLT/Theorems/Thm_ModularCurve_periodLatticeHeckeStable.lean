import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_PeriodLattice
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_periodLatticeHeckeStable
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem ModularCurve.periodLatticeHeckeStable (N : ℕ) [NeZero N] :
    ModularCurve.PeriodLatticeHeckeStable N := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_periodLatticeHeckeStable.solution
