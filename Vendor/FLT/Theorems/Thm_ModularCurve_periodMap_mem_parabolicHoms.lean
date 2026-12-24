import Vendor.FLT.Definitions.Def_ModularCurve_PeriodMapBundled
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_periodMap_mem_parabolicHoms
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped MatrixGroups
theorem ModularCurve.periodMap_mem_parabolicHoms {N : ℕ} (R : Type*) [Semiring R] [Module R ℂ]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    ModularCurve.periodMap N f ∈ ModularCurve.Period.parabolicHoms R (CongruenceSubgroup.Gamma0 N) ℂ := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_periodMap_mem_parabolicHoms.solution
