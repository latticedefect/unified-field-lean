import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingModel
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_UVCrossingModel_const_mem_nonZeroDivisors
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve ModularCurve.UVCrossingModel
theorem ModularCurve.UVCrossingModel.const_mem_nonZeroDivisors {W : Type*} [CommRing W] {π : W} (hπ : π ∈ nonZeroDivisors W) : const π π ∈ nonZeroDivisors (UVCrossingModel W π) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_UVCrossingModel_const_mem_nonZeroDivisors.solution
