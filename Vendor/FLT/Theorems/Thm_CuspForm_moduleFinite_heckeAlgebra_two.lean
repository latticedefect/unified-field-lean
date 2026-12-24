import Mathlib
import Vendor.FLT.Definitions.Def_CuspForm_HeckeAlgebra
import P2M.Util
import Vendor.FLT.P2M.Sol.S_CuspForm_moduleFinite_heckeAlgebra_two
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
attribute [-simp] PowerSeries.coeff_heckeV PowerSeries.coeff_heckeU

theorem CuspForm.moduleFinite_heckeAlgebra_two (N : ℕ) [NeZero N] (S : Set ℕ) :
    Module.Finite ℤ (CuspForm.heckeAlgebra N 2 S) := by p2m_exact_reverting @_root_.P2MW.S_CuspForm_moduleFinite_heckeAlgebra_two.solution
