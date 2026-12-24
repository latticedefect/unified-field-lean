import Vendor.FLT.Definitions.Def_ModularCurve_AtkinLehner
import Vendor.FLT.Theorems.Thm_ModularCurve_deg_qInftyPlaceBar
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_ModularCurve_deg_cuspInftyBar

open ModularCurve AlgebraicCurve
open scoped Pointwise

theorem solution (N : ℕ) [NeZero N] :
    (cuspInftyBar N).deg = 1 :=
  ModularCurve.deg_qInftyPlaceBar (AlgebraicClosure ℚ) _
