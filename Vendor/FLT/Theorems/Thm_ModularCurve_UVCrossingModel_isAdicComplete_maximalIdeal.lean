import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingModel
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_UVCrossingModel_isAdicComplete_maximalIdeal
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open ModularCurve ModularCurve.UVCrossingModel
theorem ModularCurve.UVCrossingModel.isAdicComplete_maximalIdeal
    {Ô : Type*} [CommRing Ô] [IsLocalRing Ô] [IsNoetherianRing Ô]
    [IsAdicComplete (IsLocalRing.maximalIdeal Ô) Ô] (π : Ô)
    [IsLocalRing (UVCrossingModel Ô π)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (UVCrossingModel Ô π)) (UVCrossingModel Ô π) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_UVCrossingModel_isAdicComplete_maximalIdeal.solution
