import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingChart
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_UVCrossingModel_chartHom_injective
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve ModularCurve.UVCrossingModel
theorem ModularCurve.UVCrossingModel.chartHom_injective {W : Type*} [CommRing W] {π : W} (hπ : π ∈ nonZeroDivisors W) (hsep : ∀ x : W, (∀ n : ℕ, π ^ n ∣ x) → x = 0) : Function.Injective (chartHom π) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_UVCrossingModel_chartHom_injective.solution
