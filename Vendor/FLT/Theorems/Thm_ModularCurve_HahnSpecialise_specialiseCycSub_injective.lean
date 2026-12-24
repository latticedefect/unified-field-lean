import Vendor.FLT.Definitions.Def_ModularCurve_HahnSpecialise
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_HahnSpecialise_specialiseCycSub_injective
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve ModularCurve.B3 ModularCurve.HahnSpecialise
open ModularCurve.TatePoint (Qbar H CycSubH)
open scoped Classical

theorem ModularCurve.HahnSpecialise.specialiseCycSub_injective (E : WeierstrassCurve H) (hE : IntegralCoeffs E)
    (hΔ : (specialFibre E).Δ ≠ 0) (N : ℕ) [NeZero N] :
    Function.Injective (specialiseCycSub E hE hΔ N) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_HahnSpecialise_specialiseCycSub_injective.solution
