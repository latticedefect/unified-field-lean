import Vendor.FLT.Definitions.Def_ModularCurve_PeriodMapBundled
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_Period_IsEquivariantPrimitive_isParabolicHom_periodHom
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped MatrixGroups
theorem ModularCurve.Period.IsEquivariantPrimitive.isParabolicHom_periodHom {Γ : Subgroup SL(2, ℤ)}
    {F : UpperHalfPlane → ℂ} (hF : ModularCurve.Period.IsEquivariantPrimitive Γ F)
    (hlim : ∀ δ : SL(2, ℤ), ∃ L : ℂ,
      Filter.Tendsto (fun w : UpperHalfPlane => F (δ • w)) UpperHalfPlane.atImInfty (nhds L)) :
    ModularCurve.Period.IsParabolicHom Γ hF.periodHom := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_Period_IsEquivariantPrimitive_isParabolicHom_periodHom.solution
