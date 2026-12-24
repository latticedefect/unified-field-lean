import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicCurve_mem_adeleSpace_iff_mem_repartitions

namespace AlgebraicCurve
theorem mem_adeleSpace_iff_mem_repartitions {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F] {α : Place K F → F} :
    α ∈ adeleSpace K F ↔ α ∈ repartitions K F := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_mem_adeleSpace_iff_mem_repartitions.solution
end AlgebraicCurve
