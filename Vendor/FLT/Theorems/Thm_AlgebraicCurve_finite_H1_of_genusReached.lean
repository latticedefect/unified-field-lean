import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicCurve_finite_H1_of_genusReached

namespace AlgebraicCurve
theorem finite_H1_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K (H1 D) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_finite_H1_of_genusReached.solution
end AlgebraicCurve
