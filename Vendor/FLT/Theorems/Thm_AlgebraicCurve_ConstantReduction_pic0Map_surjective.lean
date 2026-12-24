import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_ConstantReduction
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicCurve_ConstantReduction_pic0Map_surjective
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.ConstantReduction.pic0Map_surjective
    {L : Type*} [Field L] {A : ValuationSubring L} {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) [HasPrincipalDivisors L F] :
    Function.Surjective R.pic0Map := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_ConstantReduction_pic0Map_surjective.solution
