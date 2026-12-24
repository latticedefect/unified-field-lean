import Mathlib
import Vendor.FLT.Definitions.Def_JacJ1Iface
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
import P2M.Util
import Vendor.FLT.P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_of_isFinite_endKerStr
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (L : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    [IsFinite (L.endKerStr β)] :
    IsFinite β.1 := by p2m_exact_reverting @_root_.P2MW.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_of_isFinite_endKerStr.solution
