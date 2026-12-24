import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelPicardAbelJacobiFamily
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroGroupCut
import Vendor.FLT.Theorems.Thm_AlgebraicGeometry_RelPicard_isAlgEquivZero_pointSubBasepoint
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_AlgebraicGeometry_RelPicard_IsAlgEquivZero_of_iso_pointsSubBasepoint

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian"

theorem solution
    {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)}
    [IsSeparated a] [SmoothOfRelativeDimension 1 a] [GeometricallyIntegral a] [LocallyOfFiniteType a]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) (Ps : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a))
    {L : A.Modules}
    (e : (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L ≅ pointsSubBasepointModule (a := a) ε Ps) :
    IsAlgEquivZero a L :=
  by
  have key : ∀ Qs : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a),
      IsAlgEquivZero a ((Scheme.Modules.pullback (toProdSpec a)).obj (pointsSubBasepointModule (a := a) ε Qs)) := by
    intro Qs
    induction Qs with
    | nil =>
      exact IsAlgEquivZero.of_iso (Scheme.Modules.pullbackTensorUnitObjIso _).symm (IsAlgEquivZero.tensorUnit a)
    | cons P Ps ih =>
      exact IsAlgEquivZero.of_iso (Scheme.Modules.pullbackTensorObjIso _ _ _).symm
        ((isAlgEquivZero_pointSubBasepoint P ε).tensor ih)
  exact IsAlgEquivZero.of_fst_pullback_iso e (key Ps)
