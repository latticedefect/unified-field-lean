import Vendor.Whole.Dec29.WeilHodge.GluedFinite
import Vendor.P2M.Sol.S_WeilConjectures_hasse_elliptic_curve
import Vendor.P2M.Definitions.Def_RiemannRoch_WeierstrassInfinity

/-!
# The model of an elliptic curve over `𝔽_q`: the FLT tree's curve glued from `W`'s function field

Tom, 2026-12-29: "wire it up". `RH.WeilHodge.weil_H1_eq_curveRoots` needs, for a Weierstrass curve `W` over a finite
field `k`, a smooth proper geometrically irreducible curve `V` over `k` with the point counts of `W`. Here `V` is the
FLT tree's curve model (`AlgebraicCurve.CurveModel.glued`, `Vendor/FLT/Definitions/Def_AlgebraicCurve_CurveModelConstruction`)
of `W`'s function field `L = Frac k[W]` at the generator `x`: the pushout of `Spec` of the integral closures of `k[x]` and
`k[x⁻¹]` in `L`.

* `FF W`: the function field `Frac k[W]` with the Riemann–Roch development's algebra structures over `k[X]`, `k(X)`, `k`
  (`Vendor/P2M/Definitions/Def_RiemannRoch_WeierstrassDedekind`); `FunctionField k (FF W)` and, for `W` elliptic,
  `Algebra.IsSeparable k(X) (FF W)` are P2M's (`hasse_elliptic_curve` solution, private, by name);
* `xFF W`: the coordinate `x`, the FLT tree's `towerGenerator`; transcendental, `k⟮x⟯ ⊆ L` finite (FLT's
  `finiteDimensional_adjoin_towerGenerator`) and separable (P2M's `isSeparable` moved along `k(X) ≃ k⟮x⟯`);
* `model W`: `glued k x → Spec k` as an object of `Over (Spec k)`; **`isProper_model`**, **`smooth_model`**: proper and
  smooth of relative dimension `1` over every finite field (`RH.WeilHodge.glued_finite`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial IntermediateField AlgebraicCurve
open scoped IntermediateField

open private WeierstrassCurve.Affine.functionField WeierstrassCurve.Affine.isSeparable
  WeierstrassCurve.Affine.algebraRatFunc_isScalarTower
  from Vendor.P2M.Sol.S_WeilConjectures_hasse_elliptic_curve

namespace RH.WeilModel

variable {k : Type} [Field k] (W : WeierstrassCurve k)

/-- The function field `Frac k[W]` of the Weierstrass curve `W`. -/
def FF : Type := FractionRing W.toAffine.CoordinateRing

instance : Field (FF W) := inferInstanceAs (Field (FractionRing W.toAffine.CoordinateRing))

instance : Algebra W.toAffine.CoordinateRing (FF W) :=
  inferInstanceAs (Algebra W.toAffine.CoordinateRing (FractionRing W.toAffine.CoordinateRing))

instance isFractionRing_FF : IsFractionRing W.toAffine.CoordinateRing (FF W) :=
  inferInstanceAs (IsFractionRing W.toAffine.CoordinateRing (FractionRing W.toAffine.CoordinateRing))

instance : Algebra k[X] (FF W) := W.toAffine.algebraPolynomial (FF W)

instance isScalarTower_polynomial_FF : IsScalarTower k[X] W.toAffine.CoordinateRing (FF W) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : Algebra (RatFunc k) (FF W) := W.toAffine.algebraRatFunc (FF W)

instance isScalarTower_ratFunc_FF : IsScalarTower k[X] (RatFunc k) (FF W) :=
  WeierstrassCurve.Affine.algebraRatFunc_isScalarTower W.toAffine (FF W)

instance : Algebra k (FF W) := FunctionField.algebraConstants k (FF W)

instance isScalarTower_constants_FF : IsScalarTower k k[X] (FF W) := FunctionField.algebraConstants_isScalarTower k (FF W)

instance isScalarTower_coordinate_FF : IsScalarTower k W.toAffine.CoordinateRing (FF W) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (FF W), IsScalarTower.algebraMap_apply k k[X] W.toAffine.CoordinateRing,
      ← IsScalarTower.algebraMap_apply k[X] W.toAffine.CoordinateRing (FF W)]

instance isScalarTower_constants_ratFunc_FF : IsScalarTower k (RatFunc k) (FF W) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (FF W), IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) (FF W)]

instance functionField_FF : FunctionField k (FF W) := WeierstrassCurve.Affine.functionField W.toAffine (FF W)

instance isSeparable_ratFunc_FF [W.IsElliptic] : Algebra.IsSeparable (RatFunc k) (FF W) :=
  WeierstrassCurve.Affine.isSeparable W.toAffine (FF W)

/-- The coordinate `x` in the function field: the FLT tree's `towerGenerator`, the image of `X ∈ k(X)`. -/
def xFF : FF W := CurveModel.towerGenerator k

theorem xFF_eq : xFF W = algebraMap (RatFunc k) (FF W) RatFunc.X := rfl

/-- `x` is the image of `X ∈ k[W]`. -/
theorem xFF_eq_coordinate :
    xFF W = algebraMap W.toAffine.CoordinateRing (FF W) (algebraMap k[X] W.toAffine.CoordinateRing X) := by
  rw [xFF_eq, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k[X] (RatFunc k) (FF W),
    RatFunc.algebraMap_X]

instance fact_xFF_ne_zero : Fact (xFF W ≠ 0) := ⟨CurveModel.towerGenerator_ne_zero k⟩

theorem transcendental_xFF : Transcendental k (xFF W) := CurveModel.transcendental_towerGenerator k

instance finiteDimensional_xFF : FiniteDimensional k⟮xFF W⟯ (FF W) := (CurveModel.finiteDimensional_adjoin_towerGenerator k).1

instance isSeparable_xFF [W.IsElliptic] : Algebra.IsSeparable k⟮xFF W⟯ (FF W) := by
  let e := RatFunc.algEquivOfTranscendental (xFF W) (transcendental_xFF W)
  let _ : Algebra (RatFunc k) k⟮xFF W⟯ := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) k⟮xFF W⟯ (FF W) :=
    IsScalarTower.of_algebraMap_eq fun u =>
      (CurveModel.coe_algEquivOfTranscendental_towerGenerator k (L := FF W) u).symm
  exact Algebra.isSeparable_tower_top_of_isSeparable (RatFunc k) k⟮xFF W⟯ (FF W)

/-- **The model of `W`**: the FLT tree's curve `glued k x → Spec k` of the function field of `W` at `x`. -/
def model : Over (Spec (.of k)) := Over.mk (CurveModel.gluedToBase k (xFF W))

theorem model_hom : (model W).hom = CurveModel.gluedToBase k (xFF W) := rfl

/-- **The model is proper** over every finite field. -/
instance isProper_model [Finite k] [W.IsElliptic] : IsProper (model W).hom :=
  (RH.WeilHodge.glued_finite k (xFF W) (transcendental_xFF W)).1

/-- **The model is smooth of relative dimension one** over every finite field. -/
instance smooth_model [Finite k] [W.IsElliptic] : SmoothOfRelativeDimension 1 (model W).hom :=
  (RH.WeilHodge.glued_finite k (xFF W) (transcendental_xFF W)).2

end RH.WeilModel
