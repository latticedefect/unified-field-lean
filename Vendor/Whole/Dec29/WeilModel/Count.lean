import Vendor.Whole.Dec29.WeilModel.Affine
import Vendor.Whole.Dec29.WeilModel.Infinity

/-!
# The model of `W` has the points of `W` over every field

For an elliptic Weierstrass curve `W` over a field `k` and every field `E` over `k`, the `k`-morphisms
`Spec E → model W` are as many as the points of `W` over `E`, the point at infinity included:

`model W (E) = Hom_k(A, E) ⊔ {ψ ∈ Hom_k(B, E) | ψ(x⁻¹) = 0}`  (`gluedPointsEquiv`, the two charts)
`          = {(a, b) ∈ E² | W(a, b) = 0} ⊔ {∞}`  (`chartEquivCoordinate`, `coordHomEquiv`, `infPoints_unique`)
`          = W(E)`  (`pointEquivOption`).

* **`natCard_points`**: `#Hom_k(Spec E, model W) = #W(E)` for every finite field `E` over `k`.

No hypothesis on the characteristic.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicCurve.CurveModel

namespace RH.WeilModel

variable {k : Type} [Field k] (W : WeierstrassCurve k) (E : Type) [Field E] [Algebra k E]

/-- The `E`-points of `model W` over `k` are the `E`-points of the glued curve. -/
def overHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⟶ model W) ≃ GluedPoints k (xFF W) E where
  toFun f := ⟨f.left, Over.w f⟩
  invFun g := Over.homMk g.1 g.2
  left_inv f := by ext; rfl
  right_inv g := rfl

/-- **The model has the points of `W`**: over every finite field `E` over `k`,
`#Hom_k(Spec E, model W) = #W(E)`. -/
theorem natCard_points [W.IsElliptic] [Finite E] :
    Nat.card (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⟶ model W) =
      Nat.card (W.baseChange E).toAffine.Point := by
  have hA : (AChart W →ₐ[k] E) ≃ {p : E × E // (W.baseChange E).toAffine.Equation p.1 p.2} :=
    (AlgEquiv.arrowCongr (chartEquivCoordinate W) AlgEquiv.refl).trans (coordHomEquiv W E)
  have : Finite (AChart W →ₐ[k] E) := Finite.of_equiv _ hA.symm
  rw [Nat.card_congr (overHomEquiv W E), ← Nat.card_congr (gluedPointsEquiv k (xFF W) E),
    Nat.card_congr (pointEquivOption W E), Finite.card_option, Nat.card_sum, Nat.card_congr hA,
    natCard_infPoints]

end RH.WeilModel
