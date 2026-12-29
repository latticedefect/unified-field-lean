import Vendor.Whole.Dec29.WeilModel.Setup

/-!
# The affine chart of the model of `W` is `Spec k[W]`, and its `E`-points are the affine points of `W`

The affine chart of `model W` is `Spec A`, `A` the integral closure of `k[x]` in the function field. For `W` elliptic
the coordinate ring `k[W] = k[X, Y] / (W)` is a Dedekind domain (the Riemann–Roch development's
`instIsDedekindDomainCoordinateRing`), so it is that integral closure (`coordinateRingEquivIntegers`). A `k`-algebra map
`k[W] → E` is a pair `(a, b) ∈ E²` with `W(a, b) = 0`, and for `W` elliptic every such pair is a nonsingular point.

* **`chartEquivCoordinate`**: `A ≃ₐ[k] k[W]`;
* **`coordHomEquiv`**: `Hom_k(k[W], E) ≃ {(a, b) ∈ E² | W(a, b) = 0}`;
* **`pointEquivOption`**: `W(E) ≃ Option {(a, b) | W(a, b) = 0}`, the point at infinity being `none`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial IntermediateField AlgebraicCurve AlgebraicCurve.CurveModel
open WeierstrassCurve.Affine
open scoped IntermediateField Polynomial.Bivariate

namespace RH.WeilModel

variable {k : Type} [Field k] (W : WeierstrassCurve k)

/-! ### `Hom_k(k[W], E)` is the set of affine points -/

section Coordinate

variable (E : Type) [Field E] [Algebra k E]

theorem eval₂_polynomial (a b : E) :
    W.toAffine.polynomial.eval₂ ((aeval a : k[X] →ₐ[k] E) : k[X] →+* E) b =
      b ^ 2 + (algebraMap k E W.a₁ * a + algebraMap k E W.a₃) * b -
        (a ^ 3 + algebraMap k E W.a₂ * a ^ 2 + algebraMap k E W.a₄ * a + algebraMap k E W.a₆) := by
  simp only [WeierstrassCurve.Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    RingHom.coe_coe, map_add, map_mul, map_pow, aeval_X, aeval_C]

theorem equation_baseChange_iff (a b : E) :
    (W.baseChange E).toAffine.Equation a b ↔
      b ^ 2 + (algebraMap k E W.a₁ * a + algebraMap k E W.a₃) * b -
        (a ^ 3 + algebraMap k E W.a₂ * a ^ 2 + algebraMap k E W.a₄ * a + algebraMap k E W.a₆) = 0 := by
  have h1 : (W.baseChange E).a₁ = algebraMap k E W.a₁ := rfl
  have h2 : (W.baseChange E).a₂ = algebraMap k E W.a₂ := rfl
  have h3 : (W.baseChange E).a₃ = algebraMap k E W.a₃ := rfl
  have h4 : (W.baseChange E).a₄ = algebraMap k E W.a₄ := rfl
  have h6 : (W.baseChange E).a₆ = algebraMap k E W.a₆ := rfl
  rw [equation_iff]
  simp only [WeierstrassCurve.toAffine] at *
  rw [h1, h2, h3, h4, h6]
  constructor <;> intro h <;> linear_combination h

/-- **`Hom_k(k[W], E) ≃ {(a, b) ∈ E² | W(a, b) = 0}`**, `φ ↦ (φ x, φ y)`. -/
def coordHomEquiv :
    (W.toAffine.CoordinateRing →ₐ[k] E) ≃ {p : E × E // (W.baseChange E).toAffine.Equation p.1 p.2} where
  toFun φ := ⟨(φ (CoordinateRing.mk W.toAffine (C X)), φ (CoordinateRing.mk W.toAffine Y)),
    (coordinate_equation W.toAffine).baseChange φ⟩
  invFun p := AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval p.1.1) p.1.2 (by
    rw [eval₂_polynomial]
    exact (equation_baseChange_iff W E _ _).mp p.2)
  left_inv φ := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [CoordinateRing.mk]
    · simp [CoordinateRing.mk]
  right_inv p := by
    apply Subtype.ext
    simp [CoordinateRing.mk]

/-- **`W(E) ≃ Option {(a, b) | W(a, b) = 0}`**: for `W` elliptic every solution is a nonsingular point. -/
def pointEquivOption [W.IsElliptic] :
    (W.baseChange E).toAffine.Point ≃ Option {p : E × E // (W.baseChange E).toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 (equation_iff_nonsingular.mp p.2)
  left_inv P := by cases P <;> rfl
  right_inv p := by cases p <;> rfl

end Coordinate

/-! ### The affine chart is `Spec k[W]` -/

/-- `A`, the integral closure of `k[x]` in the function field: the ring of the affine chart. -/
abbrev AChart : Subalgebra k (FF W) := chartRing k ({xFF W} : Set (FF W))

/-- `algebraMap k[X] L = aeval x`. -/
theorem algebraMap_polynomial_eq (p : k[X]) : algebraMap k[X] (FF W) p = aeval (xFF W) p := by
  have h : (IsScalarTower.toAlgHom k k[X] (FF W)) = aeval (xFF W) := by
    apply Polynomial.algHom_ext
    rw [IsScalarTower.coe_toAlgHom', aeval_X, xFF_eq_coordinate, ← IsScalarTower.algebraMap_apply]
  rw [← h, IsScalarTower.coe_toAlgHom']

/-- `k[X] ≃ k[x]`, `X ↦ x`. -/
def polyEquivX : k[X] ≃ₐ[k] Algebra.adjoin k ({xFF W} : Set (FF W)) :=
  AlgEquiv.ofBijective (aevalAdjoin k (xFF W))
    ⟨fun _ _ h => transcendental_iff_injective.mp (transcendental_xFF W) (congrArg Subtype.val h),
      aevalAdjoin_surjective k _⟩

theorem coe_polyEquivX (p : k[X]) : (polyEquivX W p : FF W) = algebraMap k[X] (FF W) p :=
  (algebraMap_polynomial_eq W p).symm

/-- `A` is the integral closure of `k[X]` in the function field. -/
theorem mem_AChart_iff (y : FF W) : y ∈ AChart W ↔ y ∈ FunctionField.ringOfIntegers k (FF W) := by
  rw [mem_chartRing_iff, FunctionField.ringOfIntegers, mem_integralClosure_iff]
  constructor
  · intro hy
    have := IsIntegral.map_of_comp_eq ((polyEquivX W).symm : Algebra.adjoin k ({xFF W} : Set (FF W)) →+* k[X])
      (RingHom.id (FF W)) (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [← coe_polyEquivX]
        simp) hy
    simpa using this
  · intro hy
    have := IsIntegral.map_of_comp_eq ((polyEquivX W : k[X] ≃ₐ[k] _) : k[X] →+* Algebra.adjoin k ({xFF W} : Set (FF W)))
      (RingHom.id (FF W)) (RingHom.ext fun p => by
        simp only [RingHom.comp_apply, RingHom.id_apply]
        exact coe_polyEquivX W p) hy
    simpa using this

section Elliptic

variable [W.IsElliptic]

/-- **The affine chart is `Spec k[W]`**: `A ≃ₐ[k] k[W]`, the inverse sending `r` to its image in the function field. -/
def chartEquivCoordinate : AChart W ≃ₐ[k] W.toAffine.CoordinateRing :=
  AlgEquiv.symm <| AlgEquiv.ofRingEquiv (f := (
    (WeierstrassCurve.Affine.Chart.coordinateRingEquivIntegers W.toAffine (FF W)).toRingEquiv.trans
      (RingEquiv.subringCongr (R := FF W)
        (s := (FunctionField.ringOfIntegers k (FF W)).toSubring) (t := (AChart W).toSubring)
        (by ext y; exact (mem_AChart_iff W y).symm))))
    (fun c => Subtype.ext (by
      change algebraMap (FunctionField.ringOfIntegers k (FF W)) (FF W)
          (WeierstrassCurve.Affine.Chart.coordinateRingEquivIntegers W.toAffine (FF W) (algebraMap k _ c)) = _
      rw [WeierstrassCurve.Affine.Chart.coordinateRingEquivIntegers, IsIntegralClosure.algebraMap_equiv,
        ← IsScalarTower.algebraMap_apply]
      rfl))

theorem coe_chartEquivCoordinate_symm (r : W.toAffine.CoordinateRing) :
    ((chartEquivCoordinate W).symm r : FF W) = algebraMap W.toAffine.CoordinateRing (FF W) r := by
  change algebraMap (FunctionField.ringOfIntegers k (FF W)) (FF W)
    (WeierstrassCurve.Affine.Chart.coordinateRingEquivIntegers W.toAffine (FF W) r) = _
  rw [WeierstrassCurve.Affine.Chart.coordinateRingEquivIntegers, IsIntegralClosure.algebraMap_equiv]

end Elliptic

end RH.WeilModel
