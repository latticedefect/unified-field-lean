import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] (W' : Affine R) (C : VariableChange R)
lemma t1 (x₁ x₂ ℓ : R) :
    W'.addX ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) * ℓ + C.s) =
      (C.u : R) ^ 2 * (C • W').addX x₁ x₂ ℓ + C.r := by
  have h := C.u.mul_inv
  simp only [addX, variableChange_a₁, variableChange_a₂]
  linear_combination (-((C.u : R) * (W'.a₁ + 2 * C.s) * ℓ) + ((C.u : R) * ↑C.u⁻¹ + 1) *
    (W'.a₂ - C.s * W'.a₁ + 3 * C.r - C.s ^ 2)) * h
lemma t2 (x₁ x₂ ℓ : R) :
    W'.addX ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) * ℓ + C.s) =
      (C.u : R) ^ 2 * (C • W').addX x₁ x₂ ℓ + C.r := by
  have h := C.u.mul_inv
  simp only [addX, variableChange_a₁, variableChange_a₂]
  grind
end WeierstrassCurve.Affine
