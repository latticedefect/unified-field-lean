import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally

/-!
# A hypersurface is standard smooth where a partial derivative of its equation is a unit

Tom, 2026-12-29: "build the universal curve for tau too".

For a commutative ring `R`, a finite set of variables `σ` and `f ∈ R[X_σ]`, let `T = R[X_σ]/(f)` and
`t_j` the class of `∂f/∂X_j`. The naive presentation of `T` (one relation, the variable `X_j` paired with it)
composed with the localization `T → T[1/t_j]` is a submersive presentation of `T[1/t_j]` over `R`: its Jacobian is
`t_j · t_j` (Mathlib's `comp_jacobian_eq_jacobian_smul_jacobian`), a unit. Hence

* `isStandardSmoothOfRelativeDimension_away_pderiv`: `T[1/t_j]` is standard smooth of relative dimension
  `#σ − 1` over `R`;
* **`locally_isStandardSmoothOfRelativeDimension_of_span_pderiv`**: if the `t_j` generate the unit ideal of `T`,
  then `R → T` is locally standard smooth of relative dimension `#σ − 1` (Mathlib's `RingHom.Locally`), the
  ring-level form of `SmoothOfRelativeDimension (#σ − 1)` for `Spec T → Spec R`.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial Algebra

universe u

namespace RH.WeilFamily

variable {R : Type u} [CommRing R] {σ : Type} [Finite σ] (f : MvPolynomial σ R)

/-- The hypersurface ring `R[X_σ]/(f)`, the ideal written as the span of the range of the one-relation family. -/
abbrev HypRing : Type u := MvPolynomial σ R ⧸ Ideal.span (Set.range fun _ : Unit => f)

omit [Finite σ] in
theorem span_range_unit : Ideal.span (Set.range fun _ : Unit => f) = Ideal.span {f} := by
  rw [Set.range_const]

/-- The class of `∂f/∂X_j` in `R[X_σ]/(f)`. -/
def pderivClass (j : σ) : HypRing f := Ideal.Quotient.mk _ (pderiv j f)

/-- The naive one-relation presentation of `R[X_σ]/(f)`, the relation paired with the variable `X_j`. -/
def hypPres (j : σ) : PreSubmersivePresentation R (HypRing f) σ Unit :=
  PreSubmersivePresentation.naive (v := fun _ : Unit => f) (fun _ => j) (fun _ _ _ => Subsingleton.elim _ _)

omit [Finite σ] in
theorem hypPres_jacobian (j : σ) : (hypPres f j).jacobian = pderivClass f j := by
  classical
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

omit [Finite σ] in
theorem hypPres_dimension (j : σ) : (hypPres f j).dimension = Nat.card σ - 1 := by
  simp [Presentation.dimension]

/-- **On `D(∂f/∂X_j)` the hypersurface is standard smooth of relative dimension `#σ − 1`.** -/
theorem isStandardSmoothOfRelativeDimension_away_pderiv (j : σ) :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card σ - 1) R
      (Localization.Away (pderivClass f j)) := by
  let Q := SubmersivePresentation.localizationAway (Localization.Away (pderivClass f j)) (pderivClass f j)
  let P := (Q.toPreSubmersivePresentation).comp (hypPres f j)
  have hu : IsUnit P.jacobian := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def, hypPres_jacobian]
    refine IsUnit.mul (IsLocalization.Away.algebraMap_isUnit _) ?_
    exact Q.jacobian_isUnit
  let P' : SubmersivePresentation R (Localization.Away (pderivClass f j)) (Unit ⊕ σ) (Unit ⊕ Unit) :=
    { toPreSubmersivePresentation := P, jacobian_isUnit := hu }
  refine P'.isStandardSmoothOfRelativeDimension ?_
  change P.dimension = _
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension, hypPres_dimension]
  have : Q.dimension = 0 := Presentation.localizationAway_dimension_zero (pderivClass f j)
  change Q.dimension + _ = _
  rw [this, zero_add]

/-- **A hypersurface whose partial derivatives generate the unit ideal is locally standard smooth of relative
dimension `#σ − 1`.** -/
theorem locally_isStandardSmoothOfRelativeDimension_of_span_pderiv
    (h : Ideal.span (Set.range (pderivClass f)) = ⊤) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Nat.card σ - 1))
      (algebraMap R (HypRing f)) := by
  refine ⟨Set.range (pderivClass f), h, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact isStandardSmoothOfRelativeDimension_away_pderiv f j

end RH.WeilFamily
