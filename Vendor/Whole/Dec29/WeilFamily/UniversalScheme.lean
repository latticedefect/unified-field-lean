import Vendor.Whole.Dec29.WeilFamily.UniversalCurve
import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.ProjImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The universal curve `E → U` as a scheme: the cubic `Y²Z = X³ + A X Z² + B Z³` in `ℙ²_U`, proper over `U`

Tom, 2026-12-29: "build the universal curve for tau too".

* `cubic k = Y²Z − X³ − A X Z² − B Z³ ∈ R[X, Y, Z]`, `R = k[A, B][1/Δ]`, homogeneous of degree 3 (`cubic_isHomogeneous`);
  `cubicIdeal k`, the homogeneous ideal it generates;
* **`E k = Proj (R[X, Y, Z]/(F))`**, the port's `Stacks.RingTheory.HomogeneousQuotient.projQuotient`;
  `E_closedImmersion`: `E ⟶ ℙ²_U = Proj R[X, Y, Z]` is a closed immersion (the port's
  `isClosedImmersion_projMapData_quotientMk`);
* `toU k : E k ⟶ U`, `Proj.toSpecZero` followed by `Spec(S₀) ⟶ Spec R`; `surjective_algebraMap_zero`: `R → S₀` is onto
  (a degree-0 class is the class of a constant), so `Spec S₀ ⟶ Spec R` is a closed immersion;
* **`isProper_toU`**: `E → U` is proper (Mathlib's `Proj.toSpecZero` is proper for `S` of finite type over `S₀`, and a
  closed immersion is proper).

Not in `Vendor.lean`: it imports the AxiomWeil port (`HomogeneousQuotient`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.RingTheory.HomogeneousQuotient

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

/-- The grading of `R[X, Y, Z]` by total degree. -/
abbrev Grad : ℕ → Submodule (Coord k) (MvPolynomial (Fin 3) (Coord k)) := homogeneousSubmodule (Fin 3) (Coord k)

/-- **The Weierstrass cubic form** `F = Y²Z − X³ − A X Z² − B Z³` (`X = X 0`, `Y = X 1`, `Z = X 2`). -/
def cubic : MvPolynomial (Fin 3) (Coord k) :=
  X 1 ^ 2 * X 2 + C (-1) * X 0 ^ 3 + C (-coordA k) * (X 0 * X 2 ^ 2) + C (-coordB k) * X 2 ^ 3

theorem cubic_isHomogeneous : (cubic k).IsHomogeneous 3 := by
  refine ((((isHomogeneous_X_pow _ 2).mul (isHomogeneous_X _ 2)).add ?_).add ?_).add ?_
  · exact (isHomogeneous_X_pow _ 3).C_mul _
  · exact ((isHomogeneous_X _ 0).mul (isHomogeneous_X_pow _ 2)).C_mul _
  · exact (isHomogeneous_X_pow _ 3).C_mul _

/-- The homogeneous ideal `(F)`. -/
def cubicIdeal : HomogeneousIdeal (Grad k) :=
  ⟨Ideal.span {cubic k}, Ideal.homogeneous_span _ _ (by
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨3, (mem_homogeneousSubmodule 3 _).2 (cubic_isHomogeneous k)⟩)⟩

/-- The homogeneous coordinate ring `R[X, Y, Z]/(F)`. -/
abbrev CurveRing : Type u := MvPolynomial (Fin 3) (Coord k) ⧸ (cubicIdeal k).toIdeal

/-- Its grading. -/
abbrev curveGrading : ℕ → Submodule (Coord k) (CurveRing k) := quotientGrading (Grad k) (cubicIdeal k)

instance : GradedRing (curveGrading k) := quotientGrading.gradedRing (Grad k) (cubicIdeal k)

instance : IsScalarTower (Coord k) (curveGrading k 0) (CurveRing k) :=
  IsScalarTower.of_algebraMap_eq (S := curveGrading k 0) fun r =>
    (SetLike.GradeZero.coe_algebraMap (curveGrading k) r).symm

/-- **The universal curve as a scheme**: `E = Proj (R[X, Y, Z]/(Y²Z − X³ − A X Z² − B Z³))`. -/
def E : Scheme.{u} := projQuotient (Grad k) (cubicIdeal k)

/-- `E ⟶ ℙ²_U = Proj R[X, Y, Z]` is a closed immersion (the port's `isClosedImmersion_projMapData_quotientMk`). -/
theorem E_closedImmersion :
    IsClosedImmersion (Stacks.AlgebraicGeometry.ProjTwistCompare.projMapData (Grad k) (curveGrading k)
      (quotientMk (Grad k) (cubicIdeal k))).hom :=
  isClosedImmersion_projMapData_quotientMk (Grad k) (cubicIdeal k)

/-- **`R → S₀` is onto**: a class of degree 0 is the class of a homogeneous polynomial of degree 0, a constant. -/
theorem surjective_algebraMap_zero : Function.Surjective (algebraMap (Coord k) (curveGrading k 0)) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, rfl⟩ := (mem_quotientGrading_iff (Grad k) (cubicIdeal k)).1 hx
  refine ⟨coeff 0 a, Subtype.ext ?_⟩
  have hc : homogeneousComponent 0 a = a := by
    rw [homogeneousComponent_of_mem ha, if_pos rfl]
  rw [SetLike.GradeZero.coe_algebraMap, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq,
    ← homogeneousComponent_zero, hc]

instance : Algebra.FiniteType (Coord k) (CurveRing k) := inferInstance

instance : Algebra.FiniteType (curveGrading k 0) (CurveRing k) :=
  Algebra.FiniteType.of_restrictScalars_finiteType (Coord k) (curveGrading k 0) (CurveRing k)

/-- **The structure morphism `E → U`**: `Proj.toSpecZero` followed by `Spec S₀ ⟶ Spec R`. -/
def toU : E k ⟶ Spec (.of (Coord k)) :=
  Proj.toSpecZero (curveGrading k) ≫ Spec.map (CommRingCat.ofHom (R := Coord k) (S := curveGrading k 0) (algebraMap (Coord k) (curveGrading k 0)))

instance : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := Coord k) (S := curveGrading k 0) (algebraMap (Coord k) (curveGrading k 0)))) :=
  IsClosedImmersion.spec_of_surjective _ (surjective_algebraMap_zero k)

/-- **`E → U` is proper.** -/
theorem isProper_toU : IsProper (toU k) := by
  unfold toU
  have h1 : IsProper (Proj.toSpecZero (curveGrading k)) := inferInstance
  have h2 : IsProper (Spec.map (CommRingCat.ofHom (R := Coord k) (S := curveGrading k 0)
    (algebraMap (Coord k) (curveGrading k 0)))) := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ h1 h2

end RH.WeilFamily
