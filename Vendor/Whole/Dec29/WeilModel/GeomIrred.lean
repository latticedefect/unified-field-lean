import Vendor.Whole.Dec29.WeilModel.Constants
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField

/-!
# The model of `W` is geometrically irreducible

Stacks 054Q, as AxiomMath's port states it (`AlgebraicGeometry.geometricallyIrreducible_tfae_functionField`,
`Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/FunctionField.lean`): an
irreducible scheme `X` over `k` is geometrically irreducible iff `k` is separably closed in the residue field at the
generic point. For `model W` that residue field is the function field `L` of `W` over `k` (the FLT tree's
`gluedFunctionFieldEquiv`, then the residue map of the field `𝒪_{X,ξ}`, a bijection), and `k` is algebraically closed in
`L` (`RH.WeilModel.separableClosure_eq_bot`).

* `functionFieldResidueAlgEquiv`: `L ≃ₐ[k] κ(ξ)`, `κ(ξ)` with the algebra structure of the port's 054Q;
* **`geometricallyIrreducible_model`**: `GeometricallyIrreducible (model W).hom` for every elliptic `W` over a finite
  field.

This module imports the AxiomWeil port and is not listed in `Vendor.lean`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicCurve.CurveModel

namespace RH.WeilModel

/-- The residue map at the generic point of an integral scheme is a bijection: the stalk there is a field. -/
theorem residue_genericPoint_bijective (X : Scheme.{0}) [IsIntegral X] :
    Function.Bijective (X.residue (genericPoint X)) := by
  refine ⟨?_, IsLocalRing.residue_surjective⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hm : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (genericPoint X)) :=
    (IsLocalRing.residue_eq_zero_iff a).mp ha
  by_contra h
  exact hm (isUnit_iff_ne_zero.mpr (show (a : X.functionField) ≠ 0 from h))

variable {k : Type} [Field k] (W : WeierstrassCurve k)

instance isIntegral_model : IsIntegral (model W).left := CurveModel.isIntegral_glued k (xFF W)

/-- `L ≃ κ(ξ)`: the FLT tree's `gluedFunctionFieldEquiv`, then the residue map at the generic point. -/
def functionFieldResidueEquiv : FF W ≃+* (model W).left.residueField (genericPoint (model W).left) :=
  (CurveModel.gluedFunctionFieldEquiv k (xFF W)).trans
    (RingEquiv.ofBijective ((model W).left.residue (genericPoint (model W).left)).hom
      (residue_genericPoint_bijective (model W).left))

/-- The algebra structure on `κ(ξ)` of the port's Stacks 054Q. -/
abbrev residueAlgebra : Algebra k ((model W).left.residueField (genericPoint (model W).left)) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (model W).hom.appTop ≫
    (model W).left.Γevaluation (genericPoint (model W).left)).hom.toAlgebra

theorem functionFieldResidueEquiv_algebraMap (a : k) :
    functionFieldResidueEquiv W (algebraMap k (FF W) a) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (model W).hom.appTop ≫
        (model W).left.Γevaluation (genericPoint (model W).left)).hom a := by
  change ((model W).left.residue (genericPoint (model W).left)).hom
    (CurveModel.gluedFunctionFieldEquiv k (xFF W) (algebraMap k (FF W) a)) = _
  rw [CurveModel.gluedFunctionFieldEquiv_algebraMap]
  rfl

/-- **`L ≃ₐ[k] κ(ξ)`** with the port's algebra structure on `κ(ξ)`. -/
def functionFieldResidueAlgEquiv :
    letI := residueAlgebra W
    FF W ≃ₐ[k] (model W).left.residueField (genericPoint (model W).left) :=
  letI := residueAlgebra W
  AlgEquiv.ofRingEquiv (f := functionFieldResidueEquiv W) (functionFieldResidueEquiv_algebraMap W)

/-- **The model of `W` is geometrically irreducible** over every finite field. -/
instance geometricallyIrreducible_model [Finite k] [W.IsElliptic] : GeometricallyIrreducible (model W).hom := by
  have hξ : IsGenericPoint (genericPoint (model W).left) Set.univ := genericPoint_spec _
  have tfae := geometricallyIrreducible_tfae_functionField k (model W).left (model W).hom
    (genericPoint (model W).left) hξ
  let _ := residueAlgebra W
  refine (tfae.out 0 2).mpr ?_
  rw [eq_bot_iff]
  intro z hz
  let Θ := functionFieldResidueAlgEquiv W
  have hsep : IsSeparable k (Θ.symm z) := by
    rw [IsSeparable, minpoly.algEquiv_eq]
    exact mem_separableClosure_iff.mp hz
  obtain ⟨a, ha⟩ := mem_range_of_isIntegral W _ hsep.isIntegral
  rw [IntermediateField.mem_bot]
  exact ⟨a, by rw [← Θ.apply_symm_apply z, ha, Θ.commutes]⟩

end RH.WeilModel
