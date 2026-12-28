-- PORT: declarations of Mathlib 16edf57 `Mathlib.AlgebraicTopology.AlternatingFaceMapComplex` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import WeilPortMathlib.Reducible.Algebra.Homology.Additive  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomologicalComplex  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Pointwise  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.GradedObject  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.AlgebraicTopology.SimplicialObject.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

open CategoryTheory.Preadditive CategoryTheory.Category CategoryTheory.Idempotents

open Opposite

open scoped Simplicial

noncomputable section

namespace AlgebraicTopology

variable {C : Type*} [Category* C] [Preadditive C]

-- PORT: 16edf57 (copied)
attribute [local simp] Functor.map_zsmul in
/-- The construction of the alternating face map complex commutes with the application
of an additive functor. -/
@[simps!]
def alternatingFaceMapComplexCompMapHomologicalComplexIso
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    alternatingFaceMapComplex C ⋙ F.mapHomologicalComplex _ ≅
      (SimplicialObject.whiskering C D).obj F ⋙ alternatingFaceMapComplex D :=
  NatIso.ofComponents
    (fun X ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
      -- PORT: the default `cat_disch` fails at our pin (the identities are not seen through the
      -- `mapHomologicalComplex` objects); the two proof obligations are discharged explicitly.
      rintro i j (rfl : j + 1 = i)
      dsimp only [Functor.comp_obj, Iso.refl_hom]
      rw [Functor.mapHomologicalComplex_obj_d, alternatingFaceMapComplex_obj_d,
        alternatingFaceMapComplex_obj_d]
      erw [id_comp, comp_id]
      simp [AlternatingFaceMapComplex.objD]
      rfl))
    (fun f ↦ by
      ext n
      dsimp
      erw [id_comp, comp_id]
      rfl)

end AlgebraicTopology

end
