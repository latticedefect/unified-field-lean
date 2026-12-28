-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Limits.Preserves.SigmaConst` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products  -- PORT: imported by 16edf57's file
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
-- PORT-NAMES: CategoryTheory.Limits.map_ι_sigmaConstObjCompIso_hom_app_assoc CategoryTheory.Limits.ι_sigmaConstObjCompIso_inv_app_assoc

@[expose] public section

universe w v' v u' u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section

variable [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : C ⥤ D) [∀ (T : Type w), PreservesColimitsOfShape (Discrete T) F] (X : C)

-- PORT: 16edf57 (copied)
/-- The isomophism `sigmaConst.obj X ⋙ F ≅ sigmaConst.obj (F.obj X)` when `F`
preserves coproducts. -/
noncomputable def sigmaConstObjCompIso : sigmaConst.obj X ⋙ F ≅ sigmaConst.obj (F.obj X) :=
  NatIso.ofComponents (fun _ ↦ PreservesCoproduct.iso _ _) (fun {T₁ T₂} f ↦ by
    dsimp [Sigma.map']
    rw [← cancel_epi (PreservesCoproduct.iso F (fun (_ : T₁) ↦ X)).inv,
      ← cancel_mono (PreservesCoproduct.iso F (fun (_ : T₂) ↦ X)).inv,
      Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      PreservesCoproduct.inv_hom, PreservesCoproduct.inv_hom, sigmaComparison_map_desc]
    cat_disch)

-- PORT: 16edf57 (copied)
@[reassoc (attr := simp)]
lemma map_ι_sigmaConstObjCompIso_hom_app {T : Type w} (t : T) :
    dsimp% F.map (Sigma.ι (fun (_ : T) ↦ X) t) ≫ (sigmaConstObjCompIso F X).hom.app T =
      Sigma.ι (fun (_ : T) ↦ F.obj X) t := by
  dsimp [sigmaConstObjCompIso]
  rw [← cancel_mono (PreservesCoproduct.iso F (fun (_ : T) ↦ X)).inv,
    Category.assoc, Iso.hom_inv_id]
  simp

-- PORT: 16edf57 (copied)
@[reassoc (attr := simp)]
lemma ι_sigmaConstObjCompIso_inv_app {T : Type w} (t : T) :
    Sigma.ι (fun (_ : T) ↦ F.obj X) t ≫ (sigmaConstObjCompIso F X).inv.app T =
      F.map (Sigma.ι (fun (_ : T) ↦ X) t) := by
  simp [sigmaConstObjCompIso]

end

end CategoryTheory.Limits
