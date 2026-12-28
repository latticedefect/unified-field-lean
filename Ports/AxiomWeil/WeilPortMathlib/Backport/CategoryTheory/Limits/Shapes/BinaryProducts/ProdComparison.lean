-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: that module is new at 16edf57; at our pin its contents are in `Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts`.
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
-- PORT-NAMES: CategoryTheory.Limits.map_braiding_hom_comp_prodComparison_assoc

@[expose] public section

universe v v₁ u u₁ u₂

open CategoryTheory

namespace CategoryTheory.Limits

open WalkingPair

variable {C : Type u} [Category.{v} C]

noncomputable section ProdComparison

universe w w' u₃

variable {D : Type u₂} [Category.{w} D]
variable (F : C ⥤ D) {A B : C}
variable [HasBinaryProduct A B]
variable [HasBinaryProduct (F.obj A) (F.obj B)]

-- PORT: 16edf57 (copied)
@[reassoc]
lemma map_braiding_hom_comp_prodComparison
    [HasBinaryProduct B A] [HasBinaryProduct (F.obj B) (F.obj A)] :
    F.map (prod.braiding _ _).hom ≫ prodComparison F A B  =
    prodComparison F B A ≫ (prod.braiding _ _).hom := by
  ext <;> simp [← Functor.map_comp]

end ProdComparison

end CategoryTheory.Limits
