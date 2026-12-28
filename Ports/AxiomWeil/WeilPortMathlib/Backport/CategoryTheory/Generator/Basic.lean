-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Generator.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Generator.Basic
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

universe w' w v₁ v₂ u₁ u₂

open CategoryTheory.Limits Opposite

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace ObjectProperty

variable {P : ObjectProperty C}

section Adjunction

-- PORT: 16edf57 (copied)
lemma IsSeparating.strictMap_leftAdjoint
    (hP : P.IsSeparating) {F : C ⥤ D} {G : D ⥤ C} [G.Faithful]
    (adj : F ⊣ G) :
    (P.strictMap F).IsSeparating :=
  fun Y Z f g h ↦ G.map_injective (hP _ _
    (fun X hX a ↦ (adj.homEquiv _ _).symm.injective (by
      simpa [adj.homEquiv_counit] using
        h _ (.mk X hX) (F.map a ≫ adj.counit.app Y))))

-- PORT: 16edf57 (copied)
lemma IsCoseparating.strictMap_rightAdjoint
    (hP : P.IsCoseparating) {F : C ⥤ D} {G : D ⥤ C} [G.Faithful]
    (adj : G ⊣ F) :
    (P.strictMap F).IsCoseparating :=
  fun Y Z f g h ↦ G.map_injective (hP _ _
    (fun X hX a ↦ (adj.homEquiv _ _).injective (by
      simpa [adj.homEquiv_unit] using
        h _ (.mk X hX) (adj.unit.app Z ≫ F.map a))))

end Adjunction

end ObjectProperty

section Adjunction

-- PORT: 16edf57 (copied)
lemma IsSeparator.leftAdjoint_obj {X : C} (hX : IsSeparator X)
    {F : C ⥤ D} {G : D ⥤ C} [G.Faithful] (adj : F ⊣ G) :
    IsSeparator (F.obj X) := by
  simpa using! hX.strictMap_leftAdjoint adj

-- PORT: 16edf57 (copied)
lemma IsCoseparator.rightAdjoint_obj {X : C} (hX : IsCoseparator X)
    {F : C ⥤ D} {G : D ⥤ C} [G.Faithful] (adj : G ⊣ F) :
    IsCoseparator (F.obj X) := by
  simpa using! hX.strictMap_rightAdjoint adj

end Adjunction

section HasGenerator

section Adjunction

-- PORT: 16edf57 (copied)
theorem HasSeparator.of_adjunction [HasSeparator C] {F : C ⥤ D} {G : D ⥤ C}
    [G.Faithful] (adj : F ⊣ G) : HasSeparator D :=
  ⟨_, (isSeparator_separator C).leftAdjoint_obj adj⟩

-- PORT: 16edf57 (copied)
theorem HasCoseparator.of_adjunction [HasCoseparator C] {F : C ⥤ D} {G : D ⥤ C}
    [G.Faithful] (adj : G ⊣ F) : HasCoseparator D :=
  ⟨_, (isCoseparator_coseparator C).rightAdjoint_obj adj⟩

end Adjunction

end HasGenerator

end CategoryTheory
