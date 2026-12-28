-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Functor.Derived.RightDerived` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import WeilPortMathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves  -- PORT: 16edf57 import
public import WeilPortMathlib.Backport.CategoryTheory.Functor.KanExtension.Basic  -- PORT: newer Mathlib lemmas
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility

@[expose] public section

namespace CategoryTheory

namespace Functor

variable {C D H H' : Type _} [Category* C] [Category* D] [Category* H] [Category* H']
  (RF : D ⥤ H) {F : C ⥤ H} {L : C ⥤ D} (α : F ⟶ L ⋙ RF) (W : MorphismProperty C)

section

variable [L.IsLocalization W] [RF.IsRightDerivedFunctor α W]

-- PORT: 16edf57 (copied)
instance (G : H ⥤ H') [G.IsLeftAdjoint] :
    (RF ⋙ G).IsRightDerivedFunctor (whiskerRight α G ≫ (associator _ _ _).hom) W := by
  have : RF.IsLeftKanExtension α := by
    rwa [← isRightDerivedFunctor_iff_isLeftKanExtension _ _ W]
  rw [isRightDerivedFunctor_iff_isLeftKanExtension]
  infer_instance

end

end Functor

namespace LocalizerMorphism

variable {C₁ C₂ H₁ H₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Category* H₁] [Category* H₂] {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsLocalizedEquivalence] [Φ.functor.IsEquivalence]

-- PORT: 16edf57 (copied)
open CategoryTheory.Functor in
lemma isRightDerivedFunctor_iff_precomp
    (L₁ : C₁ ⥤ H₁) (L₂ : C₂ ⥤ H₂) [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
    (G : H₁ ⥤ H₂) (iso : Φ.functor ⋙ L₂ ≅ L₁ ⋙ G)
    {F₁ : C₁ ⥤ D} {RF₁ : H₁ ⥤ D} (α₁ : F₁ ⟶ L₁ ⋙ RF₁)
    {F₂ : C₂ ⥤ D} {RF₂ : H₂ ⥤ D} (α₂ : F₂ ⟶ L₂ ⋙ RF₂)
    (e₁ : Φ.functor ⋙ F₂ ≅ F₁)
    (e₂ : G ⋙ RF₂ ≅ RF₁)
    (h : α₁ = e₁.inv ≫ whiskerLeft Φ.functor α₂ ≫ (Functor.associator _ _ _).inv ≫
      whiskerRight iso.hom RF₂ ≫ (Functor.associator L₁ G RF₂).hom ≫
      whiskerLeft L₁ e₂.hom := by cat_disch) :
    RF₂.IsRightDerivedFunctor α₂ W₂ ↔ RF₁.IsRightDerivedFunctor α₁ W₁ := by
  have : CatCommSq Φ.functor L₁ L₂ G := ⟨iso⟩
  have := Φ.isEquivalence L₁ L₂ G
  simpa [Functor.isRightDerivedFunctor_iff_isLeftKanExtension] using
    isLeftKanExtension_iff_precomp_equivalence α₁ α₂ iso e₁.symm e₂

end LocalizerMorphism

end CategoryTheory
