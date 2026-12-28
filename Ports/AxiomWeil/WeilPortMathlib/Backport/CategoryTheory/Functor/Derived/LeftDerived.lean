-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Functor.Derived.LeftDerived` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import WeilPortMathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves  -- PORT: 16edf57 import
public import WeilPortMathlib.Backport.CategoryTheory.Functor.KanExtension.Basic  -- PORT: newer Mathlib lemmas
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility

@[expose] public section

namespace CategoryTheory

namespace Functor

variable {C D H H' : Type _} [Category* C] [Category* D] [Category* H] [Category* H']
  (LF : D ⥤ H) {F : C ⥤ H} {L : C ⥤ D} (α : L ⋙ LF ⟶ F) (W : MorphismProperty C)

section

variable [L.IsLocalization W] [LF.IsLeftDerivedFunctor α W]

-- PORT: 16edf57 (copied)
instance (G : H ⥤ H') [G.IsRightAdjoint] :
    (LF ⋙ G).IsLeftDerivedFunctor ((associator _ _ _).inv ≫ whiskerRight α G) W := by
  have : LF.IsRightKanExtension α := by
    rwa [← isLeftDerivedFunctor_iff_isRightKanExtension _ _ W]
  rw [isLeftDerivedFunctor_iff_isRightKanExtension]
  infer_instance

end

end Functor

namespace LocalizerMorphism

variable {C₁ C₂ H₁ H₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Category* H₁] [Category* H₂] {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsLocalizedEquivalence] [Φ.functor.IsEquivalence]

-- PORT: 16edf57 (copied)
open CategoryTheory.Functor in
lemma isLeftDerivedFunctor_iff_precomp
    (L₁ : C₁ ⥤ H₁) (L₂ : C₂ ⥤ H₂) [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
    (G : H₁ ⥤ H₂) (iso : Φ.functor ⋙ L₂ ≅ L₁ ⋙ G)
    {F₁ : C₁ ⥤ D} {LF₁ : H₁ ⥤ D} (α₁ : L₁ ⋙ LF₁ ⟶ F₁)
    {F₂ : C₂ ⥤ D} {LF₂ : H₂ ⥤ D} (α₂ : L₂ ⋙ LF₂ ⟶ F₂)
    (e₁ : Φ.functor ⋙ F₂ ≅ F₁)
    (e₂ : G ⋙ LF₂ ≅ LF₁)
    (h : α₁ = whiskerLeft L₁ e₂.inv ≫ (associator _ _ _).inv ≫
      whiskerRight iso.inv LF₂ ≫ (associator _ _ _).hom ≫
      whiskerLeft Φ.functor α₂ ≫ e₁.hom := by cat_disch) :
    LF₂.IsLeftDerivedFunctor α₂ W₂ ↔ LF₁.IsLeftDerivedFunctor α₁ W₁ := by
  have : CatCommSq Φ.functor L₁ L₂ G := ⟨iso⟩
  have := Φ.isEquivalence L₁ L₂ G
  simpa only [Functor.isLeftDerivedFunctor_iff_isRightKanExtension] using
    isRightKanExtension_iff_precomp_equivalence α₁ α₂ iso e₁.symm e₂

end LocalizerMorphism

end CategoryTheory
