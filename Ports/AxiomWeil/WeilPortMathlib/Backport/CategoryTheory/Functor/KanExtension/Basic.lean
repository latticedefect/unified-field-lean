-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Functor.KanExtension.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility

set_option backward.defeqAttrib.useBackward true

@[expose] public section

namespace CategoryTheory

open Category Limits

namespace Functor

variable {C C' H H' D D' : Type*} [Category* C] [Category* C']
  [Category* H] [Category* H'] [Category* D] [Category* D']

-- PORT: 16edf57 (copied) -- at 16edf57 the classes carry `@[mk_iff]`; the attribute is added here,
-- which generates `Functor.isRightKanExtension_iff` and `Functor.isLeftKanExtension_iff`.
attribute [mk_iff] IsRightKanExtension IsLeftKanExtension
-- PORT-NAMES: CategoryTheory.Functor.isRightKanExtension_iff CategoryTheory.Functor.isLeftKanExtension_iff
-- PORT: at 16edf57 `RightExtension.mk` and `LeftExtension.mk` are also `@[implicit_reducible]`;
-- that comes from the import `WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Basic`.

section

variable (L : C ⥤ D) (F : C ⥤ H) (G : H ⥤ D')

-- PORT: 16edf57 (copied)
instance [G.IsEquivalence] : (LeftExtension.postcompose₂ L F G).IsEquivalence := by
  apply +allowSynthFailures StructuredArrow.isEquivalenceMap₂
  rw [NatTrans.isIso_iff_isIso_app]
  intro
  infer_instance

-- PORT: 16edf57 (copied)
instance [G.IsEquivalence] : (RightExtension.postcompose₂ L F G).IsEquivalence := by
  apply +allowSynthFailures CostructuredArrow.isEquivalenceMap₂
  rw [NatTrans.isIso_iff_isIso_app]
  intro
  infer_instance

end

section postcompose₂

variable (F' : D ⥤ H) {L : C ⥤ D} {F : C ⥤ H}

-- PORT: 16edf57 (copied)
-- Note: the forward direction of this lemma becomes an instance if we import
-- the file `Mathlib/CategoryTheory/Functor/KanExtension/PreservesAdjunction.lean`
set_option backward.isDefEq.respectTransparency false in
lemma isLeftKanExtension_postcompose₂_iff
    (α : F ⟶ L ⋙ F') (G : H ⥤ H') [G.IsEquivalence] :
    (F' ⋙ G).IsLeftKanExtension (whiskerRight α G ≫ (Functor.associator _ _ _).hom) ↔
    F'.IsLeftKanExtension α := by
  simp only [isLeftKanExtension_iff]
  refine Equiv.nonempty_congr ((IsInitial.equivOfIso ?_).trans
    (IsInitial.isInitialIffObj (LeftExtension.postcompose₂ L F G) (LeftExtension.mk _ α)).symm)
  exact StructuredArrow.isoMk (Iso.refl _)

-- PORT: 16edf57 (copied)
-- Note: the forward direction of this lemma becomes an instance if we import
-- the file `Mathlib/CategoryTheory/Functor/KanExtension/PreservesAdjunction.lean`
set_option backward.isDefEq.respectTransparency false in
lemma isRightKanExtension_postcompose₂_iff
    (β : L ⋙ F' ⟶ F) (G : H ⥤ H') [G.IsEquivalence] :
    (F' ⋙ G).IsRightKanExtension ((associator _ _ _).inv ≫ whiskerRight β G) ↔
    F'.IsRightKanExtension β := by
  simp only [isRightKanExtension_iff]
  refine Equiv.nonempty_congr ((IsTerminal.equivOfIso ?_).trans
    ((IsTerminal.isTerminalIffObj (RightExtension.postcompose₂ L F G)
      (RightExtension.mk _ β))).symm)
  exact CostructuredArrow.isoMk (Iso.refl _)

end postcompose₂

-- PORT: 16edf57 (copied)
lemma isLeftKanExtension_iff_precomp_equivalence
    {F₁' : D ⥤ H} {L₁ : C ⥤ D} {F₁ : C ⥤ H} (α₁ : F₁ ⟶ L₁ ⋙ F₁')
    {F₂' : D' ⥤ H} {L₂ : C' ⥤ D'} {F₂ : C' ⥤ H} (α₂ : F₂ ⟶ L₂ ⋙ F₂')
    {G : C ⥤ C'} {G' : D ⥤ D'} [G.IsEquivalence] [G'.IsEquivalence]
    (iso : G ⋙ L₂ ≅ L₁ ⋙ G') (e : F₁ ≅ G ⋙ F₂) (e' : G' ⋙ F₂' ≅ F₁')
    (h : α₁ = e.hom ≫ whiskerLeft G α₂ ≫ (associator _ _ _).inv ≫
      whiskerRight iso.hom F₂' ≫ (associator _ _ _).hom ≫
      whiskerLeft L₁ e'.hom := by cat_disch) :
    F₂'.IsLeftKanExtension α₂ ↔ F₁'.IsLeftKanExtension α₁ := by
  simp only [isLeftKanExtension_iff]
  let Φ : L₂.LeftExtension F₂ ⥤ L₁.LeftExtension F₁ :=
    StructuredArrow.map₂ (F := (whiskeringLeft _ _ _).obj G')
      (G := (whiskeringLeft _ _ _).obj G) e.hom
        ((whiskeringLeft C D' H).mapIso iso).hom
  exact Equiv.nonempty_congr ((IsInitial.isInitialIffObj Φ _).trans
    (IsInitial.equivOfIso (StructuredArrow.isoMk e')))

-- PORT: 16edf57 (copied)
lemma isRightKanExtension_iff_precomp_equivalence
    {F₁' : D ⥤ H} {L₁ : C ⥤ D} {F₁ : C ⥤ H} (α₁ : L₁ ⋙ F₁' ⟶ F₁)
    {F₂' : D' ⥤ H} {L₂ : C' ⥤ D'} {F₂ : C' ⥤ H} (α₂ : L₂ ⋙ F₂' ⟶ F₂)
    {G : C ⥤ C'} {G' : D ⥤ D'} [G.IsEquivalence] [G'.IsEquivalence]
    (iso : G ⋙ L₂ ≅ L₁ ⋙ G') (e : F₁ ≅ G ⋙ F₂) (e' : G' ⋙ F₂' ≅ F₁')
    (h : α₁ = whiskerLeft L₁ e'.inv ≫ (associator _ _ _).inv ≫ whiskerRight iso.inv _ ≫
      (associator _ _ _).hom ≫ whiskerLeft G α₂ ≫ e.inv := by cat_disch) :
    F₂'.IsRightKanExtension α₂ ↔ F₁'.IsRightKanExtension α₁ := by
  simp only [isRightKanExtension_iff]
  let Φ : L₂.RightExtension F₂ ⥤ L₁.RightExtension F₁ :=
    CostructuredArrow.map₂ (F := (whiskeringLeft _ _ _).obj G')
      (G := (whiskeringLeft _ _ _).obj G)
      ((whiskeringLeft C D' H).mapIso iso).inv e.inv
  exact Equiv.nonempty_congr ((IsTerminal.isTerminalIffObj Φ _).trans
    (IsTerminal.equivOfIso (CostructuredArrow.isoMk e'.symm).symm))

end Functor

end CategoryTheory
