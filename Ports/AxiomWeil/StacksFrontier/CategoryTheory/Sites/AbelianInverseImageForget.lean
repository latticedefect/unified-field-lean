module

public import StacksFrontier.CategoryTheory.Sites.AbelianSheafification
public import Mathlib.Data.Set.Card  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Pointwise  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Logic.Equiv.Sigma  -- PORT: visible at 16edf57
public import WeilPortMathlib.Attributes.Data.List.TFAE  -- PORT: 16edf57 simp tags
public import WeilPortMathlib.Attributes.Data.Set.Image  -- PORT: 16edf57 simp tags
public import WeilPortMathlib.Attributes.Order.CompleteLattice.Basic  -- PORT: 16edf57 simp tags

/-!
# The underlying map of sheaves of sets of the abelian inverse image comparison

The pullback of abelian sheaves along a cocontinuous functor is the pullback of sheaves of sets
with its group operations transported, and
`Stacks.Sites.AbelianPullback.cocontinuousAbelianInverseImageIso` is the resulting comparison of
the two descriptions.  That comparison is a composite of eight isomorphisms, seven of which are
built out of unitors, associators, the compatibility of `Functor.mapCommGrp` with composition, and
the two elementary comparisons `Stacks.Sites.AbelianPullback.sheafToPresheafInternalIso` and
`Stacks.Sites.AbelianPullback.precompInternalIso`, whose components are the identity on sections.
This file proves that on underlying sheaves of sets only the eighth factor, the sheafification
comparison `Stacks.Sites.AbelianPullback.sheafificationInternalIso`, survives.

## Main results

* `CategoryTheory.Sites.AbelianSheaf.externalSheaf_map_forget`: reading an internal commutative
  group in sheaves of sets as an abelian sheaf and then forgetting the addition returns the
  morphism one started from.
* `Stacks.Sites.AbelianPullback.sheafToPresheafInternalIso_inv_app_forget` and
  `Stacks.Sites.AbelianPullback.precompInternalIso_inv_app_forget`: the two elementary comparisons
  are the identity on underlying sheaves, respectively presheaves, of sets.
* `Stacks.Sites.AbelianPullback.cocontinuousAbelianInverseImageIso_hom_app_forget`: on underlying
  sheaves of sets the comparison of the two descriptions of the pullback of abelian sheaves is the
  sheafification comparison of the restricted presheaf.

## Implementation notes

The objects are kept in the form `G.obj (H.obj X)` rather than `(H ⋙ G).obj X`, which is what
the `dsimp only` pass arranges: the two spellings are identified only by comparing the functors
themselves, and here these differ by the content of the two elementary comparisons.

## References

* [Stacks Project, Tag 00XL](https://stacks.math.columbia.edu/tag/00XL)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Sites CategoryTheory.Sites.AbelianSheaf Opposite

universe u u₁ u₂ v₁ v₂

attribute [local instance] Stacks.Sites.AbelianPullback.cartesianSheafTypes
  Stacks.Sites.AbelianPullback.braidedSheafTypes
  Stacks.Sites.AbelianPullback.cartesianPresheafTypes
  Stacks.Sites.AbelianPullback.braidedPresheafTypes
  Stacks.Sites.AbelianPullback.braidedSheafToPresheafTypes

namespace CategoryTheory.Sites.AbelianSheaf

/-- Reading a morphism of internal commutative groups in sheaves of sets as a morphism of abelian
sheaves and then forgetting the addition gives back the morphism of sheaves of sets. -/
theorem externalSheaf_map_forget {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    {X Y : CommGrp (Sheaf J (Type u))} (f : X ⟶ Y) :
    (sheafCompose J (forget AddCommGrpCat.{u})).map ((externalSheaf J).map f) =
      f.hom.hom.hom := rfl

end CategoryTheory.Sites.AbelianSheaf

namespace Stacks.Sites.AbelianPullback

/-- Changing the braiding of a functor does not change the underlying morphism of the induced
isomorphism of functors on commutative group objects. -/
theorem mapCommGrpBraidedIso_forget {A : Type u₁} [Category.{v₁} A]
    [CartesianMonoidalCategory A] [BraidedCategory A] {B : Type u₂} [Category.{v₂} B]
    [CartesianMonoidalCategory B] [BraidedCategory B] (G : A ⥤ B) (b₁ b₂ : G.Braided)
    (X : CommGrp A) :
    ((mapCommGrpBraidedIso G b₁ b₂).hom.app X).hom.hom.hom = 𝟙 (G.obj X.X) := by
  obtain rfl : b₁ = b₂ := Subsingleton.elim _ _
  rfl

/-- Internalizing the group operations of the underlying presheaf of an abelian sheaf is the
identity on sections: the components of `sheafToPresheafInternalIso` have underlying morphism of
presheaves of sets the identity. -/
theorem sheafToPresheafInternalIso_inv_app_forget {D : Type u} [Category.{u} D]
    (K : GrothendieckTopology D) (X' : Sheaf K AddCommGrpCat.{u}) :
    ((sheafToPresheafInternalIso K).inv.app X').hom.hom.hom = 𝟙 _ :=
  (Category.comp_id _).trans <| (Category.comp_id _).trans <| Category.comp_id _

/-- Restricting an abelian presheaf along a functor is the identity on sections: the components of
`precompInternalIso` have underlying morphism of presheaves of sets the identity. -/
theorem precompInternalIso_inv_app_forget {C : Type u} [Category.{u} C] {D : Type u}
    [Category.{u} D] (G : C ⥤ D) (Q : D ⥤ AddCommGrpCat.{u}) :
    ((precompInternalIso G).inv.app Q).hom.hom.hom = 𝟙 _ := rfl

/-- A factor of a composite which is the identity may be dropped. -/
private theorem comp_eq_of_eq_id {Z : Type u₁} [Category.{v₁} Z] {a : Z} {f : a ⟶ a}
    (hf : f = 𝟙 a) {c : Z} (g : a ⟶ c) : f ≫ g = g :=
  Eq.trans (congrArg (fun k => k ≫ g) hf) (Category.id_comp g)

variable {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D]

/-- Restricting along `F.op` and sheafifying the underlying morphism of presheaves of sets of a
component of `sheafToPresheafInternalIso` gives the identity. -/
private theorem map_sheafToPresheafInternalIso_inv_app_forget (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [HasSheafify J (Type u)]
    (X' : Sheaf K AddCommGrpCat.{u}) :
    (presheafToSheaf J (Type u)).map
        (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).map
          (((sheafToPresheafInternalIso K).inv.app X').hom.hom.hom)) = 𝟙 _ :=
  Eq.trans (congrArg (fun k => (presheafToSheaf J (Type u)).map
      (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).map k))
      (sheafToPresheafInternalIso_inv_app_forget K X'))
    (Eq.trans (congrArg (fun k => (presheafToSheaf J (Type u)).map k)
        (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).map_id _))
      ((presheafToSheaf J (Type u)).map_id _))

/-- Sheafifying the underlying morphism of presheaves of sets of a component of
`precompInternalIso` gives the identity. -/
private theorem map_precompInternalIso_inv_app_forget (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [HasSheafify J (Type u)]
    (X' : Sheaf K AddCommGrpCat.{u}) :
    (presheafToSheaf J (Type u)).map
        (((precompInternalIso F.op).inv.app
          ((sheafToPresheaf K AddCommGrpCat.{u}).obj X')).hom.hom.hom) = 𝟙 _ :=
  Eq.trans (congrArg (fun k => (presheafToSheaf J (Type u)).map k)
      (precompInternalIso_inv_app_forget F.op _))
    ((presheafToSheaf J (Type u)).map_id _)

-- PORT: at our pin the kernel times out on the identity steps of
-- `cocontinuousAbelianInverseImageIso_hom_app_forget` taken at the concrete braidings
-- `Braided.ofChosenFiniteProducts`: it compares the `CommGrp` objects these build, which agree only
-- up to a propositional identity, by unfolding them. For arbitrary functors and braidings the
-- same steps are cheap; the theorem uses this instance of them.
private theorem forget_externalSheaf_mapCommGrp_steps (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) (U : Sheaf K (Type u) ⥤ (Dᵒᵖ ⥤ Type u))
    (V : (Dᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u)) (L : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u))
    [U.Braided] [V.Braided] [L.Braided] (b : (U ⋙ V ⋙ L).Braided)
    (M : CommGrp (Sheaf K (Type u))) {Z : Sheaf J (Type u)}
    (g : (sheafCompose J (forget AddCommGrpCat.{u})).obj
      ((externalSheaf J).obj (L.mapCommGrp.obj (V.mapCommGrp.obj (U.mapCommGrp.obj M)))) ⟶ Z) :
    (sheafCompose J (forget AddCommGrpCat.{u})).map ((externalSheaf J).map
        ((mapCommGrpBraidedIso (U ⋙ V ⋙ L) b (Functor.Braided.instComp U (V ⋙ L))).hom.app M)) ≫
      (sheafCompose J (forget AddCommGrpCat.{u})).map ((externalSheaf J).map
        ((Functor.mapCommGrpCompIso (F := U) (G := V ⋙ L)).hom.app M)) ≫
      (sheafCompose J (forget AddCommGrpCat.{u})).map ((externalSheaf J).map
        ((Functor.mapCommGrpCompIso (F := V) (G := L)).hom.app (U.mapCommGrp.obj M))) ≫ g =
      g := by
  simp only [externalSheaf_map_forget, mapCommGrpBraidedIso_forget,
    Functor.mapCommGrpCompIso_hom_app_hom_hom_hom]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))

-- PORT: at our pin the kernel times out (beyond 4000000 heartbeats) checking the original proof of
-- `cocontinuousAbelianInverseImageIso_hom_app_forget` at the concrete functors and braidings:
-- identifying the underlying sheaves of `externalSheaf J` at two `CommGrp` objects that agree only
-- up to a propositional identity, it first tries to identify the `CommGrp` objects themselves,
-- unfolding the concrete `Braided.ofChosenFiniteProducts` structures. This is that proof with the
-- definition of `cocontinuousAbelianInverseImageIso` written out and its sheafification functor,
-- braidings and comparison isomorphisms abstracted (the three `mapCommGrp` steps through the fully
-- generic `forget_externalSheaf_mapCommGrp_steps`, the `𝟙` of `hβ` on the plain underlying
-- presheaf); the theorem below is its instance at the concrete ingredients.
-- PORT: heartbeats (16edf57's elaboration is cheaper here; resource setting only)
set_option maxHeartbeats 4000000 in
private theorem forget_map_comparison_aux (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasSheafify J (Type u)] [HasWeakSheafify J AddCommGrpCat.{u}]
    (L : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u))
    [iU : (sheafToPresheaf K (Type u)).Braided]
    [iV : ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).Braided] [L.Braided]
    (b : (sheafToPresheaf K (Type u) ⋙ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op ⋙
      L).Braided)
    (α : sheafToPresheaf K AddCommGrpCat.{u} ⋙ presheafCommGrp ≅
      internalSheaf K ⋙ (sheafToPresheaf K (Type u)).mapCommGrp)
    (β : (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{u}).obj F.op ⋙ presheafCommGrp ≅
      presheafCommGrp ⋙ ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).mapCommGrp)
    (γ : presheafCommGrp ⋙ L.mapCommGrp ⋙ externalSheaf J ≅ presheafToSheaf J AddCommGrpCat.{u})
    (X' : Sheaf K AddCommGrpCat.{u})
    (hα : L.map (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).map ((α.inv.app X').hom.hom.hom)) = 𝟙 _)
    (hβ : L.map ((β.inv.app ((sheafToPresheaf K AddCommGrpCat.{u}).obj X')).hom.hom.hom) =
      𝟙 (L.obj (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).obj
        ((sheafToPresheaf K AddCommGrpCat.{u}).obj X' ⋙ forget AddCommGrpCat.{u})))) :
    (sheafCompose J (forget AddCommGrpCat.{u})).map
        ((Functor.isoWhiskerLeft (internalSheaf K) (Functor.isoWhiskerRight
            (mapCommGrpBraidedIso (sheafToPresheaf K (Type u) ⋙ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op ⋙ L) b
              (Functor.Braided.instComp (sheafToPresheaf K (Type u)) ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op ⋙ L)))
            (externalSheaf J)) ≪≫
          Functor.isoWhiskerLeft (internalSheaf K)
            (Functor.isoWhiskerRight Functor.mapCommGrpCompIso (externalSheaf J)) ≪≫
          Functor.isoWhiskerLeft (internalSheaf K ⋙ (sheafToPresheaf K (Type u)).mapCommGrp)
            (Functor.isoWhiskerRight Functor.mapCommGrpCompIso (externalSheaf J)) ≪≫
          (Functor.associator (internalSheaf K) (sheafToPresheaf K (Type u)).mapCommGrp
            (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).mapCommGrp ⋙ L.mapCommGrp ⋙ externalSheaf J)).symm ≪≫
          Functor.isoWhiskerRight α.symm (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).mapCommGrp ⋙ L.mapCommGrp ⋙ externalSheaf J) ≪≫
          Functor.associator (sheafToPresheaf K AddCommGrpCat.{u}) presheafCommGrp
            (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).mapCommGrp ⋙ L.mapCommGrp ⋙ externalSheaf J) ≪≫
          Functor.isoWhiskerLeft (sheafToPresheaf K AddCommGrpCat.{u})
            ((Functor.associator presheafCommGrp ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).mapCommGrp
                (L.mapCommGrp ⋙ externalSheaf J)).symm ≪≫
              Functor.isoWhiskerRight β.symm (L.mapCommGrp ⋙ externalSheaf J) ≪≫
              Functor.associator ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{u}).obj F.op)
                presheafCommGrp (L.mapCommGrp ⋙ externalSheaf J)) ≪≫
          Functor.isoWhiskerLeft (sheafToPresheaf K AddCommGrpCat.{u} ⋙
            (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{u}).obj F.op) γ).hom.app X') =
      (sheafCompose J (forget AddCommGrpCat.{u})).map (γ.hom.app (F.op ⋙ X'.obj)) := by
  dsimp only [Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.symm_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map]
  simp only [Functor.map_comp, Category.assoc]
  rw [forget_externalSheaf_mapCommGrp_steps J K]
  refine Eq.trans (comp_eq_of_eq_id
    ((sheafCompose J (forget AddCommGrpCat.{u})).map_id _) _) ?_
  refine Eq.trans (comp_eq_of_eq_id hα _) ?_
  refine Eq.trans (comp_eq_of_eq_id
    ((sheafCompose J (forget AddCommGrpCat.{u})).map_id _) _) ?_
  refine Eq.trans (comp_eq_of_eq_id
    ((sheafCompose J (forget AddCommGrpCat.{u})).map_id _) _) ?_
  refine Eq.trans (comp_eq_of_eq_id hβ _) ?_
  refine Eq.trans (comp_eq_of_eq_id
    ((sheafCompose J (forget AddCommGrpCat.{u})).map_id _) _) ?_
  rfl

/-- **On underlying sheaves of sets the comparison of the two descriptions of the pullback of
abelian sheaves along a cocontinuous functor is the sheafification comparison**
`sheafificationInternalIso` of the restricted presheaf. -/
theorem cocontinuousAbelianInverseImageIso_hom_app_forget (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasSheafify J (Type u)] [HasWeakSheafify J AddCommGrpCat.{u}]
    (X' : Sheaf K AddCommGrpCat.{u}) :
    (sheafCompose J (forget AddCommGrpCat.{u})).map
        ((cocontinuousAbelianInverseImageIso F J K).hom.app X') =
      (sheafCompose J (forget AddCommGrpCat.{u})).map
        ((sheafificationInternalIso J).hom.app (F.op ⋙ X'.obj)) := by
  -- PORT: the proof runs through `forget_map_comparison_aux` (kernel cost, see there)
  letI : (sheafToPresheaf K (Type u)).Braided := .ofChosenFiniteProducts _
  letI : ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj F.op).Braided := .ofChosenFiniteProducts _
  letI : (presheafToSheaf J (Type u)).Braided := .ofChosenFiniteProducts _
  exact forget_map_comparison_aux F J K (presheafToSheaf J (Type u))
    (.ofChosenFiniteProducts _) (sheafToPresheafInternalIso K) (precompInternalIso F.op)
    (sheafificationInternalIso J) X'
    (map_sheafToPresheafInternalIso_inv_app_forget F J K X')
    (map_precompInternalIso_inv_app_forget F J K X')

end Stacks.Sites.AbelianPullback

end
