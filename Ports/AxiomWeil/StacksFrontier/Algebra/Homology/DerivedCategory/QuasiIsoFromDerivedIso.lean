module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.Algebra.Homology.Additive  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.DerivedCategory.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomologicalComplex  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomotopyCategory.Shift  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomotopyCategory.SingleFunctors  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ComposableArrows.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.GradedObject  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Shift.SingleFunctors  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Triangulated.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

/-!
# Realizing an isomorphism of the derived category by a quasi-isomorphism

A bounded above complex of projectives is K-projective, so the localization functor
`DerivedCategory.Qh` is bijective on morphisms out of its image in the homotopy category, and the
homotopy category is a quotient of the category of complexes. Hence every isomorphism
`Q(P) ≅ Q(L)` of the derived category out of such a complex `P` is `Q` applied to an actual
quasi-isomorphism of complexes `P ⟶ L`.

## Main results

* `CochainComplex.exists_quasiIso_of_derived_iso`: an isomorphism `Q(P) ≅ Q(L)`, with `P` bounded
  above with projective terms, comes from a quasi-isomorphism `P ⟶ L`.
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex

/-- A morphism out of a bounded above complex of projectives is determined in the derived
category by a morphism of complexes: such a complex is K-projective, so the localization is
bijective on morphisms out of it, and the homotopy category is a quotient of the category of
complexes. Hence an isomorphism `Q(P) ≅ Q(L)` is induced by a quasi-isomorphism `P ⟶ L`. -/
public lemma exists_quasiIso_of_derived_iso
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (P L : CochainComplex C ℤ) (d : ℤ) [P.IsStrictlyLE d] [∀ i, Projective (P.X i)]
    (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj L) :
    ∃ π : P ⟶ L, QuasiIso π := by
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P d
  let ι := DerivedCategory.quotientCompQhIso C
  let e' : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj P ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj L :=
    ι.app P ≪≫ e ≪≫ (ι.app L).symm
  obtain ⟨f, hf⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L)).surjective e'.hom
  obtain ⟨π, hπ⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective f
  refine ⟨π, ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine (NatIso.isIso_map_iff ι π).1 ?_
  rw [show (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map π =
    DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map π) from rfl,
    hπ, hf]
  infer_instance

end CochainComplex

end
