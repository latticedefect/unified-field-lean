module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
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

@[expose] public noncomputable section

/-!
# An equivalence of abelian categories induces an equivalence of derived categories

An exact functor between abelian categories with derived categories acts on them degreewise,
through `CategoryTheory.Functor.mapDerivedCategory`. This file records that this action is an
equivalence as soon as the functor itself is: the induced functor on cochain complexes is an
equivalence, it is induced on the quasi-isomorphisms, and hence it is a localized equivalence
for the localizations defining the derived categories.

## Main results

* `Stacks.Injectives.mapDerivedCategory_isEquivalence`: the degreewise action on derived
  categories of an additive equivalence of abelian categories is an equivalence.
-/

open CategoryTheory Limits

namespace Stacks.Injectives

/-- An additive equivalence of abelian categories with derived categories induces an equivalence
of those derived categories. -/
lemma mapDerivedCategory_isEquivalence {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (G : C ⥤ D) [G.Additive] [G.IsEquivalence] :
    G.mapDerivedCategory.IsEquivalence := by
  let : (G.mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence :=
    (G.asEquivalence.mapHomologicalComplex (ComplexShape.up ℤ)).isEquivalence_functor
  let : (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).functor.IsEquivalence :=
    inferInstanceAs (G.mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence
  let : (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).IsInduced := by
    refine ⟨?_⟩
    ext K L f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f G
  let : (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).IsLocalizedEquivalence :=
    LocalizerMorphism.isLocalizedEquivalence_of_isInduced _
  let : CatCommSq (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).functor DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)).isEquivalence
    DerivedCategory.Q DerivedCategory.Q _

end Stacks.Injectives
