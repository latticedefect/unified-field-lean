module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import StacksFrontier.Homology.HomologyColimit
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

/-!
# Homology commutes with exact colimits

In an abelian category in which colimits of shape `J` are exact, the homology of short complexes
and the homology of homological complexes both commute with colimits of shape `J`.

## Main results

* `StacksDraft.HomologyColimits.preservesColimitsOfShape_homologyFunctor`: homology of
  homological complexes commutes with colimits of shape `J` when those colimits are exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace StacksDraft.HomologyColimits

section

variable {A : Type*} [Category A] [Abelian A]

/-- Homology of homological complexes commutes with colimits of shape `J` when colimits of shape
`J` are exact. -/
lemma preservesColimitsOfShape_homologyFunctor {J : Type*} [Category J]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor A c i) :=
  have := Stacks.HomologyColimit.preservesColimitsOfShape_shortComplexFunctor (A := A) (J := J) c i
  have :=
    Stacks.HomologyColimit.preservesColimitsOfShape_shortComplex_homologyFunctor (A := A) (J := J)
  preservesColimitsOfShape_of_natIso (HomologicalComplex.homologyFunctorIso A c i).symm

end

end StacksDraft.HomologyColimits

end
