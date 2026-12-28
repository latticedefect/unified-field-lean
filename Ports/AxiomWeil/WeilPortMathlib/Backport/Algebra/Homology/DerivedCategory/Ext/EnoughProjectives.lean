-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import WeilPortMathlib.Reducible.Algebra.Homology.Additive  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.DerivedCategory.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.DerivedCategory.SingleTriangle  -- PORT: 16edf57 reducibility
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
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

universe w v u

open CategoryTheory Category

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CategoryTheory

namespace Abelian.Ext

open DerivedCategory

-- PORT: 16edf57 (copied)
attribute [local instance] Ext.subsingleton_of_projective in
/-- For a short exact complex whose middle object is projective, the vanishing of
`Ext S.X₃ M 1` is equivalent to surjectivity of precomposition along `S.f` on `Ext⁰`. -/
lemma one_subsingleton_iff_of_projective [HasExt.{w} C] (X : C)
    (S : ShortComplex C) (S_exact : S.ShortExact) (proj : Projective S.X₂) :
    Subsingleton (Ext S.X₃ X 1) ↔
      Function.Surjective ((Ext.mk₀ S.f).precomp X (add_zero 0)) := by
  refine ⟨fun h x₁ ↦ Ext.contravariant_sequence_exact₁ S_exact _ x₁ (add_zero _)
    (by subsingleton), fun h ↦ subsingleton_of_forall_eq 0 (fun x₃ ↦ ?_)⟩
  obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ S_exact _ x₃
    (by subsingleton) (add_zero 1)
  obtain ⟨x₂, rfl⟩ := h x₁
  simp

end Abelian.Ext

end CategoryTheory
