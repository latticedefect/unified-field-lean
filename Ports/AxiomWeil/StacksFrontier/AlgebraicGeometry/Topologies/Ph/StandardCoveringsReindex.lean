module

public import StacksFrontier.AlgebraicGeometry.Topologies.Ph.StandardCoverings
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup  -- PORT: visible at 16edf57
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas  -- PORT: visible at 16edf57
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.AlgebraicGeometry.StructureSheaf  -- PORT: 16edf57 reducibility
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
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

/-!
# Reindexing a standard ph covering

The index type of a standard ph covering is finite but otherwise arbitrary, and in particular
its universe is unrelated to the universe of the schemes involved. This file records that the
notion is invariant under a bijection of index types, which is what moves a standard ph
covering into a prescribed index universe.

## Main results

* `AlgebraicGeometry.StandardPHCovering.reindex`: a standard ph covering stays one after
  reindexing its members along a bijection of index types.

## References

* [Stacks Project, Tag 0DBD](https://stacks.math.columbia.edu/tag/0DBD)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry

/-- Reindexing a standard ph covering along a bijection of index types gives a standard ph
covering. Since the index type is finite it is in bijection with `ULift (Fin n)` for a
suitable `n`, so this moves a standard ph covering into any prescribed index universe. -/
theorem StandardPHCovering.reindex {ι : Type v} {T : Scheme.{u}} [IsAffine T]
    {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ T} {ι' : Type w} (hf : StandardPHCovering f)
    (e : ι' ≃ ι) : StandardPHCovering (X := fun i => X (e i)) fun i => f (e i) := by
  have : Finite ι := hf.finite
  obtain ⟨U, g, j, hg, hg', hj, hcover, hcomp⟩ := hf.exists_presentation
  refine ⟨Finite.of_equiv ι e.symm, fun i => hf.isAffine (e i), U, g, fun i => j (e i), hg,
    hg', fun i => hj (e i), ?_, fun i => hcomp (e i)⟩
  rw [e.surjective.iUnion_comp fun i => Set.range (j i)]
  exact hcover

end AlgebraicGeometry

end
