module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup  -- PORT: visible at 16edf57
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas  -- PORT: visible at 16edf57
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.AlgebraicGeometry.StructureSheaf  -- PORT: 16edf57 reducibility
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
# The non-vanishing locus of a nonzero function on a reduced scheme

On a reduced scheme a global regular function whose non-vanishing locus is empty is zero, so
a nonzero function has a nonempty non-vanishing locus. Mathlib has the two halves of this —
`AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot` and
`TopologicalSpace.Opens.not_nonempty_iff_eq_bot` — but not the combination, which several
files in the algebraic-spaces development need.

This is a statement about schemes alone; it lives in `AlgebraicGeometry` rather than
`AlgebraicGeometry.Space`, and in a module of its own so that the files needing it do not
have to import each other's closures to get it.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The non-vanishing locus of a nonzero global regular function on a reduced scheme is
nonempty. -/
public theorem nonempty_basicOpen_of_ne_zero (Y : Scheme.{u}) [IsReduced Y] {r : Γ(Y, ⊤)}
    (hr : r ≠ 0) : ((Y.basicOpen r : Y.Opens) : Set Y).Nonempty := by
  by_contra hn
  exact hr (eq_zero_of_basicOpen_eq_bot r ((Opens.not_nonempty_iff_eq_bot _).mp hn))

end AlgebraicGeometry

end
