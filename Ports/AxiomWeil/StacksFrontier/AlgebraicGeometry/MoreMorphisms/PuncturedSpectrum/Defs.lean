module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksCore.Tactic.StacksAttribute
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
# The punctured spectrum of a local ring

The *punctured spectrum* of a local ring `A` is the open complement of the closed point in
`Spec A`, as an object of `(Spec (.of A)).Opens`, so that it carries an open subscheme structure.

## Main definitions

* `Stacks.puncturedSpectrum` is the open complement of the closed point in the spectrum of a
  local ring.

## Implementation notes

The closed point of `Spec A` is `IsLocalRing.closedPoint A`, and its singleton is closed because
the maximal ideal is maximal, so the complement is open with no Noetherian hypothesis.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing

universe u

namespace Stacks

/-- The punctured spectrum of a local ring, obtained by removing its unique closed point. -/
def puncturedSpectrum (A : Type u) [CommRing A] [IsLocalRing A] : (Spec (.of A)).Opens :=
  ⟨({IsLocalRing.closedPoint A} : Set (PrimeSpectrum A))ᶜ,
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
      (IsLocalRing.maximalIdeal.isMaximal A)).isOpen_compl⟩

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- A point lies in the punctured spectrum exactly when it is not the closed point. -/
theorem mem_puncturedSpectrum {x : PrimeSpectrum A} :
    x ∈ puncturedSpectrum A ↔ x ≠ IsLocalRing.closedPoint A :=
  Iff.rfl

/-- The closed point does not lie in the punctured spectrum. -/
theorem notMem_puncturedSpectrum_closedPoint :
    IsLocalRing.closedPoint A ∉ puncturedSpectrum A := by
  simp [mem_puncturedSpectrum]

end Stacks
