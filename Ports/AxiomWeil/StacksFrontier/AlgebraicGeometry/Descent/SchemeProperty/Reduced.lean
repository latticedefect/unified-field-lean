module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Basic
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
import StacksCore.Tactic.EgaSgaAttribute
public import Mathlib.NumberTheory.RamificationInertia.Valuation  -- PORT: visible at 16edf57
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral  -- PORT: visible at 16edf57
public import Mathlib.RingTheory.Algebraic.Denominator  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearMapCompletion  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearTopology  -- PORT: visible at 16edf57
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Shift  -- PORT: visible at 16edf57
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.Combinatorics.Enumerative.Stirling  -- PORT: visible at 16edf57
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
public import WeilPortMathlib.Reducible.RingTheory.Valuation.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.ValuationSubring  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Logic.Equiv.Sigma  -- PORT: visible at 16edf57

/-!
# Descent of reducedness along flat surjective morphisms

A reduced source of a flat surjective morphism of schemes has reduced target.

## Main results

* `AlgebraicGeometry.isReduced_of_flat_of_surjective` shows that reducedness descends
  along flat surjective morphisms of schemes.

## Implementation notes

Reducedness, flatness, and surjectivity are expressed by Mathlib's corresponding
typeclasses on schemes and scheme morphisms. Reducedness of the target is checked stalkwise;
at a point of the target, surjectivity supplies a preimage, and the induced map on stalks is
a flat local homomorphism of local rings, hence faithfully flat by
`Module.FaithfullyFlat.of_flat_of_isLocalHom`. Reducedness then descends along that map by
`RingHom.FaithfullyFlat.isReduced`.

## References

* [Stacks Project, Tag 06QM](https://stacks.math.columbia.edu/tag/06QM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The target of a flat surjective morphism of schemes with reduced source is reduced. -/
@[stacks 06QM, sga "3 VIB 2.1.2" "partial"]
lemma isReduced_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [Surjective f] [IsReduced X] : IsReduced Y := by
  refine @isReduced_of_isReduced_stalk Y (fun y => ?_)
  obtain ⟨x, rfl⟩ := f.surjective y
  have hff : (f.stalkMap x).hom.FaithfullyFlat := by
    let : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    have : Module.Flat (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      Flat.stalkMap f x
    have : IsLocalHom
        (algebraMap (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact hff.isReduced

end AlgebraicGeometry
