module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.NumberTheory.RamificationInertia.Valuation  -- PORT: visible at 16edf57
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral  -- PORT: visible at 16edf57
public import Mathlib.RingTheory.Algebraic.Denominator  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearMapCompletion  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearTopology  -- PORT: visible at 16edf57
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Shift  -- PORT: visible at 16edf57
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.Combinatorics.Enumerative.Stirling  -- PORT: visible at 16edf57
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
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
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.ValuationSubring  -- PORT: 16edf57 reducibility

/-!
# The stalk of an isomorphism of `𝒪_X`-modules, as a linear equivalence

An isomorphism of sheaves of `𝒪_X`-modules on a scheme induces a bijection of stalks, and that
bijection is linear over the stalk of the structure sheaf. This module carries that one
construction.

It exists because the construction had been written twice, in two modules whose import closures
have no cheap common ancestor: taking either one's import into the other costs a hundred modules
or more for a one-line wrapper.
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence` is a common ancestor that
both already import, and it supplies every piece used here, so the canonical declaration
belongs just above it.

## Main definitions

* `Stacks.SheafOfModules.FlatShortExact.stalkLinearEquivOfIso` — the linear equivalence of stalks
  induced by an isomorphism of `𝒪_X`-modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.SheafOfModules.FlatShortExact

/-- The linear equivalence of stalks induced by an isomorphism of `𝒪_X`-modules: the stalk
functor carries an isomorphism to an isomorphism, and the induced map of stalks is linear over
the stalk of the structure sheaf. -/
public noncomputable def stalkLinearEquivOfIso {X : Scheme.{u}} {L M : X.Modules}
    (e : L ≅ M) (x : X) :
    letI := stalkModule (X := X.toRingedSpace) L x
    letI := stalkModule (X := X.toRingedSpace) M x
    abStalk L x ≃ₗ[X.presheaf.stalk x] abStalk M x := by
  letI := stalkModule (X := X.toRingedSpace) L x
  letI := stalkModule (X := X.toRingedSpace) M x
  exact LinearEquiv.ofBijective (stalkLinearMap (X := X.toRingedSpace) e.hom x)
    ((ConcreteCategory.isIso_iff_bijective
      ((TopCat.Presheaf.stalkFunctor Ab x).mapIso
        ((PresheafOfModules.toPresheaf (structureSheafRing X.toRingedSpace).obj).mapIso
          ((_root_.SheafOfModules.forget _).mapIso e))).hom).mp inferInstance)

end Stacks.SheafOfModules.FlatShortExact

end
