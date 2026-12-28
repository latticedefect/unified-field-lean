module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

/-!
# Extension of scalars on the ring itself

Extension of scalars along a ring map `φ : R →+* S` carries `R`, viewed as a module over itself,
to `S` viewed as a module over itself. The statement mentions only `ModuleCat.extendScalars`, so
it lives here rather than being restated in each development that needs it.

## Main results

* `RingHom.extendScalarsRingIso`: extension of scalars takes the source ring to the target ring.
-/

@[expose] public section

open CategoryTheory

universe u

namespace RingHom

/-- Extension of scalars along a ring map takes the source, viewed as a module over itself, to
the target. -/
def extendScalarsRingIso {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  let := φ.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

end RingHom

end
