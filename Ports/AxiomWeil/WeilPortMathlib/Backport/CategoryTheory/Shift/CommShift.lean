-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Shift.CommShift` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Shift.CommShift
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
-- PORT-NAMES: CategoryTheory.Functor.CommShift.isoAdd_hom_app_assoc CategoryTheory.Functor.CommShift.isoAdd_inv_app_assoc

@[expose] public section

namespace CategoryTheory

namespace Functor

namespace CommShift

-- PORT: 16edf57 (copied) -- at 16edf57 `isoAdd_hom_app` and `isoAdd_inv_app` are `@[simp, reassoc]`;
-- our pin has `@[simp]`. The attribute generates `isoAdd_hom_app_assoc` and `isoAdd_inv_app_assoc`.
attribute [reassoc] isoAdd_hom_app isoAdd_inv_app

end CommShift

end Functor

end CategoryTheory
