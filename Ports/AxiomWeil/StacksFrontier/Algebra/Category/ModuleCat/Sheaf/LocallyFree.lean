module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import StacksCore.Tactic.StacksAttribute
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

/-!
# Locally free sheaves of modules

Stacks tags realised by Mathlib's locally free sheaves of modules, on an arbitrary site
(a ringed space `(X, O_X)` being the site `Opens X`).
-/

@[expose] public section

-- Tag 01C7: a locally free sheaf of modules is quasi-coherent.
add_to_stacks 01C7 "loc. free ⇒ qcoh" SheafOfModules.instIsQuasicoherentOfIsLocallyFree
add_to_stacks 01C7 "locally free data" SheafOfModules.IsLocallyFree.exists_isLocallyFreeData
add_to_stacks 01C7 "presentation, no rels" SheafOfModules.LocalGeneratorsData.quasiCoherentData
add_to_ega "0 5.4.1" SheafOfModules.LocalGeneratorsData.quasiCoherentData
add_to_ega "0 5.4.1" "loc. free ⇒ qcoh" SheafOfModules.instIsQuasicoherentOfIsLocallyFree
