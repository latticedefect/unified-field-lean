-- PORT: Mathlib 16edf57 `Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules`, a module newer than our pin (0df444a), as a shim.
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import WeilPortMathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules  -- PORT: was Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Backport.CategoryTheory.Generator.Basic  -- PORT: newer Mathlib lemmas
public import WeilPortMathlib.Logic.Equiv.Sigma  -- PORT: visible at 16edf57

/-!
# The category of sheaves of modules is Grothendieck abelian


-/

universe u

open CategoryTheory

namespace SheafOfModules

public instance {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where
  hasFilteredColimitsOfSize := ⟨fun _ ↦ ⟨fun _ ↦ inferInstance⟩⟩
  ab5OfSize := ⟨fun K _ _ ↦
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K⟩
  hasSeparator :=
    .of_adjunction (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj))

end SheafOfModules
