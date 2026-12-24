/-
Copyright (c) 2026 Snir Broshi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Snir Broshi
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Set.Card

/-!
# PORT: `Set.ncard_Ico`, from Mathlib newer than this repository's pin

From leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin), `Order/Interval/Set/Card.lean` lines 51-53,
in its `Preorder`, `LocallyFiniteOrder` sections; that file is not at our pin. Its `@[to_dual (reorder := a b)]`
attribute is left out (it generates the `Ioc` version, which the port does not use).
-/

public section

variable {α : Type*}

open Finset

section Preorder

variable [Preorder α]

section LocallyFiniteOrder

variable [LocallyFiniteOrder α]

theorem Set.ncard_Ico (a b : α) : (Set.Ico a b).ncard = #(Finset.Ico a b) := by
  simp [← Finset.coe_Ico]

end LocallyFiniteOrder

end Preorder
