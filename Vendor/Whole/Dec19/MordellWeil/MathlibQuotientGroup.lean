/-
Copyright (c) 2018 Kevin Buzzard, Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Patrick Massot
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `GroupTheory/QuotientGroup/Defs.lean`, the declaration
-- our pin 0df444a lacks: `QuotientGroup.map_injective_iff`, verbatim with its context lines.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

namespace QuotientGroup

variable {G H I M : Type*} [Group G] [Group H] [Monoid M] {N : Subgroup G}

variable (N) [nN : N.Normal]

@[to_additive]
theorem map_injective_iff (M : Subgroup H) [M.Normal] (f : G →* H) (h : N ≤ M.comap f) :
    Function.Injective (map N M f h) ↔ M.comap f ≤ N := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_map, Subgroup.map_eq_bot_iff, ker_mk']

end QuotientGroup
