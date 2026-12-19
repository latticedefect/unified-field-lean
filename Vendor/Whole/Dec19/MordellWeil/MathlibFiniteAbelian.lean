/-
Copyright (c) 2022 Pierre-Alexandre Bazin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre-Alexandre Bazin
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `GroupTheory/FiniteAbelian/Basic.lean`, the declarations our pin
-- 0df444a lacks (`AddCommGroup.isAddFG_addSubgroup`, `CommGroup.isMulFG_subgroup`: subgroups of finitely generated commutative groups are finitely generated; their classes `IsAddFG`/`IsMulFG` are our `AddGroup.FG`/`Group.FG`, and the proofs are redone with our API), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

universe u

variable (G : Type u)

namespace AddCommGroup

variable [AddCommGroup G]

variable {G} in
/-- A subgroup of a finitely generated commutative additive group is finitely generated, since `ℤ`
is a Noetherian ring. -/
-- PORT: their `instance isAddFG_addSubgroup [IsAddFG G] {H : AddSubgroup G} : IsAddFG H :=
--   H.fg_toIntSubmodule_iff.mp .of_finite`, with `IsAddFG` ↦ `AddGroup.FG`
instance isAddFG_addSubgroup [AddGroup.FG G] {H : AddSubgroup G} : AddGroup.FG H :=
  Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H)))

end AddCommGroup

namespace CommGroup

variable {G} in
/-- A subgroup of a finitely generated commutative group is finitely generated, since `ℤ` is a
Noetherian ring. -/
@[to_additive existing]
-- PORT: their `instance isMulFG_subgroup [CommGroup G] [IsMulFG G] {H : Subgroup G} : IsMulFG H :=
--   H.fg_iff_add_fg.mpr inferInstance`, with `IsMulFG` ↦ `Group.FG`
instance isMulFG_subgroup [CommGroup G] [Group.FG G] {H : Subgroup G} : Group.FG H :=
  (Group.fg_iff_subgroup_fg H).mpr ((Subgroup.fg_iff_add_fg H).mpr
    ((AddGroup.fg_iff_addSubgroup_fg _).mp inferInstance))

end CommGroup
