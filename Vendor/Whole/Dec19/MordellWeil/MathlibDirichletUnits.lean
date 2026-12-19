/-
Copyright (c) 2023 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `NumberTheory/NumberField/Units/DirichletTheorem.lean`, the declarations our pin
-- 0df444a lacks (`instance : IsMulFG (𝓞 K)ˣ`; our pin has the instance `Monoid.FG (𝓞 K)ˣ` and no `IsMulFG`, so the instance is stated with our `Group.FG` and obtained from that one), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

open Module NumberField NumberField.InfinitePlace NumberField.Units

variable (K : Type*) [Field K]

namespace NumberField.Units

variable [NumberField K]

-- PORT: their
-- instance : IsMulFG (𝓞 K)ˣ :=
--   have : IsMulFG ((𝓞 K)ˣ ⧸ torsion K) :=
--     isAddFG_additive_iff.mp <| Module.Finite.iff_addGroup_fg.mp inferInstance
--   .of_subgroup_quotient (torsion K)
-- with `IsMulFG` ↦ `Group.FG`
instance : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance

end NumberField.Units
