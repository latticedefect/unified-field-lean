/-
Copyright (c) 2020 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `Algebra/Group/Subgroup/Map.lean`, the declarations our pin
-- 0df444a lacks (`MonoidHom.subgroupComap_injective`, and `MonoidHom.submonoidComap_injective` from `Algebra/Group/Submonoid/Operations.lean` that its proof uses; with their additive twins), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

open Function

-- from `Algebra/Group/Submonoid/Operations.lean`
variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P] (S : Submonoid M)

namespace MonoidHom

@[to_additive]
lemma submonoidComap_injective (f : M →* N) (N' : Submonoid N) (hf : Injective f) :
    Injective (f.submonoidComap N') :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

end MonoidHom

-- from `Algebra/Group/Subgroup/Map.lean`
variable {G G' : Type*} [Group G] [Group G']

namespace MonoidHom

@[to_additive]
lemma subgroupComap_injective (f : G →* G') (H' : Subgroup G') (hf : Injective f) :
    Injective (f.subgroupComap H') :=
  f.submonoidComap_injective H'.toSubmonoid hf

end MonoidHom
