/-
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.GroupTheory.Index

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `GroupTheory/Index.lean`, the declarations our pin
-- 0df444a lacks (`Subgroup.relIndex_mul_card` and its additive twin), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

namespace Subgroup

open Function

variable {G G' : Type*} [Group G] [Group G'] (H K L : Subgroup G)

@[to_additive relIndex_mul_card]
theorem relIndex_mul_card : H.relIndex K * Nat.card (H ⊓ K :) = Nat.card K := by
  simpa [mul_comm] using relIndex_inf_mul_relIndex ⊥ H K

end Subgroup
