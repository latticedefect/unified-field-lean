/-
Copyright (c) 2019 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `LinearAlgebra/FiniteDimensional/Lemmas.lean`, the declarations our pin
-- 0df444a lacks (rank-nullity `LinearMap.finrank_range_add_finrank_ker` over a ring with `HasRankNullity`; our pin has the name only for a division ring, so the general one is renamed `finrank_range_add_finrank_ker_of_hasRankNullity`), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

universe u v v'

open Cardinal Submodule Module Function

variable {K : Type u} {V : Type v}

namespace LinearMap

open Module

section Ring

variable [Ring K] [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup V] [Module K V]
  {V₂ : Type v'} [AddCommGroup V₂] [Module K V₂]

/-- Rank-nullity theorem: the dimensions of the kernel and the range of a linear map add up to
the dimension of the source space. -/
-- PORT: their name is `finrank_range_add_finrank_ker`, which our pin uses for the division-ring case
theorem finrank_range_add_finrank_ker_of_hasRankNullity [Module.Finite K V] (f : V →ₗ[K] V₂) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) = finrank K V := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

end Ring

end LinearMap
