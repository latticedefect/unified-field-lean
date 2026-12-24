/-
Copyright (c) 2024 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import Mathlib.NumberTheory.NumberField.House

/-!
# PORT: `NumberField.house_pow`, from Mathlib newer than this repository's pin

Verbatim from leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin),
`NumberTheory/NumberField/House.lean` lines 61-65. Our pin has only `house_pow_le`.
-/

@[expose] public section

variable {K : Type*} [Field K] [NumberField K]

namespace NumberField

open Module.Free Module canonicalEmbedding Matrix Finset

theorem house_pow (α : K) (i : ℕ) : house (α ^ i) = house α ^ i := by
  simp_rw [house_eq_sup', map_pow, nnnorm_pow]
  rw [← Function.comp_def (· ^ i),
    ← Finset.apply_sup'_eq_sup'_comp _ _ fun _ _ ↦ (pow_left_mono (M := NNReal) i).map_max,
    NNReal.coe_pow]

end NumberField
