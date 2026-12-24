/-
Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Lutz
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# PORT: `IntermediateField.adjoin_simple_add_algebraMap`, from Mathlib newer than this repository's pin

Verbatim from leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin),
`FieldTheory/IntermediateField/Adjoin/Basic.lean` lines 257-265, in that file's `AdjoinDef` section. Our pin's file
lacks it.
-/

@[expose] public section

open Module Polynomial

namespace IntermediateField

section AdjoinDef

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]

open Set CompleteLattice

/-- Adjoining `x + algebraMap F E y`, where `y` lies in the base field, yields the same simple
extension as adjoining `x`. -/
theorem adjoin_simple_add_algebraMap (x : E) (y : F) : F⟮x + algebraMap F E y⟯ = F⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact add_mem (mem_adjoin_simple_self F x) (algebraMap_mem _ y)
  · rw [adjoin_simple_le_iff]
    convert IntermediateField.sub_mem _ (mem_adjoin_simple_self F _) (algebraMap_mem _ y)
    rw [eq_sub_iff_add_eq]

end AdjoinDef

end IntermediateField
