/-
Copyright (c) 2025 Michael Stoll, Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Floris van Doorn
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# PORT: `Finset.prod_mono_of_subset_of_le_one₀`, `Finset.prod_le_prod_of_subset_of_le_one₀`

Verbatim from leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin),
`Algebra/Order/BigOperators/GroupWithZero/Finset.lean` lines 112-123 and 130-133, in that file's
`CommMonoidWithZero`, `PosMulMono` sections. Our pin's file lacks them.
-/

public section

variable {ι R : Type*}

namespace Finset

section CommMonoidWithZero
variable [CommMonoidWithZero R]

section PosMulMono
variable [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f g : ι → R} {s t : Finset ι}

lemma prod_mono_of_subset_of_le_one₀ (h : s ⊆ t) (hg₀ : ∀ i ∈ t, 0 ≤ g i) (hgf : ∀ i ∈ s, g i ≤ f i)
    (hf : ∀ i ∈ t, i ∉ s → g i ≤ 1) :
    ∏ i ∈ t, g i ≤ ∏ i ∈ s, f i := by
  have := posMulMono_iff_mulPosMono.1 ‹PosMulMono R›
  classical
  calc
    ∏ i ∈ t, g i
    _ = ∏ i ∈ t \ s ∪ s, g i := by rw [sdiff_union_of_subset h]
    _ = (∏ i ∈ t \ s, g i) * ∏ i ∈ s, g i := prod_union sdiff_disjoint
    _ ≤ ∏ i ∈ s, g i :=
      -- PORT: their `prod_le_one₀` is our `Finset.prod_le_one`
      mul_le_of_le_one_left (prod_nonneg (by grind)) (prod_le_one (by grind) (by grind))
    _ ≤ ∏ i ∈ s, f i := by gcongr with i hi; exacts [fun i hi ↦ hg₀ _ <| h hi, hgf i hi]

lemma prod_le_prod_of_subset_of_le_one₀ (h : s ⊆ t) (hf₀ : ∀ i ∈ t, 0 ≤ f i)
    (hf : ∀ i ∈ t, i ∉ s → f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i :=
  prod_mono_of_subset_of_le_one₀ h hf₀ (by simp) hf

end PosMulMono

end CommMonoidWithZero

end Finset
