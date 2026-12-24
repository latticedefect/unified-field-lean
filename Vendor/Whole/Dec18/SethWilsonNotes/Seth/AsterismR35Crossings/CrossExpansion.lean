import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3

namespace R35.Cross

private def allTerms (P : Pattern) (S : Finset E) : Finset (Finset E) :=
  (P.active S).powerset.filter (fun s => S ⊆ s)

/-- The surviving index set after subtracting the vacuum. Every selected crossing is mandatory. -/
def terms (P : Pattern) (S : Finset E) : Finset (Finset E) := (allTerms P S).erase ∅

theorem mem_terms (P : Pattern) (S s : Finset E) :
    s ∈ terms P S ↔ s.Nonempty ∧ s ⊆ P.active S ∧ S ⊆ s := by
  simp only [terms, allTerms, Finset.mem_erase, Finset.nonempty_iff_ne_empty,
    Finset.mem_filter, Finset.mem_powerset]

private theorem all_terms_sum {P : Pattern} {S : Finset E} (h : S ∈ P.masks) (f : E → ℝ) :
    (∏ e ∈ P.ordinary, (1 + f e)) * (∏ e ∈ S, f e) =
      ∑ s ∈ allTerms P S, ∏ e ∈ s, f e := by
  have hd := P.ordinary_disjoint h
  have he (s : Finset E) (hs : s ∈ P.ordinary.powerset) : (s ∪ S) \ S = s := by
    have hds := Finset.disjoint_left.mp hd
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun he => ⟨Or.inl he, hds (Finset.mem_powerset.mp hs he)⟩⟩
  rw [Finset.prod_one_add, Finset.sum_mul]
  refine Finset.sum_bij (fun s _ => s ∪ S) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hs)
        (Finset.Subset.refl _)), Finset.subset_union_right⟩
  · intro s hs t ht hst
    exact (he s hs).symm.trans ((congrArg (fun u => u \ S) hst).trans (he t ht))
  · intro t ht
    obtain ⟨ht', hst⟩ := Finset.mem_filter.mp ht
    refine ⟨t \ S, Finset.mem_powerset.mpr ?_, Finset.sdiff_union_of_subset hst⟩
    intro e he
    obtain ⟨het, hes⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (Finset.mem_powerset.mp ht' het)).resolve_right hes
  · intro s hs
    exact (Finset.prod_union (Disjoint.mono_left (Finset.mem_powerset.mp hs) hd)).symm

theorem expand_product {β α : ℝ} {P : Pattern} {S : Finset E} (h : S ∈ P.masks)
    (z : E → SUN 2) (g : V → SUN 2) :
    product β α P S z g - (if S = ∅ then 1 else 0) =
      ∑ s ∈ terms P S, ∏ e ∈ s, edge β α P z g e := by
  rw [product, all_terms_sum h, terms]
  by_cases hs : S = ∅
  · have he : ∅ ∈ allTerms P S := by simp [allTerms, hs]
    rw [if_pos hs, Finset.sum_erase_eq_sub he, Finset.prod_empty]
  · have he : ∅ ∉ allTerms P S := by simp [allTerms, hs]
    rw [if_neg hs, sub_zero, Finset.erase_eq_of_notMem he]

end R35.Cross
