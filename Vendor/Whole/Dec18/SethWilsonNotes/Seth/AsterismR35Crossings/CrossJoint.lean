import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleSum

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Cross

/-- The selected crossings are recovered from a nonempty expansion term. -/
theorem terms_fibre (P : Pattern) {S : Finset E} (hm : S ∈ P.masks) :
    terms P S = (P.edges.powerset.erase ∅).filter (fun s => s ∩ P.io = S) := by
  ext s
  simp only [mem_terms, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hn, ha, hs⟩
    refine ⟨⟨hn, Finset.Subset.trans ha (P.active_sub hm)⟩, ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨ht, hi⟩ := Finset.mem_inter.mp he
      exact (Finset.mem_union.mp (ha ht)).resolve_left (fun h => (Finset.mem_sdiff.mp h).2 hi)
    · intro he
      exact Finset.mem_inter.mpr ⟨hs he, Finset.mem_powerset.mp hm he⟩
  · rintro ⟨⟨hn, hs⟩, rfl⟩
    refine ⟨hn, ?_, Finset.inter_subset_left⟩
    intro e he
    apply Finset.mem_union.mpr
    by_cases hi : e ∈ P.io
    · exact Or.inr (Finset.mem_inter.mpr ⟨he, hi⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hs he, hi⟩)

/-- Counting by masks partitions all nonempty subgraphs exactly once. -/
theorem mask_partition (P : Pattern) (f : Finset E → ℝ) :
    (∑ S ∈ P.masks, ∑ s ∈ terms P S, f s) = ∑ s ∈ P.edges.powerset.erase ∅, f s := by
  have hi (s : Finset E) (_ : s ∈ P.edges.powerset.erase ∅) : s ∩ P.io ∈ P.masks :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  rw [← Finset.sum_fiberwise_of_maps_to hi f]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [terms_fibre P hS]

/-- One total envelope for every mask together, including the empty selection. -/
theorem joint_sum (P : Pattern) :
    (∑ S ∈ P.masks, ∑ s ∈ terms P S,
      if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ triangles) then (7/90 : ℝ)^s.card else 0) ≤ 1/40 := by
  have hsub : P.edges.powerset.erase ∅ ⊆ oct.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.Subset.trans
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2) P.edges_sub)
  rw [mask_partition]
  apply le_trans _ (eight_triples triangles_le)
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro s _ _
  split <;> positivity

end R35.Cross
