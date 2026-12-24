import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriples
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossQuartic

set_option autoImplicit false

namespace R35.Cross

theorem triangle_sum {P : Pattern} {S : Finset E} (h : S ∈ P.masks) :
    (∑ s ∈ terms P S,
      if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ triangles) then (7/90 : ℝ)^s.card else 0) ≤ 1/40 := by
  have hsub : terms P S ⊆ oct.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.Subset.trans ((mem_terms P S s).mp hs).2.1
      (Finset.Subset.trans (P.active_sub h) P.edges_sub))
  apply le_trans _ (eight_triples triangles_le)
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro s _ _
  split <;> positivity

end R35.Cross
