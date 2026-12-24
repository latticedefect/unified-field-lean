import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCubic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEdgeControl

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Cross

theorem edge_control50 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) :
    EdgeControl β (41/50) (7/90) := by
  intro a ha U
  apply (label_error hβ (h.trans (by norm_num)) a ha U).trans
  apply le_trans _ (show (50:ℝ)/41 * (3/50 + (3/50)^2) ≤ 7/90 by norm_num)
  gcongr

theorem oct_four (δ : ℝ) :
    (∑ s ∈ oct.powerset, if 4 ≤ s.card then δ ^ s.card else 0) =
      (1 + δ)^12 - 1 - 12*δ - 66*δ^2 - 220*δ^3 := by
  have he : oct.powerset.filter (fun s => s.card = 3) = Finset.powersetCard 3 oct := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  have hx : (∑ s ∈ oct.powerset, if s.card = 3 then δ^3 else 0) = 220*δ^3 := by
    rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_powersetCard,
      show oct.card = 12 by decide, show Nat.choose 12 3 = 220 by decide, nsmul_eq_mul]
    norm_num
  have h (n : ℕ) : (if 4 ≤ n then δ ^ n else 0) =
      (if 3 ≤ n then δ ^ n else 0) - (if n = 3 then δ^3 else 0) := by
    by_cases h : n = 3
    · simp [h]
    · simp [h, show 3 ≤ n ↔ 4 ≤ n by omega]
  simp_rw [h, Finset.sum_sub_distrib, oct_tail, hx]

/-- Replace the full third layer, of size 220, by at most eight triangles. -/
theorem eight_triples {T : Finset (Finset E)} (ht : T.card ≤ 8) :
    (∑ s ∈ oct.powerset,
      if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ T) then (7/90 : ℝ)^s.card else 0) ≤ 1/40 := by
  let δ : ℝ := 7/90
  have he (s : Finset E) :
      (if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ T) then δ^s.card else 0) ≤
        (if 4 ≤ s.card then δ^s.card else 0) + (if s ∈ T then δ^3 else 0) := by
    have hδ : 0 ≤ δ := by unfold δ; norm_num
    by_cases h : 4 ≤ s.card
    · simp only [h, true_or, if_true]
      exact le_add_of_nonneg_right (by split <;> positivity)
    simp only [h, false_or, if_false, zero_add]
    by_cases hj : s.card = 3
    · simp [hj]
    simp only [hj, false_and, if_false]
    split <;> positivity
  have hi : (∑ s ∈ oct.powerset, if s ∈ T then δ^3 else 0) ≤ 8*δ^3 := by
    have hz : (oct.powerset.filter (fun s => s ∈ T)).card ≤ 8 :=
      (Finset.card_le_card (fun s hs => (Finset.mem_filter.mp hs).2)).trans ht
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by unfold δ; positivity)
  apply (Finset.sum_le_sum (fun s _ => he s)).trans
  rw [Finset.sum_add_distrib, oct_four]
  apply (add_le_add le_rfl hi).trans
  unfold δ
  norm_num

end R35.Cross
