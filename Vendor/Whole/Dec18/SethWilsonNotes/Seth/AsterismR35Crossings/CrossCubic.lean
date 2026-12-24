import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossExpansion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeaf

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Cross

private theorem oct_card : oct.card = 12 := by decide

private theorem layer (n : ℕ) (a : ℝ) :
    (∑ s ∈ oct.powerset, if s.card = n then a else 0) = (Nat.choose 12 n : ℝ) * a := by
  have he : oct.powerset.filter (fun s => s.card = n) = Finset.powersetCard n oct := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_powersetCard, oct_card, nsmul_eq_mul]

/-- All octahedron subgraphs with at least three edges, counted once each. -/
theorem oct_tail (δ : ℝ) :
    (∑ s ∈ oct.powerset, if 3 ≤ s.card then δ ^ s.card else 0) =
      (1 + δ)^12 - 1 - 12*δ - 66*δ^2 := by
  have ht : (∑ s ∈ oct.powerset, δ ^ s.card) = (1 + δ)^12 := by
    simpa only [Finset.prod_const, oct_card] using
      (Finset.prod_one_add (f := fun _ => δ) oct).symm
  have he (n : ℕ) : (if 3 ≤ n then δ ^ n else 0) = δ ^ n -
      (if n = 0 then 1 else 0) - (if n = 1 then δ else 0) - (if n = 2 then δ^2 else 0) := by
    by_cases h : 3 ≤ n
    · simp [h, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
    · have hn : n ≤ 2 := by omega
      interval_cases n <;> norm_num
  simp_rw [he, Finset.sum_sub_distrib, ht, layer]
  norm_num [show Nat.choose 12 2 = 66 by decide]

theorem cubic_sum {P : Pattern} {S : Finset E} (h : S ∈ P.masks) :
    (∑ s ∈ terms P S, if 3 ≤ s.card then (1/25 : ℝ)^s.card else 0) ≤ 1/40 := by
  have hsub : terms P S ⊆ oct.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.Subset.trans ((mem_terms P S s).mp hs).2.1
      (Finset.Subset.trans (P.active_sub h) P.edges_sub))
  apply le_trans _ ((oct_tail (1/25)).trans_le cubic_threshold)
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro s _ _
  split <;> positivity

end R35.Cross
