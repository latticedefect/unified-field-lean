import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleSum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeafBound

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

namespace R35.Cross

local notation "G" => SUN 2

variable {β α δ : ℝ} {P : Pattern} {S : Finset E}

/-- Among the three-edge terms only actual triangular cycles need be paid for. -/
theorem kernel_triangle (h : EdgeControl β α δ) (hm : S ∈ P.masks) (z : E → G) :
    |kernel β α P S z| ≤ ∑ s ∈ terms P S,
      if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ triangles) then δ^s.card else 0 := by
  rw [kernel_expansion hm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun s hs => ?_
  split
  · have hn (g : V → G) : ‖∏ e ∈ s, edge β α P z g e‖ ≤ δ ^ s.card := by
      rw [Real.norm_eq_abs]
      exact prod_bound _ _ (fun e _ => h _ (P.labels_range e) _)
    have hi := norm_integral_le_of_norm_le_const (μ := vertexHaar) (ae_of_all _ hn)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at hi
  next hn3 =>
    obtain ⟨hn, hsub, _⟩ := (mem_terms P S s).mp hs
    have ho : s ⊆ oct :=
      Finset.Subset.trans hsub (Finset.Subset.trans (P.active_sub hm) P.edges_sub)
    have h4 := not_or.mp hn3
    by_cases ht : s.card = 3
    · obtain ⟨e, he, a, hl, ha, hf⟩ := triple_leaf ho ht (fun h => h4.2 ⟨ht,h⟩)
      rw [leaf_zero β α P z he hl ha hf, abs_zero]
    · obtain ⟨e, he, a, hl, ha, hf⟩ := small_leaf ho hn (by omega)
      rw [leaf_zero β α P z he hl ha hf, abs_zero]

theorem triangle_bound (P : Pattern) (h : EdgeControl β α (7/90)) :
    Bounded β α P (fun _ => 1/40) :=
  fun _ hm z => (kernel_triangle h hm z).trans (triangle_sum hm)

end R35.Cross
