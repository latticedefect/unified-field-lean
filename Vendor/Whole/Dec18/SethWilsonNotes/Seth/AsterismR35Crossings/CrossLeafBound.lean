import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCubic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossZero
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCoarse

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

variable {β α δ : ℝ} {P : Pattern} {S : Finset E}

/-- Expansion under the vertex integral with the vacuum removed exactly once. -/
theorem kernel_expansion (h : S ∈ P.masks) (z : E → G) :
    kernel β α P S z =
      ∑ s ∈ terms P S, ∫ g, ∏ e ∈ s, edge β α P z g e ∂vertexHaar := by
  let c : ℝ := if S = ∅ then 1 else 0
  have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
  have hi : Integrable (product β α P S z) vertexHaar :=
    ((continuous_product β α P S).comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj (s : Finset E) (_ : s ∈ terms P S) :
      Integrable (fun g => ∏ e ∈ s, edge β α P z g e) vertexHaar :=
    (continuous_term β α P z s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ hj]
  simp_rw [← expand_product h z]
  rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
  rfl

/-- The simple octahedral graph has no one- or two-edge cycles. After the
leaf cancellations the whole mask is bounded by a cubic-order finite sum. -/
theorem kernel_cubic (h : EdgeControl β α δ) (hm : S ∈ P.masks) (z : E → G) :
    |kernel β α P S z| ≤
      ∑ s ∈ terms P S, if 3 ≤ s.card then δ^s.card else 0 := by
  rw [kernel_expansion hm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun s hs => ?_
  split
  · have hn (g : V → G) : ‖∏ e ∈ s, edge β α P z g e‖ ≤ δ ^ s.card := by
      rw [Real.norm_eq_abs]
      exact prod_bound _ _ (fun e _ => h _ (P.labels_range e) _)
    have hi := norm_integral_le_of_norm_le_const (μ := vertexHaar) (ae_of_all _ hn)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at hi
  · obtain ⟨hn, hsub, _⟩ := (mem_terms P S s).mp hs
    have ho : s ⊆ oct :=
      Finset.Subset.trans hsub (Finset.Subset.trans (P.active_sub hm) P.edges_sub)
    obtain ⟨e, he, a, hl, ha, hf⟩ := small_leaf ho hn (by omega)
    rw [leaf_zero β α P z he hl ha hf, abs_zero]

theorem cubic_bound (P : Pattern) (h : EdgeControl β α (1/25)) :
    Bounded β α P (fun _ => 1/40) :=
  fun _ hm z => (kernel_cubic h hm z).trans (cubic_sum hm)

end R35.Cross
