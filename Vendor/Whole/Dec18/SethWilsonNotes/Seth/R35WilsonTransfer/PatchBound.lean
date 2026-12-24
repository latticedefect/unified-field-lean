import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchExpand
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMoment

set_option autoImplicit false
set_option maxHeartbeats 320000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2

variable (P : Patch) {β : ℝ}

private theorem square_integrable (β : ℝ) (z : E → G) (e : E) :
    Integrable (fun g => P.edge β z g e ^ 2) vertexHaar := by
  have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
  have hf : Continuous (fun g => P.edge β z g e) := by
    simpa only [Function.comp_def] using (P.continuous_edge β e).comp hc
  exact (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Charge any two distinct edges by their second moments. All remaining
factors are bounded pointwise. No joint independence is needed. -/
theorem pair_bound (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) {s : Finset E}
    (hs : s ⊆ oct) (hn : 2 ≤ s.card) :
    |∫ g, ∏ e ∈ s, P.edge β z g e ∂vertexHaar| ≤ (7/90 : ℝ)^s.card / 4 := by
  let δ : ℝ := 7/90
  have hd : 0 ≤ δ := by unfold δ; norm_num
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hcard := Finset.card_erase_of_mem he
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (s.erase e).card by omega)
  let r := (s.erase e).erase f
  have hc : s.card = 2 + r.card := by
    unfold r
    rw [Finset.card_erase_of_mem hf, hcard]
    omega
  have hh (g : V → G) : ‖∏ j ∈ s, P.edge β z g j‖ ≤
      (P.edge β z g e ^ 2 + P.edge β z g f ^ 2) * (δ^r.card / 2) := by
    have hu := prod_bound r (P.edge β z g) (fun j _ => P.edge_bound hβ h z g j)
    rw [Real.norm_eq_abs, ← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase _ _ hf,
      ← mul_assoc, abs_mul]
    apply (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans
    rw [abs_mul]
    have hm (x y : ℝ) : |x| * |y| ≤ (x^2+y^2)/2 := by
      nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
    exact (mul_le_mul_of_nonneg_right (hm _ _) (pow_nonneg hd _)).trans_eq (by ring)
  have ha := P.square_integrable β z e
  have hb := P.square_integrable β z f
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((ha.add hb).mul_const _) (ae_of_all _ hh)).trans ?_
  erw [integral_mul_const, integral_add ha hb]
  apply (mul_le_mul_of_nonneg_right (add_le_add
    (P.edge_sq hβ h z (hs he)) (P.edge_sq hβ h z (hs (Finset.mem_erase.mp hf).2)))
      (show 0 ≤ δ^r.card / 2 by positivity)).trans_eq
  rw [hc, pow_add]
  unfold δ
  ring

def price (s : Finset E) : ℝ :=
  if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ triangles) then (7/90 : ℝ)^s.card else 0

def cost (S : Finset E) : ℝ := (∑ s ∈ P.fiber S, price s) / 4

theorem kernel_le (hβ : 0 ≤ β) (h : β ≤ 3/50) {S : Finset E} (hm : S ∈ P.masks)
    (z : E → G) : |P.kernel β S z| ≤ P.cost S := by
  rw [P.kernel_expansion β hm, cost, Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun s hs => ?_
  obtain ⟨hn, hs'⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hs).1
  have ho := Finset.Subset.trans (Finset.mem_powerset.mp hs') P.valid
  unfold price
  split
  · exact P.pair_bound hβ h z ho (by omega)
  next hn3 =>
    by_cases ht : s.card = 3
    · obtain ⟨e, he, a, hl, ha, hf⟩ := triple_leaf ho ht (fun h => hn3 (.inr ⟨ht,h⟩))
      rw [P.leaf β z he hl ha hf, abs_zero, zero_div]
    · obtain ⟨e, he, a, hl, ha, hf⟩ := small_leaf ho (Finset.nonempty_iff_ne_empty.mpr hn)
        (by omega)
      rw [P.leaf β z he hl ha hf, abs_zero, zero_div]

theorem total_cost : (∑ S ∈ P.masks, P.cost S) ≤ 1/160 := by
  have hsub : P.edges.powerset.erase ∅ ⊆ oct.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.Subset.trans
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2) P.valid)
  unfold cost
  rw [← Finset.sum_div, P.partition]
  have hh : (∑ s ∈ P.edges.powerset.erase ∅, price s) ≤ 1/40 := by
    apply le_trans _ (eight_triples triangles_le)
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro s _ _
    unfold price
    split <;> positivity
  linarith only [hh]

theorem joint_kernel (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) :
    (∑ S ∈ P.masks, |P.kernel β S z|) ≤ 1/160 :=
  (Finset.sum_le_sum (fun _ hS => P.kernel_le hβ h hS z)).trans P.total_cost

theorem full_kernel (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) :
    |full.kernel β ∅ z| ≤ 1/160 := by
  have he : full.masks = {∅} := by simp [masks, full]
  simpa only [he, Finset.sum_singleton] using full.joint_kernel hβ h z

end R35.Cross.Patch
