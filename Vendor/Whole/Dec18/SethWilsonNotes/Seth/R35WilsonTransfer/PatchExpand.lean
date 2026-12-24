import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.Patch
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchFiber

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2

variable (P : Patch)

def fiber (S : Finset E) : Finset (Finset E) :=
  (P.edges.powerset.erase ∅).filter (fun s => s ∩ P.crossings = S)

theorem partition (f : Finset E → ℝ) :
    (∑ S ∈ P.masks, ∑ s ∈ P.fiber S, f s) = ∑ s ∈ P.edges.powerset.erase ∅, f s := by
  have hi (s : Finset E) (_ : s ∈ P.edges.powerset.erase ∅) : s ∩ P.crossings ∈ P.masks :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  exact Finset.sum_fiberwise_of_maps_to hi f

theorem expand (β : ℝ) {S : Finset E} (hm : S ∈ P.masks) (z : E → G) (g : V → G) :
    P.product β S z g - (if S = ∅ then 1 else 0) =
      ∑ s ∈ P.fiber S, ∏ e ∈ s, P.edge β z g e := by
  let T := P.edges.powerset.filter (fun s => s ∩ P.crossings = S)
  have hf : P.fiber S = T.erase ∅ := by
    ext s
    simp only [fiber, T, Finset.mem_filter, Finset.mem_erase, and_assoc]
  rw [product, ordinary, crossing_fiber P.sub (Finset.mem_powerset.mp hm), hf]
  by_cases hs : S = ∅
  · have he : ∅ ∈ T := by simp [T, hs]
    rw [if_pos hs, Finset.sum_erase_eq_sub he, Finset.prod_empty]
  · have he : ∅ ∉ T := by simp [T, Ne.symm hs]
    rw [if_neg hs, sub_zero, Finset.erase_eq_of_notMem he]

theorem kernel_expansion (β : ℝ) {S : Finset E} (hm : S ∈ P.masks) (z : E → G) :
    P.kernel β S z =
      ∑ s ∈ P.fiber S, ∫ g, ∏ e ∈ s, P.edge β z g e ∂vertexHaar := by
  let c : ℝ := if S = ∅ then 1 else 0
  have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
  have hi : Integrable (P.product β S z) vertexHaar :=
    ((P.continuous_product β S).comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj (s : Finset E) (_ : s ∈ P.fiber S) :
      Integrable (fun g => ∏ e ∈ s, P.edge β z g e) vertexHaar :=
    (P.continuous_term β z s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ hj]
  simp_rw [← P.expand β hm z]
  rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
  rfl

/-- The original leaf cancellation is inherited by factoring out all the coefficients. -/
theorem leaf (β : ℝ) (z : E → G) {s : Finset E} {e : E} {a : V} (he : e ∈ s)
    (hl : left e ≠ right e) (ha : left e = a ∨ right e = a)
    (h : ∀ f ∈ s, f ≠ e → left f ≠ a ∧ right f ≠ a) :
    (∫ g, ∏ e ∈ s, P.edge β z g e ∂vertexHaar) = 0 := by
  have heq (g : V → G) (f : E) :
      P.edge β z g f = P.coeff f * Cross.edge β 1 neutralFive z g f := by
    simp only [edge, Cross.edge, one_zpow, one_mul]
  simp_rw [heq, Finset.prod_mul_distrib, integral_const_mul,
    leaf_zero β 1 neutralFive z he hl ha h, mul_zero]

/-- Reassembly of all unweighted masks does not change the vacuum subtraction. -/
theorem recover (β : ℝ) (z : E → G) :
    (∑ S ∈ P.masks, P.kernel β S z) =
      (∫ g, ∏ e ∈ P.edges, (1 + P.edge β z g e) ∂vertexHaar) - 1 := by
  let Q : Patch := ⟨P.edges, ∅, P.coeff, P.valid, Finset.empty_subset _, P.bound⟩
  have he : Q.kernel β ∅ z = (∫ g, ∏ e ∈ P.edges, (1 + P.edge β z g e) ∂vertexHaar) - 1 := by
    simp [Q, kernel, product, ordinary, edge]
  have hf : Q.fiber ∅ = P.edges.powerset.erase ∅ := by simp [Q, fiber]
  rw [← he, Q.kernel_expansion β (by simp [Q, masks] : ∅ ∈ Q.masks), hf]
  exact (Finset.sum_congr rfl (fun S h => P.kernel_expansion β h z)).trans
    (P.partition (fun s => ∫ g, ∏ e ∈ s, P.edge β z g e ∂vertexHaar))

end R35.Cross.Patch
