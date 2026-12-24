import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchProfile

set_option autoImplicit false
set_option maxHeartbeats 300000

noncomputable section
namespace R35.Cross.Patch

theorem dst_four_margin {d : ℕ} (hd : 4 ≤ d) : 41/1000 ≤ dst d := by
  have hr : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 9/5 ≤ Real.sqrt ((d : ℝ) * (d + 1) / 6) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith
  have ht : (1 - 39/500 : ℝ) ^ (15 : ℕ) ≤
      (1 - 39/500 : ℝ) ^ ((18 : ℝ) - 1 - (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    push_cast
    linarith
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 39/500))
    ht (by norm_num) (by positivity))
  norm_num

/-- The denominator is at least 39/40 of its temporal part.
This stricter coefficient leaves the final normalized estimate at 2/5. -/
theorem mixed_margin (P : Patch) {A : Finset V} {d : ℕ} (hA : P.On A)
    (ha : A.card ≤ d) (hd : 3 ≤ d) :
    (∑ S ∈ P.masks, P.mixedCost S) ≤ 39/100 * dst d := by
  apply P.mixed_total.trans
  by_cases h : 6 ≤ d
  · linarith only [dst_lower h, P.variation_le]
  by_cases h4 : 4 ≤ d
  · have ht : variation P.edges.card ≤ 5/6 :=
      (variation_mono (P.missing_vertex hA (by omega))).trans (by norm_num [variation])
    linarith only [dst_four_margin h4, ht]
  have ht : variation P.edges.card ≤ 2/5 :=
    (variation_mono (P.three_edges hA (by omega))).trans (by norm_num [variation])
  linarith only [dst_three hd, ht]

end R35.Cross.Patch
