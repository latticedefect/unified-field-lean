import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold

set_option autoImplicit false

namespace R35.Cross

theorem sum_powers_le {ι : Type} (s : Finset ι) (f : ι → ℝ) {b p : ℝ} (hp : 1 ≤ p)
    (hn : ∀ i ∈ s, 0 ≤ f i) (hf : ∑ i ∈ s, f i ≤ b) :
    (∑ i ∈ s, f i ^ p) ≤ b ^ p := by
  have hb := (Finset.sum_nonneg hn).trans hf
  have he (x : ℝ) (hx : 0 ≤ x) : x ^ p = x ^ (p-1) * x := by
    simpa only [sub_add_cancel, Real.rpow_one] using
      Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp) zero_le_one
  calc
    _ ≤ ∑ i ∈ s, b ^ (p-1) * f i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [he _ (hn i hi)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn i hi)
        ((Finset.single_le_sum hn hi).trans hf) (sub_nonneg.mpr hp)) (hn i hi)
    _ ≤ _ := by
      rw [← Finset.mul_sum, he b hb]
      exact mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hb _)

end R35.Cross
