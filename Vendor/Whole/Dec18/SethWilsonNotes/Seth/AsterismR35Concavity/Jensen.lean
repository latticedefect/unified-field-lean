import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Full
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Block

set_option autoImplicit false

namespace R35

/-- A nonnegative pointwise bound passes to weighted power means when
conjugating it by the p-th power gives a concave function. -/
theorem weighted_lp_le {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (B : ℝ → ℝ)
    (p : ℝ) (hp : 0 < p) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) (hB : ∀ t : ℝ, 0 ≤ B t)
    (h : ∀ i ∈ s, y i ≤ B (x i))
    (hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => B (t ^ (1 / p)) ^ p)) :
    (∑ i ∈ s, w i * y i ^ p) ^ (1 / p) ≤ B ((∑ i ∈ s, w i * x i ^ p) ^ (1 / p)) := by
  have hj := hc.le_map_sum (p := fun i => x i ^ p) hw hs
    (fun i hi => Real.rpow_nonneg (hx i hi) _)
  simp only [smul_eq_mul] at hj
  have hsum : 0 ≤ ∑ i ∈ s, w i * y i ^ p :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hy i hi) _)
  have hpow : ∑ i ∈ s, w i * y i ^ p ≤ B ((∑ i ∈ s, w i * x i ^ p) ^ (1 / p)) ^ p := by
    refine le_trans (Finset.sum_le_sum ?_) hj
    intro i hi
    rw [one_div, Real.rpow_rpow_inv (hx i hi) hp.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy i hi) (h i hi) hp.le) (hw i hi)
  have hr := Real.rpow_le_rpow hsum hpow (one_div_pos.mpr hp).le
  rw [one_div, Real.rpow_rpow_inv (hB _) hp.ne'] at hr
  simpa only [one_div] using hr

/-- The finite weighted 2×2 estimate with only the first entry varying. -/
theorem block_lp_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (b c d p : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 2 ≤ p) :
    (∑ i ∈ s, w i * block (a i) b c d ^ p) ^ (1 / p) ≤
      Real.sqrt (profile (block 0 b c d) (min b c)
        (((∑ i ∈ s, w i * a i ^ p) ^ (1 / p)) ^ 2)) := by
  exact weighted_lp_le s w a (fun i => block (a i) b c d)
    (fun t => Real.sqrt (profile (block 0 b c d) (min b c) (t ^ 2))) p
    (by linarith) hw hs ha (fun i _ => block_nonneg _ _ _ _) (fun _ => Real.sqrt_nonneg _)
    (fun i hi => block_le _ _ _ _ (ha i hi) hb hc hd)
    (concaveOn_sqrtProfile _ _ _ hp)

end R35
