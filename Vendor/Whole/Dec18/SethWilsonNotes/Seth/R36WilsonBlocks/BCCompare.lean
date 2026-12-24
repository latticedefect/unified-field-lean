import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace R35.Block
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E)

omit [Fintype ι] in
theorem missed {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (i : ι) (hi : y ∈ K i) :
    ‖lossMap K i (x + y)‖ ^ 2 ≤ 1 - ⟪x, y⟫ ^ 2 := by
  have h : lossMap K i (x + y) = lossMap K i (x - ⟪x, y⟫ • y) := by
    simp [loss_zero K i hi]
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((K i)ᗮ.norm_starProjection_apply_le _) 2).trans ?_
  rw [norm_sub_sq_real, hx, norm_smul, hy, real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith

/-- The active set counts only blocks meeting at least one probe.
Each such block misses at least one, so its residual sees at most the
prediction error of one probe given the other. -/
theorem compare_nonneg {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (S : Finset ι) {M ρ : ℝ} (hm : 0 < M) (hs : (S.card : ℝ) ≤ M)
    (hsep : ∀ i, x ∈ K i ∨ y ∈ K i) (hoff : ∀ i ∉ S, x ∈ K i ∧ y ∈ K i)
    (hρ : 0 < ρ) (hb : SignedBound K ρ)
    (hk : x + y ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (hr : 0 ≤ ⟪x, y⟫) : ⟪x, y⟫ ≤ 1 - 2 * ρ / M := by
  have hall := energy_floor K hρ hb hk
  have hsq : 0 ≤ 1 - ⟪x, y⟫ ^ 2 := by
    have hu := real_inner_le_norm x y
    rw [hx, hy] at hu
    nlinarith
  have hu : ρ * ‖x + y‖ ^ 2 ≤ M * (1 - ⟪x, y⟫ ^ 2) := calc
    _ ≤ ∑ i, ‖lossMap K i (x + y)‖ ^ 2 := hall
    _ = ∑ i ∈ S, ‖lossMap K i (x + y)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro i _ hi
      rw [loss_zero K i ((K i).add_mem (hoff i hi).1 (hoff i hi).2)]
      simp
    _ ≤ ∑ _i ∈ S, (1 - ⟪x, y⟫ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hsep i with hx' | hy'
      · rw [add_comm x y, real_inner_comm]
        exact missed K hy hx i hx'
      · exact missed K hx hy i hy'
    _ ≤ M * (1 - ⟪x, y⟫ ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs hsq
  rw [norm_add_sq_real, hx, hy] at hu
  rw [le_sub_comm, div_le_iff₀ hm]
  apply le_of_mul_le_mul_right _ (show 0 < 1 + ⟪x, y⟫ by linarith)
  nlinarith only [hu]

theorem compare_abs {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (S : Finset ι) {M ρ : ℝ} (hm : 0 < M) (hs : (S.card : ℝ) ≤ M)
    (hsep : ∀ i, x ∈ K i ∨ y ∈ K i) (hoff : ∀ i ∉ S, x ∈ K i ∧ y ∈ K i)
    (hρ : 0 < ρ) (hb : SignedBound K ρ)
    (hkx : x ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (hky : y ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ) :
    |⟪x, y⟫| ≤ 1 - 2 * ρ / M := by
  rcases le_total 0 ⟪x, y⟫ with h | h
  · rw [abs_of_nonneg h]
    exact compare_nonneg K hx hy S hm hs hsep hoff hρ hb (Submodule.add_mem _ hkx hky) h
  · rw [abs_of_nonpos h, ← inner_neg_right]
    apply compare_nonneg K hx (show ‖-y‖ = 1 by rw [norm_neg, hy]) S hm hs
      (fun i => (hsep i).imp_right (K i).neg_mem)
      (fun i hi => ⟨(hoff i hi).1, (K i).neg_mem (hoff i hi).2⟩) hρ hb
      (Submodule.add_mem _ hkx (Submodule.neg_mem _ hky))
    simpa only [inner_neg_right, neg_nonneg] using h

end R35.Block
