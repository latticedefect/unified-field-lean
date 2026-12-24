import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3

namespace R35.Cross

theorem centered_bound {A : Type} (s : Finset A) (f : A → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i ∈ s, |f i| ≤ δ) :
    |(∏ i ∈ s, (1 + f i)) - 1| ≤ (1 + δ) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := hf a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    let P := ∏ i ∈ s, (1 + f i)
    calc
      |(1 + f a) * P - 1| = |(1 + f a) * (P - 1) + f a| := by ring_nf
      _ ≤ |(1 + f a) * (P - 1)| + |f a| := abs_add_le _ _
      _ ≤ (1 + δ) * ((1 + δ) ^ s.card - 1) + δ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul
          ((abs_add_le _ _).trans (by simpa using add_le_add_right h1 1))
          h (abs_nonneg _) (by positivity)) h1
      _ = _ := by ring

theorem prod_bound {A : Type} (s : Finset A) (f : A → ℝ)
    {δ : ℝ} (hf : ∀ i ∈ s, |f i| ≤ δ) : |∏ i ∈ s, f i| ≤ δ ^ s.card := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) hf).trans_eq (Finset.prod_const _)

theorem coarse_bound {β α δ : ℝ} (P : Pattern) (hδ : 0 ≤ δ) (h : EdgeControl β α δ) :
    Bounded β α P (ceiling δ) := by
  intro S _ z
  let c : ℝ := if S = ∅ then 1 else 0
  have hn (g : V → SUN 2) : ‖product β α P S z g - c‖ ≤ ceiling δ S.card := by
    have he (e : E) : |edge β α P z g e| ≤ δ := h _ (P.labels_range _) _
    have hpow := pow_le_pow_right₀ (le_add_of_nonneg_right hδ : 1 ≤ 1 + δ) P.ordinary_le
    rw [Real.norm_eq_abs]
    by_cases hs : S = ∅
    · simp only [product, c, hs, if_true, Finset.prod_empty, mul_one, Finset.card_empty, ceiling]
      exact (centered_bound _ _ hδ (fun e _ => he e)).trans (by linarith only [hpow])
    simp only [product, c, if_neg hs, sub_zero, ceiling, Finset.card_eq_zero, abs_mul]
    refine mul_le_mul ((prod_bound _ _ ?_).trans hpow) (prod_bound _ _ (fun e _ => he e))
      (abs_nonneg _) (by positivity)
    intro e _
    exact (abs_add_le _ _).trans (by simpa using add_le_add_right (he e) 1)
  have hi := (continuous_product β α P S).comp
    (show Continuous (fun g : V → SUN 2 => (z,g)) from continuous_const.prodMk continuous_id)
  have hint : Integrable (product β α P S z) vertexHaar :=
    hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := norm_integral_le_of_norm_le_const (μ := vertexHaar) (ae_of_all _ hn)
  rw [probReal_univ, mul_one, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, Real.norm_eq_abs] at hu
  exact hu

end R35.Cross
