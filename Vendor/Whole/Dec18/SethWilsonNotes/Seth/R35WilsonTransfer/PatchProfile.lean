import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchPoint

set_option autoImplicit false
set_option maxHeartbeats 300000

noncomputable section
namespace R35.Cross.Patch

variable (P : Patch)

/-- Endpoint membership suffices, including every subgraph of the induced graph. -/
def On (A : Finset V) : Prop := ∀ e ∈ P.edges, left e ∈ A ∧ right e ∈ A

theorem three_edges {A : Finset V} (hA : P.On A) (ha : A.card ≤ 3) :
    P.edges.card ≤ 4 := by
  have hd : Disjoint P.edges (P.edges.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    exact lt_asymm ((mem_oct f).mp (P.valid hf)) ((mem_oct f.swap).mp (P.valid he))
  have hsub : P.edges ∪ P.edges.image Prod.swap ⊆ A ×ˢ A := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact Finset.mem_product.mpr (hA e he)
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨(hA _ hf).2,(hA _ hf).1⟩
  have hb := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ Prod.swap_injective] at hb
  have hm := Nat.mul_le_mul ha ha
  omega

theorem missing_vertex {A : Finset V} (hA : P.On A) (ha : A.card < 6) :
    P.edges.card ≤ 8 := by
  have hh : ∀ v : V, (oct.filter (fun e => left e ≠ v ∧ right e ≠ v)).card ≤ 8 := by decide
  have hv : ∃ v : V, v ∉ A := by
    by_contra! hn
    have he : A = Finset.univ := Finset.eq_univ_of_forall hn
    rw [he, show (Finset.univ : Finset V).card = 6 by decide] at ha
    omega
  obtain ⟨v,hv⟩ := hv
  refine le_trans (Finset.card_le_card ?_) (hh v)
  intro e he
  exact Finset.mem_filter.mpr ⟨P.valid he,
    fun h => hv (h ▸ (hA e he).1), fun h => hv (h ▸ (hA e he).2)⟩

theorem dst_three {d : ℕ} (hd : 3 ≤ d) : 1/36 ≤ dst d := by
  have hr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 7/5 ≤ Real.sqrt ((d : ℝ) * (d + 1) / 6) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith
  have ht : (1 - 39/500 : ℝ) ^ (16 : ℕ) ≤
      (1 - 39/500 : ℝ) ^ ((18 : ℝ) - 1 - (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    push_cast
    linarith
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 39/500))
    ht (by norm_num) (by positivity))
  norm_num

theorem dst_four {d : ℕ} (hd : 4 ≤ d) : 1/25 ≤ dst d := by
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

/-- The second term pays for the true temporal weight at its largest allowed β. -/
def mixedCost (S : Finset E) : ℝ :=
  P.cost S + P.osc S * ((53/100)*(3/50)^2) * 6

theorem mixed_total :
    (∑ S ∈ P.masks, P.mixedCost S) ≤ 1/160 + variation P.edges.card * ((53/100)*(3/50)^2) * 6 := by
  unfold mixedCost
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, P.osc_total]
  exact add_le_add_left P.total_cost _

theorem mixed_total_le : (∑ S ∈ P.masks, P.mixedCost S) ≤ 1/40 := by
  apply P.mixed_total.trans
  linarith only [P.variation_le]

/-- When d is small the actual support omits enough of the twelve spatial edges. -/
theorem mixed_threshold {A : Finset V} {d : ℕ} (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d) :
    (∑ S ∈ P.masks, P.mixedCost S) ≤ 2/5 * dst d := by
  by_cases h : 6 ≤ d
  · exact P.mixed_total_le.trans (by linarith only [dst_lower h])
  apply P.mixed_total.trans
  by_cases h4 : 4 ≤ d
  · have ht : variation P.edges.card ≤ 5/6 :=
      (variation_mono (P.missing_vertex hA (by omega))).trans (by norm_num [variation])
    linarith only [dst_four h4, ht]
  have ht : variation P.edges.card ≤ 2/5 :=
    (variation_mono (P.three_edges hA (by omega))).trans (by norm_num [variation])
  linarith only [dst_three hd, ht]

end R35.Cross.Patch
