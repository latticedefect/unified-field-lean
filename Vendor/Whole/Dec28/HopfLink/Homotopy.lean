import Vendor.Whole.Dec28.HopfLink.Average

/-!
# The linking number survives any continuous motion, corners or not

Tom, 2026-12-28: "Prove it for curves with sharp corners".

* `Close`: two pairs of closed curves, each curve nearer to its partner than the two curves of a pair are to each other. `close_two`: for curves of class `C²` the linking numbers agree, by moving straight from one pair
  to the other (`link_const`). `close_step`: averaging carries this down one class at a time.
* **`link_close`**: so it holds for curves with corners.
* **`link_homotopy`**: two closed curves with corners that move continuously and do not touch keep their linking number. The motion need not have a speed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology
open scoped NNReal

/-- The statement that near pairs have the same linking number, for curves of a class `Q`. -/
def Close (Q : (ℝ → V3) → Prop) : Prop :=
  ∀ γ γ' δ δ' : ℝ → V3, Q γ → Q γ' → Q δ → Q δ' → (∃ L : ℝ≥0, LipschitzWith L γ) → (∃ L : ℝ≥0, LipschitzWith L γ') → (∃ L : ℝ≥0, LipschitzWith L δ) → (∃ L : ℝ≥0, LipschitzWith L δ') →
    (∀ t, γ (t + 2 * Real.pi) = γ t) → (∀ t, γ' (t + 2 * Real.pi) = γ' t) → (∀ t, δ (t + 2 * Real.pi) = δ t) → (∀ t, δ' (t + 2 * Real.pi) = δ' t) →
      ∀ ε > 0, (∀ t u, ‖γ t - γ' t‖ + ‖δ u - δ' u‖ + ε ≤ ‖γ t - δ u‖) → gaussLink γ' δ' = gaussLink γ δ

/-- Curves of class `C²`: go straight from one pair to the other. -/
theorem close_two : Close (ContDiff ℝ 2) := fun γ γ' δ δ' s₁ s₁' s₂ s₂' _ _ _ _ c₁ c₁' c₂ c₂' ε hε h => by
  have F : Family (fun s t => γ t + s • (γ' t - γ t)) (fun s u => δ u + s • (δ' u - δ u)) :=
    { smooth₁ := (s₁.comp contDiff_snd).add (contDiff_fst.smul ((s₁'.comp contDiff_snd).sub (s₁.comp contDiff_snd)))
      smooth₂ := (s₂.comp contDiff_snd).add (contDiff_fst.smul ((s₂'.comp contDiff_snd).sub (s₂.comp contDiff_snd)))
      closed₁ := fun s t => by simp only [c₁, c₁']
      closed₂ := fun s t => by simp only [c₂, c₂'] }
  have k := link_const F (s₁ := 0) (s₂ := 1) zero_le_one fun s hs t u e => by
    have e' : γ t - δ u = s • (γ t - γ' t) - s • (δ u - δ' u) := by
      have := sub_eq_zero.2 e
      rw [← sub_eq_zero, ← this]; module
    have n : ‖γ t - δ u‖ ≤ ‖γ t - γ' t‖ + ‖δ u - δ' u‖ := by
      rw [e']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs.2) (mul_le_of_le_one_left (norm_nonneg _) hs.2)
    linarith [h t u]
  simpa using k

/-- Averaging carries it down one class. -/
theorem close_step {Q R : (ℝ → V3) → Prop} (H : Close Q) (up : ∀ γ, (∃ L : ℝ≥0, LipschitzWith L γ) → R γ → ∀ h, Q (avg h γ)) : Close R := fun γ γ' δ δ' r₁ r₁' r₂ r₂' l₁ l₁' l₂ l₂' c₁ c₁' c₂ c₂' ε hε h => by
  have P : LPair γ δ := ⟨l₁, l₂, c₁, c₂, fun t u e => by have := h t u; rw [e, sub_self, norm_zero] at this; linarith [norm_nonneg (δ u - γ' t), norm_nonneg (δ u - δ' u)]⟩
  have P' : LPair γ' δ' := ⟨l₁', l₂', c₁', c₂', fun t u e => by
    have := h t u
    have t3 : γ t - δ u = (γ t - γ' t) - (δ u - δ' u) := by rw [e]; abel
    have := norm_sub_le (γ t - γ' t) (δ u - δ' u)
    rw [← t3] at this; linarith⟩
  obtain ⟨A, hA⟩ := l₁
  obtain ⟨A', hA'⟩ := l₁'
  obtain ⟨B, hB⟩ := l₂
  obtain ⟨B', hB'⟩ := l₂'
  have small : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ (2 * A + A' + 2 * B + B' + 1) * η < ε / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (2 * (2 * A + A' + 2 * B + B' + 1)) by positivity)] with η hη
    refine ⟨hη.1, ?_⟩
    have := hη.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨η, e₁, e₂, hη, hs⟩ := (P.link_avg_eq.and (P'.link_avg_eq.and small)).exists
  rw [← e₁, ← e₂]
  refine H (avg η γ) (avg η γ') (avg η δ) (avg η δ') (up γ ⟨A, hA⟩ r₁ η) (up γ' ⟨A', hA'⟩ r₁' η) (up δ ⟨B, hB⟩ r₂ η) (up δ' ⟨B', hB'⟩ r₂' η) ⟨A, avg_lip hA hη⟩ ⟨A', avg_lip hA' hη⟩ ⟨B, avg_lip hB hη⟩ ⟨B', avg_lip hB' hη⟩
    (avg_periodic c₁ η) (avg_periodic c₁' η) (avg_periodic c₂ η) (avg_periodic c₂' η) (ε / 2) (by positivity) fun t u => ?_
  have a := avg_close hA hη t
  have a' := avg_close hA' hη t
  have b := avg_close hB hη u
  have b' := avg_close hB' hη u
  have n₁ : ‖avg η γ t - avg η γ' t‖ ≤ ‖avg η γ t - γ t‖ + ‖γ t - γ' t‖ + ‖avg η γ' t - γ' t‖ := by
    rw [show avg η γ t - avg η γ' t = (avg η γ t - γ t) + (γ t - γ' t) - (avg η γ' t - γ' t) by abel]
    exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have n₂ : ‖avg η δ u - avg η δ' u‖ ≤ ‖avg η δ u - δ u‖ + ‖δ u - δ' u‖ + ‖avg η δ' u - δ' u‖ := by
    rw [show avg η δ u - avg η δ' u = (avg η δ u - δ u) + (δ u - δ' u) - (avg η δ' u - δ' u) by abel]
    exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have n₃ : ‖γ t - δ u‖ ≤ ‖avg η γ t - avg η δ u‖ + ‖avg η γ t - γ t‖ + ‖avg η δ u - δ u‖ := by
    rw [show γ t - δ u = (avg η γ t - avg η δ u) - (avg η γ t - γ t) + (avg η δ u - δ u) by abel]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have := h t u
  nlinarith

/-- **Near pairs of closed curves with corners have the same linking number.** -/
theorem link_close : Close fun _ => True :=
  close_step (close_step (R := ContDiff ℝ 1) close_two fun _ _ r h => avg_smooth₂ r h) fun _ l _ h => avg_smooth l.choose_spec.continuous h

/-- Closed curves that move continuously stay near for a short while, all along. -/
theorem near_all {Γ : ℝ → ℝ → V3} (hc : Continuous fun p : ℝ × ℝ => Γ p.1 p.2) (c : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t) (s₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ s in 𝓝 s₀, ∀ t, ‖Γ s₀ t - Γ s t‖ < η := by
  have k := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually (x₀ := s₀) (P := fun s t => ‖Γ s₀ t - Γ s t‖ < η) fun t _ => by
    have cc : Continuous fun p : ℝ × ℝ => ‖Γ s₀ p.2 - Γ p.1 p.2‖ := ((hc.comp (continuous_const.prodMk continuous_snd)).sub hc).norm
    exact cc.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
  filter_upwards [k] with s hs t
  obtain ⟨r, hr, e⟩ := back (γ := fun t => Γ s₀ t - Γ s t) (fun t => by simp only [c]) t
  rw [e]; exact hs r hr

/-- **Two closed curves with corners that move continuously and do not touch keep their linking number.** -/
theorem link_homotopy {Γ Δ : ℝ → ℝ → V3} (h₁ : Continuous fun p : ℝ × ℝ => Γ p.1 p.2) (h₂ : Continuous fun p : ℝ × ℝ => Δ p.1 p.2) (c₁ : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t) (c₂ : ∀ s t, Δ s (t + 2 * Real.pi) = Δ s t)
    {I : Set ℝ} (hI : IsPreconnected I) (l₁ : ∀ s ∈ I, ∃ L : ℝ≥0, LipschitzWith L (Γ s)) (l₂ : ∀ s ∈ I, ∃ L : ℝ≥0, LipschitzWith L (Δ s)) (a : ∀ s ∈ I, ∀ t u, Γ s t ≠ Δ s u) {s₁ s₂ : ℝ} (i₁ : s₁ ∈ I) (i₂ : s₂ ∈ I) :
    gaussLink (Γ s₂) (Δ s₂) = gaussLink (Γ s₁) (Δ s₁) := by
  refine hI.induction₂ (fun x y => gaussLink (Γ y) (Δ y) = gaussLink (Γ x) (Δ x)) (fun s hs => ?_) (fun _ _ _ _ _ _ e e' => e'.trans e) (fun _ _ _ _ e => e.symm) i₁ i₂
  obtain ⟨ε, hε, hd⟩ := (LPair.mk (l₁ s hs) (l₂ s hs) (c₁ s) (c₂ s) (a s hs)).dist
  filter_upwards [nhdsWithin_le_nhds (near_all h₁ c₁ s (show 0 < ε / 4 by positivity)), nhdsWithin_le_nhds (near_all h₂ c₂ s (show 0 < ε / 4 by positivity)), self_mem_nhdsWithin] with s' n₁ n₂ hs'
  exact link_close _ _ _ _ trivial trivial trivial trivial (l₁ s hs) (l₁ s' hs') (l₂ s hs) (l₂ s' hs') (c₁ s) (c₁ s') (c₂ s) (c₂ s') (ε / 2) (by positivity) fun t u => by linarith [n₁ t, n₂ u, hd t u]

end RH.HopfLink
