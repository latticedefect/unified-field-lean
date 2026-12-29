import Vendor.Whole.Dec29.GapToStrip.Freeze

/-!
# Local mixing at the real couplings gives a strip without zeros

Tom, 2026-12-29: "Gap gives strip".

A finite system of links `E` and plaquettes `P`, each a real function `|f p| ≤ 1` of the links `lk p`. A region `J` is live and the links off it are held at `σ`. `Zf J σ z = ∫ e^{z S}`, and `D J σ = Zf J σ (x + iy) / Zf J σ x` compares the complex coupling with the real one below it.

* `Mix`: at the coupling `x`, turning one held link `a` changes the mean of a function of the links at distance `≥ n` from `a` by at most `C κⁿ`, **for every region and every boundary**.
* **`strip_of_mix`**: with `Mix`, a radius `R` with `16 N C κ^R ≤ 1` (`N` the number of links within `R`), and `θ`, `y` small in terms of `N` alone, no `D J σ` vanishes and turning one held link changes it by at most the share `θ`. **The size of the region does not enter.**

**The proof.** `D J σ` is the mean, in the real theory, of `D` of the smaller region `J ∖ Q`, `Q` the links within `R` of `a` (`tower`). Turning the links of `Q` that do not touch `J ∖ Q` multiplies it by a phase `e^{iyΔ}`, small with `y`. The others lie at the distance `R`; by induction each changes it by the share `θ`, `N θ` in all, and the mean of that feels the link `a` only through the mixing: `N θ C κ^R ≤ θ/4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory Function Finset RH.SpectralWeight RH.PatchGap

section main

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  {lk : P → Finset E} {f : P → (E → G) → ℝ} (hf : Act lk f)

/-- **A held link changes `D` by at most the share `θ`.** -/
def Turn (f : P → (E → G) → ℝ) (β : ℂ) (θ : ℝ) (J : Finset E) : Prop := ∀ (σ : E → G) (a : E) (v : G), a ∉ J → ‖DD ν f β J (update σ a v) - DD ν f β J σ‖ ≤ θ * ‖DD ν f β J σ‖

/-- Several held links, one after the other. -/
theorem turn_many {β : ℂ} {θ : ℝ} (hθ : 0 ≤ θ) {J T : Finset E} (hT : Turn ν f β θ J ∨ T = ∅) (hd : Disjoint T J) (h1 : T.card * θ ≤ 1) (σ η : E → G) :
    ‖DD ν f β J (ov T σ η) - DD ν f β J σ‖ ≤ 2 * (T.card * θ) * ‖DD ν f β J σ‖ := by
  have key : ∀ T : Finset E, (Turn ν f β θ J ∨ T = ∅) → Disjoint T J → ‖DD ν f β J (ov T σ η) - DD ν f β J σ‖ ≤ ((1 + θ) ^ T.card - 1) * ‖DD ν f β J σ‖ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _
      have : ov (∅ : Finset E) σ η = σ := by funext i; simp [ov]
      rw [this]; simp
    | insert a T haT ih =>
      intro hT hd
      rw [disjoint_insert_left] at hd
      have hT' : Turn ν f β θ J := hT.resolve_right (insert_ne_empty _ _)
      have h := ih (Or.inl hT') hd.2
      have e : ov (insert a T) σ η = update (ov T σ η) a (η a) := by
        funext i
        unfold ov
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      have h2 := hT' (ov T σ η) a (η a) hd.1
      rw [← e] at h2
      have h3 : ‖DD ν f β J (ov T σ η)‖ ≤ (1 + θ) ^ T.card * ‖DD ν f β J σ‖ := by
        have := norm_le_norm_add_norm_sub' (DD ν f β J (ov T σ η)) (DD ν f β J σ)
        linarith
      rw [card_insert_of_notMem haT, pow_succ]
      calc _ ≤ ‖DD ν f β J (ov (insert a T) σ η) - DD ν f β J (ov T σ η)‖ + ‖DD ν f β J (ov T σ η) - DD ν f β J σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ θ * ((1 + θ) ^ T.card * ‖DD ν f β J σ‖) + ((1 + θ) ^ T.card - 1) * ‖DD ν f β J σ‖ := add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 hθ)) h
        _ = _ := by ring
  refine (key T hT hd).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h0 : 0 ≤ T.card * θ := by positivity
  have e1 : (1 + θ) ^ T.card ≤ Real.exp (T.card * θ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp θ]) _
  have e2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := T.card * θ) (by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at e2
  linarith

include hf

/-- **Mixing gives the strip**, in a region of any size. -/
theorem strip_of_mix {Λ : Finset E} {t : E → E → ℕ} {β : ℂ} {C κ θ : ℝ} {R N d : ℕ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hM : Mix ν f Λ t β.re C κ)
    (ht0 : ∀ a, t a a = 0) (ht1 : ∀ p, ∀ a ∈ lk p, ∀ j ∈ lk p, t a j ≤ 1) (ht : ∀ a p, ∀ i ∈ lk p, ∀ j ∈ lk p, t a i ≤ t a j + 1)
    (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d) (hR : 1 ≤ R) (hN : ∀ a, (univ.filter fun j => t a j ≤ R).card ≤ N)
    (h1 : 16 * N * C * κ ^ R ≤ 1) (hθ : 0 ≤ θ) (h2 : 8 * N * θ ≤ 1) (h3 : 32 * d * N * |β.im| ≤ θ) (hθ1 : θ < 1) :
    ∀ J ⊆ Λ, (∀ σ, DD ν f β J σ ≠ 0) ∧ Turn ν f β θ J := by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
  intro hJ
  -- no zero: one live link is averaged last
  have hne : ∀ σ, DD ν f β J σ ≠ 0 := fun σ => by
    rcases J.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · have : ∀ ω, ov (∅ : Finset E) σ ω = σ := fun ω => by funext i; simp [ov]
      unfold DD Zf
      simp only [this, integral_const, probReal_univ, one_smul]
      exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (Zr_pos ν hf _ _ _).ne')
    · obtain ⟨i1, i2⟩ := ih _ (erase_ssubset hb) ((erase_subset _ _).trans hJ)
      have h := em_near ν hf (J := J) (σ := σ) (x := β.re) (cont_DD ν hf β (J.erase b)) (c := DD ν f β (J.erase b) σ) (m := θ * ‖DD ν f β (J.erase b) σ‖) fun ω => by
        have e : DD ν f β (J.erase b) (ov J σ ω) = DD ν f β (J.erase b) (update σ b (ω b)) := DD_congr ν fun i hi => by
          unfold ov
          by_cases hib : i = b
          · subst hib; simp [hb]
          · have : i ∉ J := fun h => hi (mem_erase.2 ⟨hib, h⟩)
            simp [this, hib]
        rw [e]; exact i2 σ b (ω b) (notMem_erase b J)
      rw [← DD_tower ν hf (erase_subset b J)] at h
      intro h0
      rw [h0, zero_sub, norm_neg] at h
      have := norm_pos_iff.2 (i1 σ)
      nlinarith
  refine ⟨hne, fun σ a v ha => ?_⟩
  -- the links within `R` of `a`
  set J' := J.filter fun j => R < t a j with hJ'
  set B := J.filter fun j => t a j = R with hB
  set T := insert a (J.filter fun j => t a j < R) with hTdef
  have sJ' : J' ⊆ J := filter_subset _ _
  have hsmall : ∀ X : Finset E, (∀ j ∈ X, t a j ≤ R) → X.card ≤ N := fun X hX => (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, hX j hj⟩).trans (hN a)
  have cB : B.card ≤ N := hsmall B fun j hj => (mem_filter.1 hj).2.le
  have cT : T.card ≤ N := hsmall T fun j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · rw [ht0]; omega
    · exact (mem_filter.1 hj).2.le
  have cB' : (B.card : ℝ) ≤ N := by exact_mod_cast cB
  have cT' : (T.card : ℝ) ≤ N := by exact_mod_cast cT
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have dB : Disjoint B J' := disjoint_filter.2 fun j _ h1 h2 => by omega
  -- the smaller region
  have hM0 : DD ν f β J' σ ≠ 0 := by
    rcases eq_or_ssubset_of_subset sJ' with h | h
    · rw [h]; exact hne σ
    · exact (ih _ h (sJ'.trans hJ)).1 σ
  have hTB : Turn ν f β θ J' ∨ B = ∅ := by
    rcases eq_or_ssubset_of_subset sJ' with h | h
    · refine Or.inr (eq_empty_of_forall_notMem fun j hj => ?_)
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      rw [← h] at j1
      have := (mem_filter.1 j1).2
      omega
    · exact Or.inl (ih _ h (sJ'.trans hJ)).2
  set M := DD ν f β J' σ with hMdef
  have hMp : 0 < ‖M‖ := norm_pos_iff.2 hM0
  set Ψ : (E → G) → ℂ := fun η => DD ν f β J' (ov B σ η) with hΨ
  have cΨ : Continuous Ψ := (cont_DD ν hf β J').comp (continuous_ov B σ)
  have hBθ : 2 * (B.card * θ) ≤ 1 / 4 := by nlinarith
  have bΨ : ∀ η, ‖Ψ η - M‖ ≤ 2 * (B.card * θ) * ‖M‖ := fun η => turn_many ν hθ hTB dB (by linarith) σ η
  have nΨ : ∀ η, ‖Ψ η‖ ≤ 2 * ‖M‖ := fun η => by
    have h1 := norm_le_norm_add_norm_sub' (Ψ η) M
    have h2 := bΨ η
    nlinarith
  -- the near links turn the phase
  have seen : ∀ p, ∀ i ∈ lk p, i ∈ T → ∀ j ∈ lk p, j ∉ J' := fun p i hi hiT j hj hj' => by
    have h4 := (mem_filter.1 hj').2
    rcases mem_insert.1 hiT with rfl | hiT
    · have := ht1 p i hi j hj; omega
    · have h5 := (mem_filter.1 hiT).2
      have := ht a p j hj i hi
      omega
  have ph : ∀ (σ' : E → G), (∀ i, i ≠ a → σ' i = σ i) → ∀ ω, ‖DD ν f β J' (ov J σ' ω) - Ψ (ov J σ' ω)‖ ≤ θ / 8 * ‖M‖ := fun σ' hσ ω => by
    have e : DD ν f β J' (ov J σ' ω) = DD ν f β J' (ov (J \ J') σ' ω) := DD_congr ν fun i hi => by unfold ov; simp [hi]
    have h := DD_free ν hf (β := β) (J := J') (T := T) (σ := ov B σ (ov J σ' ω)) (σ' := ov (J \ J') σ' ω) (fun i hi => ?_) seen hd
    · rw [← e] at h
      refine h.trans ?_
      have n1 : ‖DD ν f β J' (ov B σ (ov J σ' ω))‖ ≤ 2 * ‖M‖ := nΨ _
      have n2 : |β.im| * (2 * d * T.card) ≤ θ / 16 := by
        have hy := abs_nonneg β.im
        have : |β.im| * (2 * d * T.card) ≤ |β.im| * (2 * d * N) := by gcongr
        linarith
      calc _ ≤ θ / 16 * (2 * ‖M‖) := mul_le_mul n2 n1 (norm_nonneg _) (by linarith)
        _ = _ := by ring
    · have hia : i ≠ a := fun h => hi (h ▸ mem_insert_self _ _)
      have hin : i ∈ J → ¬ t a i < R := fun h1 h2 => hi (mem_insert_of_mem (mem_filter.2 ⟨h1, h2⟩))
      unfold ov
      by_cases h1 : i ∈ J
      · have h2 := hin h1
        by_cases h3 : t a i = R
        · have : i ∉ J' := fun h => by have := (mem_filter.1 h).2; omega
          simp [hB, h1, h3, this]
        · have h4 : i ∈ J' := mem_filter.2 ⟨h1, by omega⟩
          simp [hB, h1, h3, h4, hσ i hia]
      · simp [hB, h1, hσ i hia]
  have near : ∀ (σ' : E → G), (∀ i, i ≠ a → σ' i = σ i) → ‖DD ν f β J σ' - em ν f J σ' β.re Ψ‖ ≤ θ / 8 * ‖M‖ := fun σ' hσ => by
    rw [DD_tower ν hf sJ', ← em_sub ν hf (cont_DD ν hf β J') cΨ]
    have := em_near ν hf (J := J) (σ := σ') (x := β.re) ((cont_DD ν hf β J').sub cΨ) (c := 0) (m := θ / 8 * ‖M‖) fun ω => by rw [sub_zero]; exact ph σ' hσ ω
    rwa [sub_zero] at this
  have n1 := near σ fun _ _ => rfl
  have n2 := near (update σ a v) fun i hi => update_of_ne hi _ _
  -- the far links feel `a` through the mixing
  have mx : ‖em ν f J (update σ a v) β.re Ψ - em ν f J σ β.re Ψ‖ ≤ θ / 8 * ‖M‖ := by
    rcases (by positivity : 0 ≤ 2 * (B.card * θ) * ‖M‖).eq_or_lt with h0 | h0
    · have : ∀ η, Ψ η = M := fun η => by
        have := bΨ η
        rw [← h0] at this
        exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))
      have e : ∀ σ', em ν f J σ' β.re Ψ = M := fun σ' => by
        have := em_near ν hf (J := J) (σ := σ') (x := β.re) cΨ (c := M) (m := 0) fun ω => by rw [this, sub_self, norm_zero]
        exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))
      rw [e, e, sub_self, norm_zero]; positivity
    · set w := 2 * (B.card * θ) * ‖M‖ with hw
      have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
      have h := hM J hJ a ha σ v R hR (fun η => (w : ℂ)⁻¹ * (Ψ η - M)) (continuous_const.mul (cΨ.sub continuous_const)) (fun η => by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]; exact bΨ η) fun j hj η u => by
          have : ov B σ (update η j u) = ov B σ η := by
            funext i
            unfold ov
            by_cases hi : i ∈ B
            · have : i ≠ j := by rintro rfl; have := (mem_filter.1 hi).2; omega
              simp [hi, this]
            · simp [hi]
          simp only [hΨ, this]
      have e : ∀ σ', em ν f J σ' β.re (fun η => (w : ℂ)⁻¹ * (Ψ η - M)) = (w : ℂ)⁻¹ * (em ν f J σ' β.re Ψ - M) := fun σ' => by
        rw [em_mul, em_sub ν hf cΨ continuous_const]
        congr 2
        have := em_near ν hf (J := J) (σ := σ') (x := β.re) (h := fun _ => M) continuous_const (c := M) (m := 0) fun ω => by rw [sub_self, norm_zero]
        exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))
      rw [e, e, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0] at h
      refine h.trans ?_
      have k0 : 0 ≤ C * κ ^ R := by positivity
      calc w * (C * κ ^ R) ≤ 2 * (N * θ) * ‖M‖ * (C * κ ^ R) := mul_le_mul_of_nonneg_right (by rw [hw]; gcongr) k0
        _ = (16 * N * C * κ ^ R) * (θ / 8 * ‖M‖) := by ring
        _ ≤ 1 * (θ / 8 * ‖M‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := one_mul _
  -- and `D` itself is near `M`
  have hD : ‖M‖ / 2 ≤ ‖DD ν f β J σ‖ := by
    have h4 := em_near ν hf (J := J) (σ := σ) (x := β.re) cΨ (c := M) (m := 1 / 4 * ‖M‖) fun ω => (bΨ _).trans (mul_le_mul_of_nonneg_right hBθ (norm_nonneg _))
    have h5 : ‖M‖ ≤ ‖DD ν f β J σ‖ + ‖DD ν f β J σ - em ν f J σ β.re Ψ‖ + ‖em ν f J σ β.re Ψ - M‖ := by
      have e : M = DD ν f β J σ - (DD ν f β J σ - em ν f J σ β.re Ψ) - (em ν f J σ β.re Ψ - M) := by ring
      calc ‖M‖ = ‖DD ν f β J σ - (DD ν f β J σ - em ν f J σ β.re Ψ) - (em ν f J σ β.re Ψ - M)‖ := by rw [← e]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    nlinarith
  calc ‖DD ν f β J (update σ a v) - DD ν f β J σ‖ = ‖(DD ν f β J (update σ a v) - em ν f J (update σ a v) β.re Ψ) + (em ν f J (update σ a v) β.re Ψ - em ν f J σ β.re Ψ) - (DD ν f β J σ - em ν f J σ β.re Ψ)‖ := by congr 1; ring
    _ ≤ θ / 8 * ‖M‖ + θ / 8 * ‖M‖ + θ / 8 * ‖M‖ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n2 mx)) n1)
    _ ≤ θ * (‖M‖ / 2) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hθ

end main

end RH.GapToStrip

end

#print axioms RH.GapToStrip.strip_of_mix
