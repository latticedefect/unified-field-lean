import Vendor.Whole.Dec29.GapToStrip.Freeze

/-!
# A held link that can be moved far away is forgotten

`q σ = Zr (σ with b ↦ u) / Zr σ`: what turning the held link `b` does to the partition function of a region.

* `Sf_turn`: one link changes the action by at most `2d`.
* `q_mean`: `q σ` is the mean of a function that reads only links near `b` (`turnW`).
* **`forget`**: by the mixing `q` hardly depends on a held link `a` at distance `> n` from `b`. If turning `b` is the same as multiplying `a` by a fixed element, then the average over `a` does not see `b`. So `|q σ − 1| ≤ e^{2dx} C κⁿ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory Function Finset RH.SpectralWeight RH.PatchGap

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  {lk : P → Finset E} {f : P → (E → G) → ℝ} (hf : Act lk f)

/-- An integral does not see a map that keeps the measure. -/
theorem int_pres {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → Ω} (h : MeasurePreserving φ μ μ) {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ) : ∫ ω, F ω ∂μ = ∫ ω, F (φ ω) ∂μ := by
  have e := integral_map (μ := μ) h.measurable.aemeasurable (f := F) (by rw [h.map_eq]; exact hF)
  rwa [h.map_eq] at e

include hf in
theorem Sf_turn {d : ℕ} (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d) (η : E → G) (a : E) (v : G) : |Sf f (update η a v) - Sf f η| ≤ 2 * d := by
  set B := univ.filter fun p => a ∈ lk p with hB
  have e1 : Sf f (update η a v) - Sf f η = ∑ p ∈ B, (f p (update η a v) - f p η) := by
    unfold Sf
    rw [← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ B) fun p _ hp => ?_
    have hp' : a ∉ lk p := fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [hf.dep p (x := update η a v) (y := η) fun i hi => update_of_ne (show i ≠ a from fun h => hp' (h ▸ (Finset.mem_coe.1 hi))) _ _, sub_self]
  rw [e1]
  calc _ ≤ ∑ p ∈ B, |f p (update η a v) - f p η| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ B, (2 : ℝ) := sum_le_sum fun p _ => by
        have h1 := abs_le.1 (hf.le p (update η a v)); have h2 := abs_le.1 (hf.le p η)
        rw [abs_le]; constructor <;> linarith
    _ = B.card * 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have : (B.card : ℝ) ≤ d := by exact_mod_cast hd a
        linarith

include hf in
/-- One held link changes the real partition function by a bounded factor. -/
theorem Zr_turn {d : ℕ} (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d) {J : Finset E} {a : E} (ha : a ∉ J) (σ : E → G) (v : G) {x : ℝ} (hx : 0 ≤ x) : Zr ν f J (update σ a v) x ≤ Real.exp (2 * d * x) * Zr ν f J σ x := by
  have cS := cont_Sf hf
  unfold Zr
  rw [← integral_const_mul]
  refine integral_mono (integrable_cont _ (Real.continuous_exp.comp (continuous_const.mul (cS.comp (continuous_ov J _))))) (integrable_cont _ (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (cS.comp (continuous_ov J _)))))) fun ω => ?_
  show Real.exp _ ≤ Real.exp _ * Real.exp _
  rw [ov_turn ha, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [(abs_le.1 (Sf_turn hf hd (ov J σ ω) a v)).2]

/-- The factor that turning `b` puts on the weight. -/
def turnW (f : P → (E → G) → ℝ) (x : ℝ) (b : E) (u : G) (ω : E → G) : ℝ := Real.exp (x * (Sf f (update ω b u) - Sf f ω))

/-- What turning `b` does to the partition function. -/
def qT (f : P → (E → G) → ℝ) (J : Finset E) (x : ℝ) (b : E) (u : G) (σ : E → G) : ℝ := Zr ν f J (update σ b u) x / Zr ν f J σ x

theorem q_mean {J : Finset E} {b : E} (hb : b ∉ J) (x : ℝ) (u : G) (σ : E → G) : em ν f J σ x (fun ω => (turnW f x b u ω : ℂ)) = (qT ν f J x b u σ : ℂ) := by
  unfold em qT
  rw [Complex.ofReal_div]
  congr 1
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := pr ν E) (f := fun ω => Real.exp (x * Sf f (ov J (update σ b u) ω))))
  congr 1; funext ω
  show ((turnW f x b u (ov J σ ω) : ℝ) : ℂ) * ((Real.exp (x * Sf f (ov J σ ω)) : ℝ) : ℂ) = ((Real.exp (x * Sf f (ov J (update σ b u) ω)) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, turnW, ← Real.exp_add, ov_turn hb]
  congr 2; ring

include hf in
theorem turnW_free {x : ℝ} {b j : E} (hjb : j ≠ b) (h : ∀ p, b ∈ lk p → j ∉ lk p) (u : G) (ω : E → G) (v : G) : turnW f x b u (update ω j v) = turnW f x b u ω := by
  unfold turnW Sf
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  by_cases hbp : b ∈ lk p
  · have hjp := h p hbp
    have ag : ∀ η : E → G, f p (update η j v) = f p η := fun η => hf.dep p fun i hi => update_of_ne (show i ≠ j from fun h => hjp (h ▸ (Finset.mem_coe.1 hi))) _ _
    rw [update_comm hjb, ag, ag]
  · have ag : ∀ η : E → G, f p (update η b u) = f p η := fun η => hf.dep p fun i hi => update_of_ne (show i ≠ b from fun h => hbp (h ▸ (Finset.mem_coe.1 hi))) _ _
    rw [ag, ag, sub_self, sub_self]

include hf in
/-- By the mixing `q` hardly depends on a far link. -/
theorem q_far {Λ J : Finset E} (hJ : J ⊆ Λ) {t : E → E → ℕ} {x C κ : ℝ} (hx : 0 ≤ x) (hM : Mix ν f Λ t x C κ) {d : ℕ} (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d)
    (ht : ∀ a p, ∀ i ∈ lk p, ∀ j ∈ lk p, t a i ≤ t a j + 1) {a b : E} (ha : a ∉ J) (hb : b ∉ J) {n : ℕ} (hn : 1 ≤ n) (hab : n < t a b) (u : G) (σ : E → G) (h : G) :
    |qT ν f J x b u (update σ a h) - qT ν f J x b u σ| ≤ Real.exp (2 * d * x) * (C * κ ^ n) := by
  set K := Real.exp (2 * d * x) with hK
  have K0 : 0 < K := Real.exp_pos _
  have cS := cont_Sf hf
  have cr : Continuous (turnW f x b u) := Real.continuous_exp.comp (continuous_const.mul ((cS.comp (continuous_id.update b continuous_const)).sub cS))
  have br : ∀ ω, turnW f x b u ω ≤ K := fun ω => Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (Sf_turn hf hd ω b u)).2])
  have hm := hM J hJ a ha σ h n hn (fun ω => ((K : ℂ)⁻¹) * (turnW f x b u ω : ℂ)) (continuous_const.mul (Complex.continuous_ofReal.comp cr)) (fun ω => by
    have r0 : 0 ≤ turnW f x b u ω := (Real.exp_pos _).le
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg K0.le, Real.norm_of_nonneg r0, inv_mul_le_iff₀ K0, mul_one]
    exact br ω) fun j hj ω v => by
      rw [turnW_free hf (fun h => by subst h; omega) (fun p hbp hjp => by have := ht a p b hbp j hjp; omega) u ω v]
  rw [em_mul, em_mul, q_mean ν hb, q_mean ν hb, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg K0.le, inv_mul_le_iff₀ K0, Real.norm_eq_abs] at hm
  exact hm

include hf in
/-- **A held link that can be moved to a far one is forgotten.** -/
theorem forget [Group G] [IsTopologicalGroup G] [ν.IsMulRightInvariant] {Λ J : Finset E} (hJ : J ⊆ Λ) {t : E → E → ℕ} {x C κ : ℝ} (hx : 0 ≤ x) (hM : Mix ν f Λ t x C κ) {d : ℕ} (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d)
    (ht : ∀ a p, ∀ i ∈ lk p, ∀ j ∈ lk p, t a i ≤ t a j + 1) {a b : E} (ha : a ∉ J) (hb : b ∉ J) {n : ℕ} (hn : 1 ≤ n) (hab : n < t a b) (u : G) (σ : E → G)
    {g' : G} (hg : ∀ h : G, Zr ν f J (update (update σ a h) b u) x = Zr ν f J (update σ a (h * g')) x) : |qT ν f J x b u σ - 1| ≤ Real.exp (2 * d * x) * (C * κ ^ n) := by
  set A : G → ℝ := fun h => Zr ν f J (update σ a h) x with hA
  have cA : Continuous A := by
    have h1 : Continuous fun σ' => Zr ν f J σ' x := by
      have h3 : (fun σ' => Zr ν f J σ' x) = fun σ' => (Zf ν f J σ' (x : ℂ)).re := by funext σ'; rw [Zf_real, Complex.ofReal_re]
      rw [h3]; exact Complex.continuous_re.comp (cont_Zf ν hf J (x : ℂ))
    exact h1.comp (cont_update a σ)
  have pA : ∀ h, 0 < A h := fun h => Zr_pos ν hf _ _ _
  have iA : Integrable A ν := integrable_cont _ cA
  have e1 : ∀ h, qT ν f J x b u (update σ a h) * A h = A (h * g') := fun h => by
    unfold qT
    rw [hg h]; exact div_mul_cancel₀ _ (pA h).ne'
  have hint : ∫ h, qT ν f J x b u (update σ a h) * A h ∂ν = ∫ h, A h ∂ν := by
    simp only [e1]; exact integral_mul_right_eq_self A g'
  have iq : Integrable (fun h => qT ν f J x b u (update σ a h) * A h) ν := by
    simp only [e1]; exact integrable_cont _ (cA.comp (continuous_id.mul continuous_const))
  set M := ∫ h, A h ∂ν with hMdef
  have M0 : 0 < M := int_pos _ cA pA
  set ε := Real.exp (2 * d * x) * (C * κ ^ n) with hε
  have h1 : (1 - qT ν f J x b u σ) * M = ∫ h, (qT ν f J x b u (update σ a h) - qT ν f J x b u σ) * A h ∂ν := by
    simp only [sub_mul]
    rw [integral_sub iq (iA.const_mul _), integral_const_mul, hint, one_mul, ← hMdef]
  have h2 : |(1 - qT ν f J x b u σ) * M| ≤ ε * M := by
    rw [h1, hMdef, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (iA.const_mul _) (Filter.Eventually.of_forall fun h => ?_))
    show |(qT ν f J x b u (update σ a h) - qT ν f J x b u σ) * A h| ≤ ε * A h
    rw [abs_mul, abs_of_pos (pA h)]
    exact mul_le_mul_of_nonneg_right (q_far ν hf hJ hx hM hd ht ha hb hn hab u σ h) (pA h).le
  rw [abs_mul, abs_of_pos M0] at h2
  have h3 := le_of_mul_le_mul_right h2 M0
  rwa [abs_sub_comm] at h3

end RH.GapToStrip

end

#print axioms RH.GapToStrip.forget
