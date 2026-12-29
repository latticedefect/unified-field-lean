import Vendor.Whole.Dec29.GapToStrip.Freeze

/-!
# Mixing in every region from the losses of the plaquettes

`RH.PatchGap.cov_decay` bounds a covariance from the losses of the patches, with a rate that does not see the number of sites. Here it is read for a region `J` with its boundary held.

* `regW`: the weight `e^{x S}` of the region. `reg_splits`: it factorises between two links that share no plaquette.
* **`mix_of_loss`**: if in every region the plaquettes have the losses `δ p`, and through each live link they add up to at most `s < 1`, then `Mix` holds with `κ = √(g²/(g² + 1 − s))` and `C = 2 e^{4 d x} / κ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory Function Finset RH.SpectralWeight RH.PatchGap

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  {lk : P → Finset E} {f : P → (E → G) → ℝ} (hf : Act lk f)

/-- The weight of a region at a real coupling. -/
def regW (hf : Act lk f) (J : Finset E) (σ : E → G) (x : ℝ) : Wt G E where
  w := ⟨fun ω => Real.exp (x * Sf f (ov J σ ω)), Real.continuous_exp.comp (continuous_const.mul ((cont_Sf hf).comp (continuous_ov J σ)))⟩
  pos _ := Real.exp_pos _

theorem regW_apply (J : Finset E) (σ : E → G) (x : ℝ) (ω : E → G) : (regW hf J σ x).w ω = Real.exp (x * Sf f (ov J σ ω)) := rfl

include hf in
/-- A plaquette does not see a link that is not its own, or is held. -/
theorem f_blind {J : Finset E} (σ ω : E → G) {p : P} {i : E} (hi : i ∉ lk p ∩ J) (g : G) : f p (ov J σ (update ω i g)) = f p (ov J σ ω) := hf.dep p fun j hj => by
  unfold ov
  by_cases h : j ∈ J
  · have : j ≠ i := fun h' => hi (h' ▸ mem_inter.2 ⟨hj, h⟩)
    simp [h, this]
  · simp [h]

theorem reg_splits (J : Finset E) (σ : E → G) (x : ℝ) {i j : E} (hij : i ≠ j) (h : ∀ p, ¬(i ∈ lk p ∩ J ∧ j ∈ lk p ∩ J)) : Splits (regW hf J σ x) i j := fun z g k => by
  simp only [regW_apply]
  rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
  congr 2
  unfold Sf
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hi : i ∈ lk p ∩ J
  · have hj : j ∉ lk p ∩ J := fun hj => h p ⟨hi, hj⟩
    rw [f_blind hf _ _ hj, f_blind hf _ _ hj]
  · rw [update_comm hij, f_blind hf _ _ hi, f_blind hf _ _ hi, add_comm]

section mix

variable {Λ : Finset E} {t : E → E → ℕ} {x s : ℝ} {δ : P → ℝ} {g d : ℕ}
  (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hs1 : s < 1)
  (hone : ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → (univ.filter fun p => i ∈ lk p ∧ j ∈ lk p).card ≤ 1)
  (hloss : ∀ J ⊆ Λ, ∀ σ p, PatchLoss ν (regW hf J σ x) (lk p ∩ J) (δ p))
  (hsum : ∀ i ∈ Λ, ∑ p ∈ univ.filter (fun p => i ∈ lk p), δ p ≤ s)
  (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d)
  (hg : ∀ j, (univ.filter fun i => ∃ p, i ∈ lk p ∧ j ∈ lk p).card ≤ g)
  (ht0 : ∀ a, t a a = 0) (ht1 : ∀ p, ∀ a ∈ lk p, ∀ j ∈ lk p, t a j ≤ 1) (ht : ∀ a p, ∀ i ∈ lk p, ∀ j ∈ lk p, t a i ≤ t a j + 1)

include hf hx hs0 hs1 hone hloss hsum hd hg ht0 ht1 ht in
/-- The change of the mean of a real function that reads only links at distance `≥ n`. -/
theorem real_mix {J : Finset E} (hJ : J ⊆ Λ) {a : E} (ha : a ∉ J) (σ : E → G) (v : G) {n : ℕ} (hn : 1 ≤ n) {ψ : (E → G) → ℝ} (cψ : Continuous ψ) (bψ : ∀ ω, |ψ ω| ≤ 1)
    (hψ : ∀ j, t a j < n → ∀ ω u, ψ (update ω j u) = ψ ω) :
    |(∫ ω, ψ (ov J (update σ a v) ω) * Real.exp (x * Sf f (ov J (update σ a v) ω)) ∂pr ν E) / Zr ν f J (update σ a v) x - (∫ ω, ψ (ov J σ ω) * Real.exp (x * Sf f (ov J σ ω)) ∂pr ν E) / Zr ν f J σ x| ≤
      Real.exp (4 * d * x) * Real.sqrt ((g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s))) ^ (n - 1) := by
  classical
  have cov := continuous_ov (G := G) J σ
  have cS := cont_Sf hf
  set W := regW hf J σ x with hW
  set u : C(E → G, ℝ) := ⟨fun ω => ψ (ov J σ ω), cψ.comp cov⟩ with hu
  set B := univ.filter fun p => a ∈ lk p with hB
  set Δ : (E → G) → ℝ := fun ω => ∑ p ∈ B, (f p (update (ov J σ ω) a v) - f p (ov J σ ω)) with hΔ
  have cΔ : Continuous Δ := continuous_finsetSum _ fun p _ => ((hf.cont p).comp (cov.update a continuous_const)).sub ((hf.cont p).comp cov)
  have hS : ∀ ω, Sf f (ov J (update σ a v) ω) = Δ ω + Sf f (ov J σ ω) := fun ω => by
    rw [ov_turn ha, ← sub_eq_iff_eq_add, hΔ]
    unfold Sf
    rw [← sum_sub_distrib]
    symm
    refine sum_subset_zero_on_sdiff (subset_univ B) (fun p hp => ?_) fun p _ => rfl
    have hp' : a ∉ lk p := fun h => (mem_sdiff.1 hp).2 (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [hf.dep p (x := update (ov J σ ω) a v) (y := ov J σ ω) fun i hi => update_of_ne (show i ≠ a from fun h => hp' (h ▸ (Finset.mem_coe.1 hi))) _ _, sub_self]
  have bΔ : ∀ ω, |Δ ω| ≤ 2 * d := fun ω => by
    calc |Δ ω| ≤ ∑ p ∈ B, |f p (update (ov J σ ω) a v) - f p (ov J σ ω)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ B, (2 : ℝ) := sum_le_sum fun p _ => by
          have h1 := abs_le.1 (hf.le p (update (ov J σ ω) a v)); have h2 := abs_le.1 (hf.le p (ov J σ ω))
          rw [abs_le]; constructor <;> linarith
      _ = B.card * 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have : (B.card : ℝ) ≤ d := by exact_mod_cast hd a
          linarith
  set r : C(E → G, ℝ) := ⟨fun ω => Real.exp (x * Δ ω), Real.continuous_exp.comp (continuous_const.mul cΔ)⟩ with hr
  set K := Real.exp (2 * d * x) with hK
  have K0 : 0 < K := Real.exp_pos _
  have r1 : ∀ ω, r ω ≤ K := fun ω => Real.exp_le_exp.2 (by have := (abs_le.1 (bΔ ω)).2; nlinarith)
  have r2 : ∀ ω, K⁻¹ ≤ r ω := fun ω => by
    rw [hK, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by have := (abs_le.1 (bΔ ω)).1; nlinarith)
  -- the turned means over the weight of the region
  have hψa : ∀ ω, ψ (ov J (update σ a v) ω) = u ω := fun ω => by rw [ov_turn ha, hψ a (by rw [ht0]; omega)]; rfl
  have hw : ∀ ω, Real.exp (x * Sf f (ov J (update σ a v) ω)) = r ω * W.w ω := fun ω => by
    rw [hS, mul_add, Real.exp_add]; rfl
  set Z := ∫ ω, W.w ω ∂pr ν E with hZ
  have Z0 : 0 < Z := int_pos _ W.w.continuous W.pos
  have eZ : Zr ν f J σ x = Z := rfl
  set m := (∫ ω, u ω * W.w ω ∂pr ν E) / Z with hm
  set ψ₀ : C(E → G, ℝ) := u - ContinuousMap.const _ m with hψ₀
  have cW := W.w.continuous
  have iu : Integrable (fun ω => u ω * W.w ω) (pr ν E) := int_c ν (by fun_prop)
  have iW : Integrable (fun ω => W.w ω) (pr ν E) := int_c ν cW
  have h0 : ∫ ω, ψ₀ ω * W.w ω ∂pr ν E = 0 := by
    have e : ∀ ω, ψ₀ ω * W.w ω = u ω * W.w ω - m * W.w ω := fun ω => by simp [hψ₀, sub_mul]
    simp only [e]
    rw [integral_sub iu (iW.const_mul _), integral_const_mul, hm, div_mul_cancel₀ _ Z0.ne', sub_self]
  have freeJ : ∀ {F : (E → G) → ℝ} {j : E}, j ∉ J → ∀ ω k, F (ov J σ (update ω j k)) = F (ov J σ ω) := fun {F j} hj ω k => by
    congr 1; funext i; unfold ov
    by_cases h : i ∈ J
    · have : i ≠ j := fun h' => hj (h' ▸ h)
      simp [h, this]
    · simp [h]
  have ovJ : ∀ {j : E}, j ∈ J → ∀ ω k, ov J σ (update ω j k) = update (ov J σ ω) j k := fun {j} hj ω k => by
    funext i; unfold ov
    by_cases h : i = j
    · subst h; simp [hj]
    · simp [h]
  have hdeep : Deep (t a) n ψ₀ := fun j hj ω k => by
    show ψ (ov J σ (update ω j k)) - m = ψ (ov J σ ω) - m
    by_cases h : j ∈ J
    · rw [ovJ h, hψ j hj]
    · rw [freeJ h (F := ψ)]
  have hrf : ∀ i, 2 ≤ t a i → Free i r := fun i hi ω k => by
    show Real.exp (x * Δ (update ω i k)) = Real.exp (x * Δ ω)
    congr 2
    refine sum_congr rfl fun p hp => ?_
    have hap := (mem_filter.1 hp).2
    have hip : i ∉ lk p := fun h => by have := ht1 p a hap i h; omega
    have hia : i ≠ a := by rintro rfl; rw [ht0] at hi; omega
    by_cases h : i ∈ J
    · rw [ovJ h, update_comm hia, hf.dep p (x := update (update (ov J σ ω) a v) i k) (y := update (ov J σ ω) a v) fun j hj => update_of_ne (show j ≠ i from fun h' => hip (h' ▸ (Finset.mem_coe.1 hj))) _ _,
        hf.dep p (x := update (ov J σ ω) i k) (y := ov J σ ω) fun j hj => update_of_ne (show j ≠ i from fun h' => hip (h' ▸ (Finset.mem_coe.1 hj))) _ _]
    · rw [freeJ h (F := fun η => f p (update η a v) - f p η)]
  have hone' : ∀ i j, i ≠ j → ((univ : Finset P).filter fun p => i ∈ lk p ∩ J ∧ j ∈ lk p ∩ J).card ≤ 1 := fun i j hij => by
    by_cases h : i ∈ J ∧ j ∈ J
    · refine (card_le_card fun p hp => ?_).trans (hone i (hJ h.1) j (hJ h.2) hij)
      have := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, (mem_inter.1 this.1).1, (mem_inter.1 this.2).1⟩
    · rw [filter_eq_empty_iff.2 fun p _ hp => h ⟨(mem_inter.1 hp.1).2, (mem_inter.1 hp.2).2⟩]; simp
  have hsum' : ∀ i, ∑ p ∈ (univ : Finset P).filter (fun p => i ∈ lk p ∩ J), δ p ≤ s := fun i => by
    by_cases h : i ∈ J
    · refine le_trans (le_of_eq (sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl)) (hsum i (hJ h))
      simp [h]
    · rw [filter_eq_empty_iff.2 fun p _ hp => h (mem_inter.1 hp).2]; simpa using hs0
  have key := cov_decay ν W (t a) (univ : Finset P) (fun p => lk p ∩ J) δ hone' (fun i j hij h => reg_splits hf J σ x hij fun p => h p (mem_univ _)) (fun p _ => hloss J hJ σ p) hsum' hs1
    (fun p _ i hi j hj => ht a p i (mem_inter.1 hi).1 j (mem_inter.1 hj).1) (g := g) (fun j => (card_le_card fun i hi => by
      obtain ⟨p, -, h1, h2⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, p, (mem_inter.1 h1).1, (mem_inter.1 h2).1⟩).trans (hg j)) hn r ψ₀ hrf hdeep h0
  set q := (g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s)) with hq
  have q0 : 0 ≤ q := div_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (g : ℝ)])
  have cr := r.continuous
  have cψ₀ := ψ₀.continuous
  have a1 : ∫ ω, r ω ^ 2 * W.w ω ∂pr ν E ≤ K ^ 2 * Z := by
    rw [hZ, ← integral_const_mul]
    refine integral_mono (int_c ν (by fun_prop)) (iW.const_mul _) fun ω => ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((inv_pos.2 K0).le.trans (r2 ω)) (r1 ω) 2) (W.pos ω).le
  have a2 : ∫ ω, ψ₀ ω ^ 2 * W.w ω ∂pr ν E ≤ Z := by
    have e : ∀ ω, ψ₀ ω ^ 2 * W.w ω = u ω ^ 2 * W.w ω - m * (ψ₀ ω * W.w ω) - m * (u ω * W.w ω) := fun ω => by simp [hψ₀]; ring
    simp only [e]
    have i1 : Integrable (fun ω => u ω ^ 2 * W.w ω) (pr ν E) := int_c ν (by fun_prop)
    have i2 : Integrable (fun ω => m * (ψ₀ ω * W.w ω)) (pr ν E) := int_c ν (by fun_prop)
    have i3 : Integrable (fun ω => u ω ^ 2 * W.w ω - m * (ψ₀ ω * W.w ω)) (pr ν E) := i1.sub i2
    rw [integral_sub i3 (iu.const_mul _), integral_sub i1 i2, integral_const_mul, integral_const_mul, h0, mul_zero, sub_zero]
    have e2 : m * ∫ ω, u ω * W.w ω ∂pr ν E = m ^ 2 * Z := by
      have : ∫ ω, u ω * W.w ω ∂pr ν E = m * Z := by rw [hm, div_mul_cancel₀ _ Z0.ne']
      rw [this]; ring
    have e3 : ∫ ω, u ω ^ 2 * W.w ω ∂pr ν E ≤ Z := integral_mono i1 iW fun ω => by
      have := bψ (ov J σ ω)
      have h2 : u ω ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
      exact mul_le_of_le_one_left (W.pos ω).le h2
    have : 0 ≤ m ^ 2 * Z := by positivity
    linarith
  have a3 : |∫ ω, r ω * ψ₀ ω * W.w ω ∂pr ν E| ≤ K * Z * Real.sqrt q ^ (n - 1) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine key.trans ?_
    calc _ ≤ K ^ 2 * Z * (q ^ (n - 1) * Z) := mul_le_mul a1 (mul_le_mul_of_nonneg_left a2 (by positivity)) (mul_nonneg (by positivity) (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (W.pos ω).le)) (by positivity)
      _ = (K * Z * Real.sqrt q ^ (n - 1)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt q0]; ring
  set Z' := ∫ ω, r ω * W.w ω ∂pr ν E with hZ'
  have a4 : K⁻¹ * Z ≤ Z' := by
    rw [hZ, ← integral_const_mul]
    exact integral_mono (iW.const_mul _) (int_c ν (by fun_prop)) fun ω => mul_le_mul_of_nonneg_right (r2 ω) (W.pos ω).le
  have Z0' : 0 < Z' := (mul_pos (inv_pos.2 K0) Z0).trans_le a4
  have eZ' : Zr ν f J (update σ a v) x = Z' := by unfold Zr; simp only [hw]; rfl
  have e5 : (∫ ω, ψ (ov J (update σ a v) ω) * Real.exp (x * Sf f (ov J (update σ a v) ω)) ∂pr ν E) = (∫ ω, r ω * ψ₀ ω * W.w ω ∂pr ν E) + m * Z' := by
    rw [hZ', ← integral_const_mul, ← integral_add (int_c ν (by fun_prop)) (int_c ν (by fun_prop))]
    congr 1; funext ω
    rw [hψa, hw]; simp [hψ₀]; ring
  have e6 : (∫ ω, ψ (ov J σ ω) * Real.exp (x * Sf f (ov J σ ω)) ∂pr ν E) / Zr ν f J σ x = m := rfl
  rw [e6, eZ', e5, add_div, mul_div_cancel_right₀ _ Z0'.ne', add_sub_cancel_right, abs_div, abs_of_pos Z0', div_le_iff₀ Z0']
  refine a3.trans ?_
  have e7 : Real.exp (4 * d * x) = K * K := by rw [hK, ← Real.exp_add]; congr 1; ring
  have a5 : Z ≤ K * Z' := by rwa [inv_mul_le_iff₀ K0] at a4
  have p0 : 0 ≤ Real.sqrt q ^ (n - 1) := by positivity
  calc K * Z * Real.sqrt q ^ (n - 1) ≤ K * (K * Z') * Real.sqrt q ^ (n - 1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a5 K0.le) p0
    _ = _ := by rw [e7]; ring

include hx hs0 hs1 hone hloss hsum hd hg ht0 ht1 ht in
/-- **Mixing from the losses.** -/
theorem mix_of_loss (hg0 : 1 ≤ g) : Mix ν f Λ t x (2 * Real.exp (4 * d * x) / Real.sqrt ((g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s)))) (Real.sqrt ((g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s)))) := by
  intro J hJ a ha σ v n hn ψ cψ bψ hψ
  set κ := Real.sqrt ((g : ℝ) ^ 2 / ((g : ℝ) ^ 2 + (1 - s))) with hκ
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have κ0 : 0 < κ := Real.sqrt_pos.2 (div_pos (by positivity) (by nlinarith))
  have cE : ∀ σ : E → G, Continuous fun ω => (Real.exp (x * Sf f (ov J σ ω)) : ℂ) := fun σ => Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ((cont_Sf hf).comp (continuous_ov J σ))))
  have hi : ∀ σ : E → G, Integrable (fun ω => ψ (ov J σ ω) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ)) (pr ν E) := fun σ => intC ν ((cψ.comp (continuous_ov J σ)).mul (cE σ))
  have re : ∀ σ, (em ν f J σ x ψ).re = (∫ ω, (ψ (ov J σ ω)).re * Real.exp (x * Sf f (ov J σ ω)) ∂pr ν E) / Zr ν f J σ x := fun σ => by
    unfold em
    rw [Complex.div_ofReal_re]
    congr 1
    have := integral_re (hi σ)
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at this
    exact this.symm
  have im : ∀ σ, (em ν f J σ x ψ).im = (∫ ω, (ψ (ov J σ ω)).im * Real.exp (x * Sf f (ov J σ ω)) ∂pr ν E) / Zr ν f J σ x := fun σ => by
    unfold em
    rw [Complex.div_ofReal_im]
    congr 1
    have := integral_im (hi σ)
    simp only [RCLike.im_to_complex, Complex.im_mul_ofReal] at this
    exact this.symm
  have h1 := real_mix ν hf hx hs0 hs1 hone hloss hsum hd hg ht0 ht1 ht hJ ha σ v hn (ψ := fun ω => (ψ ω).re) (Complex.continuous_re.comp cψ) (fun ω => (Complex.abs_re_le_norm _).trans (bψ ω)) fun j hj ω u => by simp only [hψ j hj]
  have h2 := real_mix ν hf hx hs0 hs1 hone hloss hsum hd hg ht0 ht1 ht hJ ha σ v hn (ψ := fun ω => (ψ ω).im) (Complex.continuous_im.comp cψ) (fun ω => (Complex.abs_im_le_norm _).trans (bψ ω)) fun j hj ω u => by simp only [hψ j hj]
  rw [← re, ← re, ← Complex.sub_re] at h1
  rw [← im, ← im, ← Complex.sub_im] at h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← hκ] at h1 h2
  calc _ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ Real.exp (4 * d * x) * κ ^ k + Real.exp (4 * d * x) * κ ^ k := add_le_add h1 h2
    _ = _ := by rw [pow_succ]; field_simp; ring

end mix

end RH.GapToStrip

end

#print axioms RH.GapToStrip.mix_of_loss
