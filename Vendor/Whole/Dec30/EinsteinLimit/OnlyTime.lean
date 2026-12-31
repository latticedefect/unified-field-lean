import Vendor.Whole.Dec30.EinsteinLimit.OnlyVel

/-!
# The two tested conservation laws at one value of `ħ`

**`weak_step`**: for a slow curve near the path the tested law `∫ φ' ∫ h ⟨k(w), w_t⟩ = ∫ φ e^{−2t} ∫ h' ⟨k(w), w_θ⟩` holds up to a constant times the integral of the errors `errQ` over the time. The constant depends on the path and on the test functions, and not on `ħ`, the number of points or the curve.

With `m` the current and `G` the function `velG`, the derivative of `φ m − φ' G − ∫ (φ' J − φ e^{−2s} I)` is `φ (m' + e^{−2t} I) − φ' (G' − m + J) − φ'' G`, and each bracket is an error by `current_law` and `velocity_law`. The function is `0` at the first time, and minus the defect of the law at the last.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## 1. One value of `ħ` -/

/-- The derivative of the current along a slow curve. -/
theorem Slow.current_deriv {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)} (hS : Slow T L ħ n σ τ V y k μ s η E F F')
    {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin (n + 1) → ℝ) {t : ℝ} (ht : t ∈ Icc σ τ) :
    HasDerivWithinAt (fun s => ħ * (⟪cv none (F s), XF hχ α β h (F s)⟫_ℂ).im) (2 * ħ * (⟪cv none (F' t), XF hχ α β h (F t)⟫_ℂ).im) (Icc σ τ) t := by
  have h3 := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (((hS.deriv (cv none)).1 t ht).inner ℂ ((hS.deriv (XF hχ α β h)).1 t ht))).const_mul ħ
  refine h3.congr_deriv ?_
  show ħ * (⟪cv none (F t), XF hχ α β h (F' t)⟫_ℂ + ⟪cv none (F' t), XF hχ α β h (F t)⟫_ℂ).im = _
  rw [XF_anti, ← inner_conj_symm (XF hχ α β h (F t)), Complex.add_im, Complex.neg_im, Complex.conj_im]
  ring

/-- **The tested laws hold at one value of `ħ` up to the mean of the errors**, for every slow curve near the path. -/
theorem weak_step {L σ τ E ρ₁ : ℝ} (hL : 0 < L) (hστ : σ < τ) (hE : 0 ≤ E) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hρ₁ : 0 < ρ₁)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) (h : Test L) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo σ τ) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {κ : Type*} {T : WaveSystem κ} {ħ k μ ρ : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {F F' : ℝ → Core (n + 1)} {e : ℝ → ℝ}, 1 ≤ n → 0 < ħ →
      ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → Slow T L ħ n σ τ V y k μ (slowS L ħ n σ τ) ħ E F F' → ‖y‖ = 1 → ContinuousOn e (Icc σ τ) →
        (∀ t ∈ Icc σ τ, ‖indV (measurableSet_far (ρ / 2) (smp' L n w t)) (V t σ y)‖ ≤ e t) → (∀ t ∈ Icc σ τ, e t ≤ 1) →
          |(∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))) - ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤
            C * ∫ t in σ..τ, errQ ħ n k μ ρ (e t) := by
  obtain ⟨C₁, ρ₂, hC₁, hρ₂, h1⟩ := current_law hL hστ.le hE hw hχ hρ₁ hU α β h
  obtain ⟨C₂, ρ₃, hC₂, hρ₃, h2⟩ := velocity_law hL hE hw hχ hρ₁ hU α β h
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t => ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, I = fun t => ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  have cJ : ContinuousOn J (Icc σ τ) := hJ ▸ hw.cont_int hL α β (1, 0) h.2.1.continuous
  have cI : ContinuousOn I (Icc σ τ) := hI ▸ hw.cont_int hL α β (0, 1) (Test.D h).2.1.continuous
  have dφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hφ.differentiable (by simp) t).hasDerivAt
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have dφ' : ∀ t, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t => (hφ'.differentiable (by simp) t).hasDerivAt
  have cφ'' : Continuous (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hφ').2.continuous
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc σ τ, |φ t| ≤ M ∧ |deriv φ t| ≤ M ∧ |deriv (deriv φ) t| ≤ M := by
    obtain ⟨a, ha⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn hφ'.continuous.continuousOn
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn cφ''.continuousOn
    have a0 : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
    refine ⟨max a (max b c), (norm_nonneg _).trans ((ha σ a0).trans (le_max_left _ _)), fun t ht => ⟨(ha t ht).trans (le_max_left _ _), (hb t ht).trans ((le_max_left _ _).trans (le_max_right _ _)), (hc t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have end0 : ∀ t ∉ Ioo σ τ, φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have hn : t ∉ tsupport φ := fun h => ht (hφs h)
    refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
    have : φ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with x hx using image_eq_zero_of_notMem_tsupport hx
    rw [this.deriv_eq]; simp
  refine ⟨M * (C₁ + 2 * C₂), min ρ₂ ρ₃, by positivity, by positivity, fun {κ T ħ k μ ρ n V y F F' e} hn hħ hx hk hk1 hμ hρ hρρ hS hy ce he he1 => ?_⟩
  have hρ₂' : ρ ≤ ρ₂ := hρρ.trans (min_le_left _ _)
  have hρ₃' : ρ ≤ ρ₃ := hρρ.trans (min_le_right _ _)
  -- the two functions extended to all times
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => deriv φ t * J t - φ t * Real.exp (-2 * t) * I t := ⟨_, rfl⟩
  have cg : ContinuousOn g (Icc σ τ) := hg ▸ (hφ'.continuous.continuousOn.mul cJ).sub ((hφ.continuous.mul (by fun_prop)).continuousOn.mul cI)
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun t => errQ ħ n k μ ρ (e t) := ⟨_, rfl⟩
  have cq : ContinuousOn q (Icc σ τ) := hq ▸ continuousOn_const.add (continuousOn_const.mul (ce.add continuousOn_const))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ → ℝ, g₁ = IccExtend hστ.le ((Icc σ τ).restrict g) := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ → ℝ, q₁ = IccExtend hστ.le ((Icc σ τ).restrict q) := ⟨_, rfl⟩
  have cg₁ : Continuous g₁ := hg₁ ▸ (continuousOn_iff_continuous_restrict.1 cg).Icc_extend'
  have cq₁ : Continuous q₁ := hq₁ ▸ (continuousOn_iff_continuous_restrict.1 cq).Icc_extend'
  have eg : ∀ t ∈ Icc σ τ, g₁ t = g t := fun t ht => by rw [hg₁, IccExtend_of_mem hστ.le _ ht]; rfl
  have eq : ∀ t ∈ Icc σ τ, q₁ t = q t := fun t ht => by rw [hq₁, IccExtend_of_mem hστ.le _ ht]; rfl
  -- the function of the time
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun s => ħ * (⟪cv none (F s), XF hχ α β (wts L n h) (F s)⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = velG L n χ α β h w F := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun t => φ t * m t - deriv φ t * G t - ∫ s in σ..t, g₁ s := ⟨_, rfl⟩
  have key : ∀ t ∈ Icc σ τ, ∃ P' : ℝ, HasDerivWithinAt P P' (Icc σ τ) t ∧ ‖P'‖ ≤ M * (C₁ + 2 * C₂) * q₁ t := fun t ht => by
    have a1 := h1 ht hn hħ hx hk hk1 hμ hρ hρ₂' hS hy (he t ht) (he1 t ht)
    obtain ⟨a2, G', a3, a4⟩ := h2 ht hħ hx hk hk1 hμ hρ hρ₃' hS hy (he t ht) (he1 t ht)
    have a5 := hS.current_deriv hχ α β (wts L n h) ht
    rw [← hm] at a5
    rw [← hG] at a2 a3
    have a6 : HasDerivWithinAt (fun t => ∫ s in σ..t, g₁ s) (g₁ t) (Icc σ τ) t := (cg₁.integral_hasStrictDerivAt σ t).hasDerivAt.hasDerivWithinAt
    have a7 : HasDerivWithinAt P (deriv φ t * m t + φ t * (2 * ħ * (⟪cv none (F' t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im) - (deriv (deriv φ) t * G t + deriv φ t * G') - g₁ t) (Icc σ τ) t := by
      rw [hP]; exact (((dφ t).hasDerivWithinAt.mul a5).sub ((dφ' t).hasDerivWithinAt.mul a3)).sub a6
    refine ⟨_, a7, ?_⟩
    obtain ⟨b1, b2, b3⟩ := hM t ht
    have eJ : ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) = J t := by rw [hJ]
    have eI : ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) = I t := by rw [hI]
    have em : ħ * (⟪cv none (F t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im = m t := by rw [hm]
    rw [eJ, em] at a4
    rw [eI] at a1
    obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = 2 * ħ * (⟪cv none (F' t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im := ⟨_, rfl⟩
    rw [← hm'] at a1 ⊢
    have eQ : errQ ħ n k μ ρ (e t) = q₁ t := by rw [eq t ht, hq]
    rw [eQ] at a1 a2 a4
    have q0 : 0 ≤ C₁ * q₁ t := (abs_nonneg _).trans a1
    have q0' : 0 ≤ C₂ * q₁ t := (abs_nonneg _).trans a2
    rw [eg t ht, hg]
    have e1 : deriv φ t * m t + φ t * m' - (deriv (deriv φ) t * G t + deriv φ t * G') - (deriv φ t * J t - φ t * Real.exp (-2 * t) * I t) =
        φ t * (m' + Real.exp (-2 * t) * I t) - deriv φ t * (G' - m t + J t) - deriv (deriv φ) t * G t := by ring
    rw [e1, Real.norm_eq_abs]
    have c1 := mul_le_mul b1 a1 (abs_nonneg _) hM0
    have c2 := mul_le_mul b2 a4 (abs_nonneg _) hM0
    have c3 := mul_le_mul b3 a2 (abs_nonneg _) hM0
    rw [← abs_mul] at c1 c2 c3
    have d1 := abs_sub (φ t * (m' + Real.exp (-2 * t) * I t) - deriv φ t * (G' - m t + J t)) (deriv (deriv φ) t * G t)
    have d2 := abs_sub (φ t * (m' + Real.exp (-2 * t) * I t)) (deriv φ t * (G' - m t + J t))
    linarith
  choose! P' hP1 hP2 using key
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun t => M * (C₁ + 2 * C₂) * ∫ s in σ..t, q₁ s := ⟨_, rfl⟩
  have dB : ∀ t, HasDerivAt B (M * (C₁ + 2 * C₂) * q₁ t) t := fun t => hB ▸ (cq₁.integral_hasStrictDerivAt σ t).hasDerivAt.const_mul _
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := P) (f' := P') (a := σ) (b := τ) (fun t ht => (hP1 t ht).continuousWithinAt)
    (fun t ht => (hP1 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) (B := B) (B' := fun t => M * (C₁ + 2 * C₂) * q₁ t)
    (by rw [hP, hB]; simp [(end0 σ (fun h => lt_irrefl _ h.1)).1, (end0 σ (fun h => lt_irrefl _ h.1)).2]) (fun t _ => (dB t).continuousAt.continuousWithinAt) (fun t _ => (dB t).hasDerivWithinAt)
    (fun t ht => hP2 t ⟨ht.1, ht.2.le⟩) (right_mem_Icc.2 hστ.le)
  have e2 : P τ = -∫ s in σ..τ, g₁ s := by rw [hP]; simp [(end0 τ (fun h => lt_irrefl _ h.2)).1, (end0 τ (fun h => lt_irrefl _ h.2)).2]
  have hu : uIcc σ τ = Icc σ τ := uIcc_of_le hστ.le
  have e3 : ∫ s in σ..τ, g₁ s = ∫ s in σ..τ, g s := intervalIntegral.integral_congr fun t ht => eg t (hu ▸ ht)
  have e4 : ∫ s in σ..τ, q₁ s = ∫ s in σ..τ, errQ ħ n k μ ρ (e s) := intervalIntegral.integral_congr fun t ht => by rw [eq t (hu ▸ ht), hq]
  rw [e2, norm_neg, e3, hB] at hfin
  simp only [e4] at hfin
  have i1 : IntervalIntegrable (fun t => deriv φ t * J t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ hφ'.continuous.continuousOn.mul cJ)
  have i2 : IntervalIntegrable (fun t => φ t * Real.exp (-2 * t) * I t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ (hφ.continuous.mul (by fun_prop)).continuousOn.mul cI)
  rw [hg, intervalIntegral.integral_sub i1 i2, Real.norm_eq_abs, hJ, hI] at hfin
  beta_reduce at hfin
  exact hfin

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Slow.current_deriv
#print axioms RH.GravityLaw.EinsteinLimit.weak_step
