import Vendor.Whole.Dec31.UnfoldedOnly.Time
import Vendor.Whole.Dec30.EinsteinLimit.Only

/-!
# The tested law at one value of Planck's constant: the integral over the time

Twenty-first file of the second half of Root II on the unfolded lattice.

* **`step_U`**: at one value of `ħ` the two sides of the tested law differ by at most a constant times the integral of `err` over the time.
* `cont_far`, `cont_rie`: what is far, and the error of the sum over the arc, are continuous in the time.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ CutF Path cur dθ dt im_tileC coe_mem_tileC ptsN tendsto_ptsN ptsN_facts tendsto_riemann obsO)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

section step

variable {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {U : Set ℂ} {α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ : ℝ} {h : Test L}

/-- The error of the sum over the arc is continuous in the time. -/
theorem cont_rie (hL : 0 < L) (hw : Path L σ τ w) (n : ℕ) : ContinuousOn (rie L n h α β w) (Icc σ τ) := by
  have c1 := hw.cont_int hL α β (1, 0) h.2.1.continuous
  have c2 := hw.cont_cur α β (1, 0)
  have c3 : ∀ j : Fin (n + 1), ContinuousOn (fun t => cur α β (w (t, pls L n j)) (dt w (t, pls L n j))) (Icc σ τ) := fun j =>
    c2.comp (f := fun t : ℝ => (t, pls L n j)) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
  exact (c1.sub (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_const.mul (c3 j)))).abs

/-- **The tested law at one value of Planck's constant.** -/
theorem step_U (hl : Loc L σ τ w χ χ₂ K K₂ U α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ h) {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {E : ℝ} (hE0 : 0 ≤ E) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo σ τ) :
    ∃ Kc ρ₀ Y : ℝ, 0 ≤ Kc ∧ 0 < ρ₀ ∧ 0 ≤ Y ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ j₀ : Fin (n + 1), j₀ ∈ arcJ L n A₀ A₁ ∧ ∀ {ħ μ ρ a' b' : ℝ} (hħ : 0 < ħ) {q : ℝ → QU n 1} {e : ℝ → ℝ}, kap L ħ n ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → a' < σ → τ < b' →
      (sysU hl.hL hħ n).SolOn q a' b' → (∀ t ∈ Icc σ τ, ‖embU n 1 (q t)‖ = 1) → (∀ t ∈ Icc σ τ, kap L ħ n * en (epl ħ t) (q t) ≤ E) → ContinuousOn e (Icc σ τ) → (∀ t ∈ Icc σ τ, 0 ≤ e t) →
        (∀ t ∈ Icc σ τ, ∫ z, thF b (arcJ L n A₀ A₁) (smq L n w t) ρ j₀ z ^ 2 * ‖embU n 1 (q t) z‖ ^ 2 ∂muU n ≤ e t) →
          |(∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))) - ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤
            Kc * ∫ t in σ..τ, err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) (e t)) (rie L n h α β w t) √((E + 1) / μ) := by
  obtain ⟨Kc, ρ₀, Y, B, Bf, hKc, hρ₀, hY, n₀, key0⟩ := at_time hl hb hE0
  have hL := hl.hL
  have hστ := hl.hσ
  have hw := hl.hw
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
    exact ⟨max a (max b c), (norm_nonneg _).trans ((ha σ a0).trans (le_max_left _ _)), fun t ht => ⟨(ha t ht).trans (le_max_left _ _), (hb t ht).trans ((le_max_left _ _).trans (le_max_right _ _)), (hc t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have end0 : ∀ t ∉ Ioo σ τ, φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have hn : t ∉ tsupport φ := fun h => ht (hφs h)
    refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
    have : φ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with x hx using image_eq_zero_of_notMem_tsupport hx
    rw [this.deriv_eq]; simp
  refine ⟨M * (3 * Kc), ρ₀, Y, by positivity, hρ₀, hY, n₀, fun n hn => ?_⟩
  obtain ⟨hj, hk, j₀, hj₀, key1⟩ := key0 n hn
  refine ⟨j₀, hj₀, fun {ħ μ ρ a' b'} hħ {q e} hκ hμ hρ hρρ haσ hτb hq hq1 hqE ce e0 he => ?_⟩
  -- the two functions extended to all times
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => deriv φ t * J t - φ t * Real.exp (-2 * t) * I t := ⟨_, rfl⟩
  have cg : ContinuousOn g (Icc σ τ) := hg ▸ (hφ'.continuous.continuousOn.mul cJ).sub ((hφ.continuous.mul (by fun_prop)).continuousOn.mul cI)
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun t => err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) (e t)) (rie L n h α β w t) √((E + 1) / μ) := ⟨_, rfl⟩
  have cF : ContinuousOn (fun t => √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) (e t))) (Icc σ τ) := Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.mul ce).add continuousOn_const)
  have cr : ContinuousOn r (Icc σ τ) := hr ▸ ((continuousOn_const.add cF).add (cF.pow 2)).add (cont_rie hL hw n)
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ → ℝ, g₁ = IccExtend hστ.le ((Icc σ τ).restrict g) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ → ℝ, r₁ = IccExtend hστ.le ((Icc σ τ).restrict r) := ⟨_, rfl⟩
  have cg₁ : Continuous g₁ := hg₁ ▸ (continuousOn_iff_continuous_restrict.1 cg).Icc_extend'
  have cr₁ : Continuous r₁ := hr₁ ▸ (continuousOn_iff_continuous_restrict.1 cr).Icc_extend'
  have eg : ∀ t ∈ Icc σ τ, g₁ t = g t := fun t ht => by rw [hg₁, IccExtend_of_mem hστ.le _ ht]; rfl
  have er : ∀ t ∈ Icc σ τ, r₁ t = r t := fun t ht => by rw [hr₁, IccExtend_of_mem hστ.le _ ht]; rfl
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = mF hL hħ hl.cut hj h μ q := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = gF hL hħ w α β hk h μ q := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun t => φ t * m t - deriv φ t * G t - ∫ s in σ..t, g₁ s := ⟨_, rfl⟩
  have key : ∀ t ∈ Icc σ τ, ∃ P' : ℝ, HasDerivWithinAt P P' (Icc σ τ) t ∧ ‖P'‖ ≤ M * (3 * Kc) * r₁ t := fun t ht => by
    obtain ⟨m', G', a1, a2, a3, a4, a5⟩ := key1 hħ hκ hμ hρ hρρ ht ⟨haσ.trans_le ht.1, ht.2.trans_lt hτb⟩ hq (hq1 t ht) (hqE t ht) (he t ht)
    rw [← hm] at a1 a4
    rw [← hG] at a2 a5
    have a6 : HasDerivAt (fun t => ∫ s in σ..t, g₁ s) (g₁ t) t := (cg₁.integral_hasStrictDerivAt σ t).hasDerivAt
    have a7 : HasDerivAt P (deriv φ t * m t + φ t * m' - (deriv (deriv φ) t * G t + deriv φ t * G') - g₁ t) t := by
      rw [hP]; exact (((dφ t).mul a1).sub ((dφ' t).mul a2)).sub a6
    refine ⟨_, a7.hasDerivWithinAt, ?_⟩
    obtain ⟨b1, b2, b3⟩ := hM t ht
    have eJ : ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) = J t := by rw [hJ]
    have eI : ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) = I t := by rw [hI]
    have eQ : err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) (e t)) (rie L n h α β w t) √((E + 1) / μ) = r₁ t := by rw [er t ht, hr]
    rw [eI, eQ] at a3
    rw [eJ, eQ] at a4
    rw [eQ] at a5
    rw [eg t ht, hg]
    have e1 : deriv φ t * m t + φ t * m' - (deriv (deriv φ) t * G t + deriv φ t * G') - (deriv φ t * J t - φ t * Real.exp (-2 * t) * I t) =
        φ t * (m' + Real.exp (-2 * t) * I t) - deriv φ t * (G' - m t + J t) - deriv (deriv φ) t * G t := by ring
    rw [e1, Real.norm_eq_abs]
    have c1 := mul_le_mul b1 a3 (abs_nonneg _) hM0
    have c2 := mul_le_mul b2 a4 (abs_nonneg _) hM0
    have c3 := mul_le_mul b3 a5 (abs_nonneg _) hM0
    rw [← abs_mul] at c1 c2 c3
    have d1 := abs_sub (φ t * (m' + Real.exp (-2 * t) * I t) - deriv φ t * (G' - m t + J t)) (deriv (deriv φ) t * G t)
    have d2 := abs_sub (φ t * (m' + Real.exp (-2 * t) * I t)) (deriv φ t * (G' - m t + J t))
    linarith
  choose! P' hP1 hP2 using key
  obtain ⟨B₃, hB₃⟩ : ∃ B : ℝ → ℝ, B = fun t => M * (3 * Kc) * ∫ s in σ..t, r₁ s := ⟨_, rfl⟩
  have dB : ∀ t, HasDerivAt B₃ (M * (3 * Kc) * r₁ t) t := fun t => hB₃ ▸ (cr₁.integral_hasStrictDerivAt σ t).hasDerivAt.const_mul _
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := P) (f' := P') (a := σ) (b := τ) (fun t ht => (hP1 t ht).continuousWithinAt)
    (fun t ht => (hP1 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) (B := B₃) (B' := fun t => M * (3 * Kc) * r₁ t)
    (by rw [hP, hB₃]; simp [(end0 σ (fun h => lt_irrefl _ h.1)).1, (end0 σ (fun h => lt_irrefl _ h.1)).2]) (fun t _ => (dB t).continuousAt.continuousWithinAt) (fun t _ => (dB t).hasDerivWithinAt)
    (fun t ht => hP2 t ⟨ht.1, ht.2.le⟩) (right_mem_Icc.2 hστ.le)
  have e2 : P τ = -∫ s in σ..τ, g₁ s := by rw [hP]; simp [(end0 τ (fun h => lt_irrefl _ h.2)).1, (end0 τ (fun h => lt_irrefl _ h.2)).2]
  have hu : uIcc σ τ = Icc σ τ := uIcc_of_le hστ.le
  have e3 : ∫ s in σ..τ, g₁ s = ∫ s in σ..τ, g s := intervalIntegral.integral_congr fun t ht => eg t (hu ▸ ht)
  have e4 : ∫ s in σ..τ, r₁ s = ∫ s in σ..τ, err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) (e s)) (rie L n h α β w s) √((E + 1) / μ) := intervalIntegral.integral_congr fun t ht => by rw [er t (hu ▸ ht), hr]
  rw [e2, norm_neg, e3, hB₃] at hfin
  simp only [e4] at hfin
  have i1 : IntervalIntegrable (fun t => deriv φ t * J t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ hφ'.continuous.continuousOn.mul cJ)
  have i2 : IntervalIntegrable (fun t => φ t * Real.exp (-2 * t) * I t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ (hφ.continuous.mul (by fun_prop)).continuousOn.mul cI)
  rw [hg, intervalIntegral.integral_sub i1 i2, Real.norm_eq_abs, hJ, hI] at hfin
  beta_reduce at hfin
  exact hfin

/-! ## 1. What is far, along the time -/

/-- **What is far is continuous in the time.** -/
theorem cont_far (hw : Path L σ τ w) {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {n : ℕ} {J : Finset (Fin (n + 1))} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y) {j₀ : Fin (n + 1)} (hj₀ : j₀ ∈ J) (hin : ∀ t ∈ Icc σ τ, ∀ j ∈ J, ∀ z : ℂ, ‖z - smq L n w t j‖ ≤ ρ → z ∈ EinsteinLimit.tileC ∧ z.im ≤ Y)
    {y : ℝ → HU n} (hy : ContinuousOn y (Icc σ τ)) : ContinuousOn (fun t => ∫ z, thF b J (smq L n w t) ρ j₀ z ^ 2 * ‖y t z‖ ^ 2 ∂muU n) (Icc σ τ) := by
  -- the function at a fixed configuration
  have pt : ∀ z : Cf n, ContinuousOn (fun t => thF b J (smq L n w t) ρ j₀ z) (Icc σ τ) := fun z => by
    have c1 : ∀ j, ContinuousOn (fun t => smq L n w t j) (Icc σ τ) := fun j => hw.cont.comp (f := fun t : ℝ => (t, pls L n j)) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
    refine continuousOn_const.sub ?_
    by_cases h : ∃ g : W, g • z ∈ gset j₀
    · obtain ⟨g, hg⟩ := h
      simp only [tg_of_mem hg, prF, siteU, bq]
      exact continuousOn_finsetProd _ fun j _ => hb.smooth.continuous.comp_continuousOn ((continuousOn_const.sub (c1 j)).const_smul ρ⁻¹)
    · simp only [tg_of_not h]; exact continuousOn_const
  have hF : ∀ t ∈ Icc σ τ, Far (thF b J (smq L n w t) ρ j₀) (1 + 2 * (Y * D * ρ⁻¹)) := fun t ht => (far_th hb hρ (hin t ht) hj₀ hY).1
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun t => ∫ z, thF b J (smq L n w t) ρ j₀ z ^ 2 * ‖y t z‖ ^ 2 ∂muU n := ⟨_, rfl⟩
  have val : ∀ t (ht : t ∈ Icc σ τ) (x : HU n), ‖(hF t ht).cut x‖ ^ 2 = ∫ z, thF b J (smq L n w t) ρ j₀ z ^ 2 * ‖x z‖ ^ 2 ∂muU n := fun t ht x => by
    rw [norm_sq_ae (EventuallyEq.refl _ _)]
    refine integral_congr_ae (((hF t ht).cut_ae x).mono fun z hz => ?_)
    have hz' : (hF t ht).cut x z = (thF b J (smq L n w t) ρ j₀ z : ℂ) * x z := hz
    simp only [hz', norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← hN]
  intro t ht
  -- the state fixed
  have l1 : Tendsto (fun s => ∫ z, thF b J (smq L n w s) ρ j₀ z ^ 2 * ‖y t z‖ ^ 2 ∂muU n) (𝓝[Icc σ τ] t) (𝓝 (N t)) := by
    rw [hN]
    have iy := integrable_sq (y t)
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖y t z‖ ^ 2) ?_ ?_ iy (ae_of_all _ fun z => (((pt z) t ht).tendsto.pow 2).mul_const _)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have cs : Continuous (thF b J (smq L n w s) ρ j₀) := (Complex.continuous_re.comp (hF s hs).inv.smooth.c1.continuous).congr fun z => Complex.ofReal_re _
      exact (cs.pow 2).aestronglyMeasurable.mul iy.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ((hF s hs).nonneg z) ((hF s hs).le_one z))
  -- square roots
  have l2 : Tendsto (fun s => √(∫ z, thF b J (smq L n w s) ρ j₀ z ^ 2 * ‖y t z‖ ^ 2 ∂muU n)) (𝓝[Icc σ τ] t) (𝓝 √(N t)) := (Real.continuous_sqrt.tendsto _).comp l1
  have l3 : Tendsto (fun s => ‖y s - y t‖) (𝓝[Icc σ τ] t) (𝓝 0) := by
    have := ((hy t ht).tendsto.sub_const (y t)).norm
    simpa using this
  have l4 : Tendsto (fun s => √(N s)) (𝓝[Icc σ τ] t) (𝓝 √(N t)) := by
    have l5 : Tendsto (fun s => √(N s) - √(∫ z, thF b J (smq L n w s) ρ j₀ z ^ 2 * ‖y t z‖ ^ 2 ∂muU n)) (𝓝[Icc σ τ] t) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ l3
      filter_upwards [self_mem_nhdsWithin] with s hs
      have e1 : √(N s) = ‖(hF s hs).cut (y s)‖ := by rw [hN]; beta_reduce; rw [← val s hs, Real.sqrt_sq (norm_nonneg _)]
      have e2 : √(∫ z, thF b J (smq L n w s) ρ j₀ z ^ 2 * ‖y t z‖ ^ 2 ∂muU n) = ‖(hF s hs).cut (y t)‖ := by rw [← val s hs, Real.sqrt_sq (norm_nonneg _)]
      rw [e1, e2]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]
      exact (norm_bmul_le _ _ _).trans (by rw [one_mul])
    have := l5.add l2
    simpa using this
  have l6 := l4.pow 2
  have nn : ∀ s, 0 ≤ N s := fun s => by rw [hN]; exact integral_nonneg fun z => by positivity
  rw [Real.sq_sqrt (nn t)] at l6
  exact l6.congr fun s => Real.sq_sqrt (nn s)

end step

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.step_U
#print axioms RH.GravityLaw.UnfoldedOnly.cont_far
