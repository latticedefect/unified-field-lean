import Vendor.Whole.Dec30.EinsteinLimit.OnlyMean
import Vendor.Whole.Dec30.EinsteinLimit.OnlyPde

/-!
# Bounds for the velocity law that are the same at all times

* **`vel_bounds`**: one constant `K` bounds the function `uF`, its derivative in the time, and the field `Dv` (the hyperbolic gradient of `uF` minus the field of the current); within `ρ` of the path they are at most `K ρ`.
* **`riemann_path`**: the sums over the points of `h ⟨k(w), w_t⟩` are within `K/(n + 1)` of the integral, for all times.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## 1. Bounds along the path, the same at all times -/

theorem gradC₁_uF_out {χ : ℂ → ℝ} (α β : ℝ) (w : ℂ) {z : ℂ} (hz : z ∉ tsupport χ) : gradC₁ (uF χ α β w) z = 0 := by
  have h : uF χ α β w =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with x hx
    rw [uF, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [gradC₁, h.fderiv_eq]; simp

theorem fderiv_uF {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (w z v : ℂ) :
    fderiv ℝ (uF χ α β w) z v = χ z * (cp α β w * v.re + cq β w * v.im) + (cp α β w * (z.re - w.re) + cq β w * (z.im - w.im)) * fderiv ℝ χ z v := by
  have h1 : HasFDerivAt χ (fderiv ℝ χ z) z := (hχ.smooth.differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => cp α β w * (z.re - w.re) + cq β w * (z.im - w.im)) (cp α β w • Complex.reCLM + cq β w • Complex.imCLM) z :=
    ((Complex.reCLM.hasFDerivAt.sub_const w.re).const_mul (cp α β w)).add ((Complex.imCLM.hasFDerivAt.sub_const w.im).const_mul (cq β w))
  have h3 := (h1.mul h2).fderiv
  rw [show uF χ α β w = fun z => χ z * (cp α β w * (z.re - w.re) + cq β w * (z.im - w.im)) from rfl]
  rw [show (fun z => χ z * (cp α β w * (z.re - w.re) + cq β w * (z.im - w.im))) = χ * fun z => cp α β w * (z.re - w.re) + cq β w * (z.im - w.im) from rfl, h3]
  simp [smul_eq_mul]
  ring

/-- The field whose length has to be small: the hyperbolic gradient of `uF` minus the field of the current. -/
def Dv (χ : ℂ → ℝ) (α β : ℝ) (w z : ℂ) : ℂ := ((z.im ^ 2 : ℝ) : ℂ) * gradC₁ (uF χ α β w) z - vf χ α β z

theorem continuous_gradC₁ {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradC₁ g) := by
  have h : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  unfold gradC₁
  exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add ((Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).mul continuous_const)

theorem continuous_Dv {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (w : ℂ) : Continuous (Dv χ α β w) :=
  ((Complex.continuous_ofReal.comp (Complex.continuous_im.pow 2)).mul (continuous_gradC₁ (contDiff_uF hχ α β w))).sub (continuous_vf hχ α β)

set_option maxHeartbeats 1000000 in
theorem vel_bounds {L σ τ ρ₁ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc σ τ, ∀ θ ∈ Icc (0 : ℝ) L, |cur α β (w (t, θ)) (dt w (t, θ))| ≤ K ∧ (∀ z, |uF χ α β (w (t, θ)) z| ≤ K) ∧ (∀ z ρ, ‖z - w (t, θ)‖ ≤ ρ → |uF χ α β (w (t, θ)) z| ≤ K * ρ) ∧
      (∀ z, |uF' χ α β (w (t, θ)) (dt w (t, θ)) z + cur α β (w (t, θ)) (dt w (t, θ))| ≤ K) ∧
      (∀ z ρ, ‖z - w (t, θ)‖ ≤ ρ → ρ ≤ ρ₁ → |uF' χ α β (w (t, θ)) (dt w (t, θ)) z + cur α β (w (t, θ)) (dt w (t, θ))| ≤ K * ρ) ∧
      (∀ z : ℍ, ‖Dv χ α β (w (t, θ)) z‖ ≤ z.im * K) ∧ ∀ (z : ℍ) (ρ : ℝ), ‖(z : ℂ) - w (t, θ)‖ ≤ ρ → ρ ≤ ρ₁ → ‖Dv χ α β (w (t, θ)) z‖ ≤ z.im * (K * ρ) := by
  have cw := hw.cont
  have cre := Complex.continuous_re.comp_continuousOn cw
  have cim := Complex.continuous_im.comp_continuousOn cw
  have cv := hw.cont_deriv (1, 0)
  have cvre := Complex.continuous_re.comp_continuousOn cv
  have cvim := Complex.continuous_im.comp_continuousOn cv
  have hne : ∀ r ∈ Icc σ τ ×ˢ (univ : Set ℝ), (w r).im ≠ 0 := fun r hr => (hw.im_pos hr.1 r.2).ne'
  obtain ⟨B₁, hB₁, h1⟩ := slab_bound (L := L) (f := fun t θ => cp α β (w (t, θ))) ((continuousOn_const.add (continuousOn_const.mul cre)).div (cim.pow 2) fun r hr => pow_ne_zero 2 (hne r hr))
  obtain ⟨B₂, hB₂, h2⟩ := slab_bound (L := L) (f := fun t θ => cq β (w (t, θ))) ((continuousOn_const.mul cim).div (cim.pow 2) fun r hr => pow_ne_zero 2 (hne r hr))
  obtain ⟨B₃, hB₃, h3⟩ := slab_bound (L := L) (f := fun t θ => cp' α β (w (t, θ)) (dt w (t, θ))) (((continuousOn_const.mul cvre).div (cim.pow 2) fun r hr => pow_ne_zero 2 (hne r hr)).sub
    (((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul cre))).mul cvim).div (cim.pow 3) fun r hr => pow_ne_zero 3 (hne r hr)))
  obtain ⟨B₄, hB₄, h4⟩ := slab_bound (L := L) (f := fun t θ => cq' β (w (t, θ)) (dt w (t, θ))) ((continuousOn_const.mul cvim).div (cim.pow 2) fun r hr => pow_ne_zero 2 (hne r hr)).neg
  obtain ⟨B₅, hB₅, h5⟩ := slab_bound (L := L) (f := fun t θ => cur α β (w (t, θ)) (dt w (t, θ))) (hw.cont_cur α β (1, 0))
  obtain ⟨B₆, hB₆, h6⟩ := slab_bound (L := L) (f := fun t θ => ‖w (t, θ)‖) (continuous_norm.comp_continuousOn cw)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + B₁ + B₂ + B₃ + B₄ + B₅ + B₆ := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨R₀, hR₀⟩ := hχ.compact.isCompact.isBounded.exists_norm_le
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = max R₀ 0 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hRd ▸ le_max_right _ _
  have hR : ∀ z ∈ tsupport χ, ‖z‖ ≤ R := fun z hz => (hR₀ z hz).trans (hRd ▸ le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := (hχ.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hχ.smooth.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * B * (R + B) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ, S' = R ^ 2 * (2 * (2 * B + S * M₀)) + (|α| + |β| * R) := ⟨_, rfl⟩
  have hS'0 : 0 ≤ S' := by rw [hS']; positivity
  obtain ⟨S'', hS''⟩ : ∃ S'' : ℝ, S'' = 2 * B * (1 + 2 * B) + 2 * |β| := ⟨_, rfl⟩
  have hS''0 : 0 ≤ S'' := by rw [hS'']; positivity
  refine ⟨S + 2 * B + 2 * S' + S'', by positivity, fun t ht θ hθ => ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W = w (t, θ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = dt w (t, θ) := ⟨_, rfl⟩
  have b1 := h1 t ht θ hθ
  have b2 := h2 t ht θ hθ
  have b3 := h3 t ht θ hθ
  have b4 := h4 t ht θ hθ
  have b5 := h5 t ht θ hθ
  have b6 := h6 t ht θ hθ
  have hWY : 3 / 4 ≤ (w (t, θ)).im := im_tileC (hw.inside t ht θ)
  have hUW := hU t ht θ
  rw [abs_of_nonneg (norm_nonneg _)] at b6
  rw [← hW] at b1 b2 b3 b4 b5 b6 hWY hUW ⊢
  rw [← hv] at b3 b4 b5 ⊢
  have b1' : |cp α β W| ≤ B := by linarith
  have b2' : |cq β W| ≤ B := by linarith
  have b3' : |cp' α β W v| ≤ B := by linarith
  have b4' : |cq' β W v| ≤ B := by linarith
  have b5' : |cur α β W v| ≤ B := by linarith
  have b6' : ‖W‖ ≤ B := by linarith
  have c0 := hχ.nonneg
  have c1 := hχ.le_one
  -- a linear function of the difference
  have lin : ∀ (a b : ℝ) (z : ℂ) (ρ : ℝ), |a| ≤ B → |b| ≤ B → ‖z - W‖ ≤ ρ → |a * (z.re - W.re) + b * (z.im - W.im)| ≤ 2 * B * ρ := fun a b z ρ ha hb hz => by
    have k1 : |z.re - W.re| ≤ ρ := by have := Complex.abs_re_le_norm (z - W); rw [Complex.sub_re] at this; exact this.trans hz
    have k2 : |z.im - W.im| ≤ ρ := by have := Complex.abs_im_le_norm (z - W); rw [Complex.sub_im] at this; exact this.trans hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha k1 (abs_nonneg _) (by linarith)
    have := mul_le_mul hb k2 (abs_nonneg _) (by linarith)
    linarith
  have cutl : ∀ (a b : ℝ) (z : ℂ), |a| ≤ B → |b| ≤ B → |χ z * (a * (z.re - W.re) + b * (z.im - W.im))| ≤ S := fun a b z ha hb => by
    by_cases hz : z ∈ tsupport χ
    · have k1 := lin a b z (R + B) ha hb ((norm_sub_le _ _).trans (add_le_add (hR z hz) b6'))
      rw [abs_mul, abs_of_nonneg (c0 z), hS]
      calc _ ≤ 1 * (2 * B * (R + B)) := mul_le_mul (c1 z) k1 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, abs_zero]; exact hS0
  have hZone : ∀ (z : ℂ) (ρ : ℝ), ‖z - W‖ ≤ ρ → ρ ≤ ρ₁ → χ z = 1 := fun z ρ h1 h2 => hχ.one z (hUW z (h1.trans h2))
  refine ⟨by linarith, fun z => (cutl _ _ z b1' b2').trans (by linarith), fun z ρ hz => ?_, fun z => ?_, fun z ρ hz hρ => ?_, fun z => ?_, fun z ρ hz hρ => ?_⟩
  · have hρ0 := (norm_nonneg _).trans hz
    have k1 := lin _ _ z ρ b1' b2' hz
    rw [uF, abs_mul, abs_of_nonneg (c0 z)]
    calc _ ≤ 1 * (2 * B * ρ) := mul_le_mul (c1 z) k1 (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hρ0
  · have e : uF' χ α β W v z + cur α β W v = χ z * (cp' α β W v * (z.re - W.re) + cq' β W v * (z.im - W.im)) + (1 - χ z) * cur α β W v := by rw [uF']; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have k1 := cutl _ _ z b3' b4'
    have k2 : |(1 - χ z) * cur α β W v| ≤ B := by
      rw [abs_mul, abs_of_nonneg (by linarith [c1 z])]
      calc _ ≤ 1 * B := mul_le_mul (by linarith [c0 z]) b5' (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    linarith
  · have hρ0 := (norm_nonneg _).trans hz
    have e : uF' χ α β W v z + cur α β W v = cp' α β W v * (z.re - W.re) + cq' β W v * (z.im - W.im) := by rw [uF', hZone z ρ hz hρ]; ring
    rw [e]
    exact (lin _ _ z ρ b3' b4' hz).trans (mul_le_mul_of_nonneg_right (by linarith) hρ0)
  · -- the field, everywhere
    have hy := z.im_pos
    by_cases hz : (z : ℂ) ∈ tsupport χ
    · have hy' : 3 / 4 ≤ z.im := im_tileC (hχ.inside hz)
      have g1 : ∀ v' : ℂ, ‖v'‖ ≤ 1 → |fderiv ℝ (uF χ α β W) z v'| ≤ 2 * B + S * M₀ := fun v' hv' => by
        rw [fderiv_uF hχ]
        have k1 : |χ z * (cp α β W * v'.re + cq β W * v'.im)| ≤ 2 * B := by
          rw [abs_mul, abs_of_nonneg (c0 _)]
          have a1 : |cp α β W * v'.re + cq β W * v'.im| ≤ 2 * B := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have := mul_le_mul b1' ((Complex.abs_re_le_norm v').trans hv') (abs_nonneg _) (by linarith)
            have := mul_le_mul b2' ((Complex.abs_im_le_norm v').trans hv') (abs_nonneg _) (by linarith)
            linarith
          calc _ ≤ 1 * (2 * B) := mul_le_mul (c1 _) a1 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        have k2 := lin _ _ z (R + B) b1' b2' ((norm_sub_le _ _).trans (add_le_add (hR _ hz) b6'))
        have k3 : |fderiv ℝ χ z v'| ≤ M₀ := by
          refine ((fderiv ℝ χ z).le_opNorm v').trans ?_
          calc _ ≤ M₀ * 1 := mul_le_mul (hM₀ _) hv' (norm_nonneg _) hM0
            _ = _ := mul_one _
        refine (abs_add_le _ _).trans (add_le_add k1 ?_)
        rw [abs_mul, hS]
        exact mul_le_mul k2 k3 (abs_nonneg _) (by positivity)
      have g2 : ‖gradC₁ (uF χ α β W) z‖ ≤ 2 * (2 * B + S * M₀) := by
        rw [gradC₁]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have := g1 1 (by simp)
        have := g1 Complex.I (by simp)
        linarith
      have hzim : z.im ≤ R := ((le_abs_self _).trans (Complex.abs_im_le_norm (z : ℂ))).trans (hR _ hz)
      have g3 : ‖vf χ α β z‖ ≤ |α| + |β| * R := by
        rw [vf, norm_smul, Real.norm_of_nonneg (c0 _)]
        have a1 : ‖(α : ℂ) + β * (z : ℂ)‖ ≤ |α| + |β| * R := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_left (hR _ hz) (abs_nonneg β)
          linarith
        calc _ ≤ 1 * (|α| + |β| * R) := mul_le_mul (c1 _) a1 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have g4 : ‖Dv χ α β W z‖ ≤ S' := by
        rw [Dv]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hS']
        exact add_le_add (mul_le_mul (pow_le_pow_left₀ hy.le hzim 2) g2 (norm_nonneg _) (by positivity)) g3
      have : S' ≤ z.im * (2 * S') := by nlinarith
      refine g4.trans (this.trans (mul_le_mul_of_nonneg_left (by linarith) hy.le))
    · rw [Dv, gradC₁_uF_out α β W hz, vf, image_eq_zero_of_notMem_tsupport hz]
      simp only [mul_zero, zero_smul, sub_self, norm_zero]
      positivity
  · -- the field, near the path
    have hy := z.im_pos
    have hρ0 := (norm_nonneg _).trans hz
    have hzU : (z : ℂ) ∈ U := hUW _ (hz.trans hρ)
    have hz1 : χ z = 1 := hχ.one _ hzU
    have hzs : (z : ℂ) ∈ tsupport χ := subset_tsupport χ (by rw [Function.mem_support, hz1]; exact one_ne_zero)
    have hy' : 3 / 4 ≤ z.im := im_tileC (hχ.inside hzs)
    have hd : fderiv ℝ χ z = 0 := by
      have : χ =ᶠ[𝓝 (z : ℂ)] fun _ => 1 := by filter_upwards [hχ.isOpen.mem_nhds hzU] with x hx using hχ.one x hx
      rw [this.fderiv_eq]; simp
    have e1 : gradC₁ (uF χ α β W) z = (cp α β W : ℂ) + (cq β W : ℂ) * Complex.I := by
      rw [gradC₁, fderiv_uF hχ, fderiv_uF hχ, hd, hz1]; simp
    have hY0 : W.im ≠ 0 := by linarith
    have e2 : ((W.im ^ 2 : ℝ) : ℂ) * ((cp α β W : ℂ) + (cq β W : ℂ) * Complex.I) = (α : ℂ) + β * W := by
      have p1 : W.im ^ 2 * cp α β W = α + β * W.re := by rw [cp]; field_simp
      have p2 : W.im ^ 2 * cq β W = β * W.im := by rw [cq]; field_simp
      rw [show (α : ℂ) + β * W = ((α + β * W.re : ℝ) : ℂ) + ((β * W.im : ℝ) : ℂ) * Complex.I from Complex.ext (by simp) (by simp), ← p1, ← p2]
      push_cast; ring
    have e3 : Dv χ α β W z = ((z.im ^ 2 - W.im ^ 2 : ℝ) : ℂ) * ((cp α β W : ℂ) + (cq β W : ℂ) * Complex.I) - β * ((z : ℂ) - W) := by
      rw [Dv, e1, vf, hz1, one_smul]
      push_cast at e2 ⊢
      rw [coe_im]
      linear_combination e2
    have k2 : |z.im - W.im| ≤ ρ := by have := Complex.abs_im_le_norm ((z : ℂ) - W); rw [Complex.sub_im, coe_im] at this; exact this.trans hz
    have hWB : W.im ≤ B := ((le_abs_self _).trans (Complex.abs_im_le_norm W)).trans b6'
    have k3 : |z.im ^ 2 - W.im ^ 2| ≤ ρ * (z.im * (1 + 2 * B)) := by
      rw [show z.im ^ 2 - W.im ^ 2 = (z.im - W.im) * (z.im + W.im) by ring, abs_mul, abs_of_pos (show 0 < z.im + W.im by linarith)]
      refine mul_le_mul k2 ?_ (by linarith) hρ0
      have := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 2 * B by linarith)
      linarith
    have k4 : ‖(cp α β W : ℂ) + (cq β W : ℂ) * Complex.I‖ ≤ 2 * B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    rw [e3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have k5 := mul_le_mul k3 k4 (norm_nonneg _) (by positivity)
    have k6 := mul_le_mul_of_nonneg_left hz (abs_nonneg β)
    have k7 : |β| * ρ ≤ z.im * (2 * |β|) * ρ := by
      have : |β| ≤ z.im * (2 * |β|) := by nlinarith [abs_nonneg β]
      exact mul_le_mul_of_nonneg_right this hρ0
    calc _ ≤ ρ * (z.im * (1 + 2 * B)) * (2 * B) + z.im * (2 * |β|) * ρ := by linarith
      _ = z.im * (S'' * ρ) := by rw [hS'']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hρ0) hy.le

/-! ## 2. Riemann sums along the path, the same at all times -/

theorem riemann_path {L σ τ : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (α β : ℝ) (h : Test L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc σ τ, ∀ n : ℕ, |∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (wts L n h j * cur α β (w (t, j * (L / ((n : ℝ) + 1)))) (dt w (t, j * (L / ((n : ℝ) + 1))))) -
      ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))| ≤ K / ((n : ℝ) + 1) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun r => h.1 r.2 * cur α β (w r) (fderiv ℝ w r (1, 0)) := ⟨_, rfl⟩
  have hgs : ∀ r ∈ Icc σ τ ×ˢ (univ : Set ℝ), ContDiffAt ℝ 1 g r := fun r hr => by
    rw [hg]
    exact (((h.2.1.of_le (by exact_mod_cast le_top)).comp contDiff_snd).contDiffAt).mul (cur_line (hw.smooth r hr.1) (hw.im_pos hr.1 r.2).ne' α β (1, 0)).1
  obtain ⟨K, hK, hKb⟩ := slab_bound (L := L) (f := fun t θ => fderiv ℝ g (t, θ) (0, 1)) (fun r hr => (((hgs r hr).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt)
  refine ⟨L * K * 1 * L, by positivity, fun t ht n => ?_⟩
  have hder : ∀ θ : ℝ, HasDerivAt (fun θ => g (t, θ)) (fderiv ℝ g (t, θ) (0, 1)) θ := fun θ =>
    ((hgs (t, θ) ⟨ht, mem_univ _⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  have hlip : ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L, |g (t, x) - g (t, y)| ≤ K * |x - y| := fun x hx y hy =>
    (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le (fun θ _ => (hder θ).hasDerivWithinAt) (fun θ hθ => hKb t ht θ hθ) hy hx
  -- the function stopped at the ends
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun x => (projIcc 0 L hL.le x : ℝ) := ⟨_, rfl⟩
  have hpm : ∀ x, p x ∈ Icc (0 : ℝ) L := fun x => hp ▸ (projIcc 0 L hL.le x).2
  have hpl : ∀ x y, |p x - p y| ≤ |x - y| := fun x y => by rw [hp]; exact abs_projIcc_sub_projIcc hL.le
  have hpe : ∀ x ∈ Icc (0 : ℝ) L, p x = x := fun x hx => by rw [hp]; simp only; rw [projIcc_of_mem hL.le hx]
  have key := riemann_le (L := L) (K := K) (M := 1) hL hK (G := fun x => ((g (t, p x) : ℝ) : ℂ)) (u := fun x => (x : ℂ)) (u' := fun _ => 1) (fun x y => by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact (hlip _ (hpm x) _ (hpm y)).trans (mul_le_mul_of_nonneg_left (hpl x y) hK)) (fun x => (hasDerivAt_id x).ofReal_comp) continuous_const (fun _ => by simp) n
  have e1 : ∑ l : Fin (n + 1), ((g (t, p ((l : ℕ) * (L / ((n : ℝ) + 1)))) : ℝ) : ℂ) * ((((l : ℕ) * (L / ((n : ℝ) + 1)) + L / ((n : ℝ) + 1) : ℝ) : ℂ) - (((l : ℕ) * (L / ((n : ℝ) + 1)) : ℝ) : ℂ)) =
      ((∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (wts L n h j * cur α β (w (t, j * (L / ((n : ℝ) + 1)))) (dt w (t, j * (L / ((n : ℝ) + 1))))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpe _ (site_mem hL j), hg]
    simp only [wts, dt]
    push_cast; ring
  have e2 : ∫ θ in (0 : ℝ)..L, ((g (t, p θ) : ℝ) : ℂ) * 1 = ((∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hL.le] at hθ
    simp only [mul_one]
    rw [hpe θ hθ, hg]; rfl
  rw [e1, e2, ← Complex.ofReal_sub, Complex.norm_real] at key
  refine key.trans (le_of_eq (by ring))

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.vel_bounds
#print axioms RH.GravityLaw.EinsteinLimit.riemann_path
