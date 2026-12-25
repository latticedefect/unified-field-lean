import Vendor.Whole.Dec25.CircleBox.SpaceHeat

/-!
# The weight of the coupling and the short uncoupled evolution, on the form domain

`mulW N θ` is multiplication by `e^{-θ c(z)}`, `c = coupling`; `energyQ N ε u = ⟪u, formM ε u⟫ - ‖u‖²` the energy of a vector of the form
domain; `mass u = ‖embN u‖²`.

* `coupling_sq`: `∫ c² |u|² ≤ (64 N / π²) (‖u‖² - ‖embN u‖²)`: the energy controls the square of the coupling (`mass_core`, `coupling_le_im`).
* `exists_smooth`: `e^{-hA} x` is in the form domain for `h > 0`, with energy at most `(‖x‖² - ‖e^{-hA}x‖²)/(2h)`, and
  `‖x - e^{-hA}x‖² ≤ ‖x‖² - ‖e^{-hA}x‖²`.
* `weight_lower`: `∫ (1 - e^{-θc}) |u|² ≥ θ ∫ c|u|² - θ² ∫ c²|u|²`.
* `core_heat`, `core_weight`: on a function `F` of the core `‖(1 - e^{-hA})F‖ ≤ h‖AF‖`, `⟪F, (1 - e^{-hA})F⟫ ≤ h ⟪F, AF⟫`, and the same for
  the weight with `cF`.
* `jensen`: `⟪w, e^{-tH} w⟫ ≥ e^{-tq} (‖w‖² - t (energy - q ‖w‖²))` for every real `q`.

Used by name: `mass_core`, `coupling_le_im`, `memLp_coupling_core`, `inner_coupOp`, `inner_toQ`, `dense_toQ`, `Spectral`, `specAt`
(`Vendor/Whole/Dec24/GravityLaw/ManyPoints/`). New: the estimates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints MeasureTheory Filter Set Function UpperHalfPlane RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

variable {N : ℕ}

/-! ## 1. The square of the coupling -/

theorem continuous_coupling : Continuous (coupling : (Fin N → ℍ) → ℝ) := continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2

theorem height_QN (u : QN N) (i : Fin N) : ∫⁻ z, (ENNReal.ofReal (z i).im * ‖embN N u z‖ₑ) ^ 2 ∂muN N ≤
    ENNReal.ofReal (1 / (4 * π ^ 2)) * ‖(u : GS N) (some (i, true))‖ₑ ^ 2 := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_toQ (N := N) u)
  choose F hF using hv
  have hcomp : ∀ c : Comp N, Tendsto (fun n => cv c (F n)) atTop (𝓝 ((u : GS N) c)) := fun c => by
    have h1 : Continuous fun w : QN N => (w : GS N) c :=
      (PiLp.proj 2 (fun _ : Comp N => HN N) c : GS N →L[ℂ] HN N).continuous.comp continuous_subtype_val
    refine ((h1.tendsto u).comp hlim).congr fun n => ?_
    show ((v n : QN N) : GS N) c = _
    rw [← hF n, toQ_apply]
  have hmeas : TendstoInMeasure (muN N) (fun n => (cv none (F n) : (Fin N → ℍ) → ℂ)) atTop (embN N u) :=
    tendstoInMeasure_of_tendsto_Lp (hcomp none)
  obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hgm : Measurable fun z : Fin N → ℍ => ENNReal.ofReal (z i).im :=
    ENNReal.measurable_ofReal.comp (continuous_im.measurable.comp (measurable_pi_apply i))
  have hae2 : ∀ᵐ z ∂muN N, ∀ n, (cv none (F (φ n)) : (Fin N → ℍ) → ℂ) z = (F (φ n)).1 (cz z) :=
    ae_all_iff.2 fun n => cv_ae none (F (φ n))
  have step1 : ∫⁻ z, (ENNReal.ofReal (z i).im * ‖embN N u z‖ₑ) ^ 2 ∂muN N =
      ∫⁻ z, liminf (fun n => (ENNReal.ofReal (z i).im * ‖(F (φ n)).1 (cz z)‖ₑ) ^ 2) atTop ∂muN N := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae, hae2] with z h1 h2
    refine (Tendsto.liminf_eq ?_).symm
    have h3 : Tendsto (fun n => ‖(F (φ n)).1 (cz z)‖ₑ) atTop (𝓝 ‖embN N u z‖ₑ) := by
      simp only [← h2]; exact h1.enorm
    exact ((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.ofReal_ne_top))
  rw [step1]
  refine (lintegral_liminf_le fun n =>
    (hgm.mul (continuous_F (IsCore.c1 (F (φ n)).2)).measurable.enorm).pow_const 2).trans ?_
  have hR : Tendsto (fun n => ENNReal.ofReal (1 / (4 * π ^ 2)) * ‖cv (some (i, true)) (F (φ n))‖ₑ ^ 2) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * π ^ 2)) * ‖(u : GS N) (some (i, true))‖ₑ ^ 2)) :=
    ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow 2).tendsto _).comp (((hcomp _).comp hφ.tendsto_atTop).enorm))
      (Or.inr ENNReal.ofReal_ne_top)
  rw [← hR.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  have h4 := mass_core (F (φ n)).2 i
  have h5 : ‖cv (some (i, true)) (F (φ n))‖ₑ ^ 2 = ∫⁻ z, ‖Dx i (F (φ n)).1 z‖ₑ ^ 2 ∂muN N := enorm_sq_cv _ _
  rw [← h5] at h4
  have h6 : ENNReal.ofReal (1 / (4 * π ^ 2)) * ENNReal.ofReal (4 * π ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
  calc ∫⁻ z, (ENNReal.ofReal (z i).im * ‖(F (φ n)).1 (cz z)‖ₑ) ^ 2 ∂muN N = ENNReal.ofReal (1 / (4 * π ^ 2)) *
        (ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z, (ENNReal.ofReal (z i).im * ‖(F (φ n)).1 (cz z)‖ₑ) ^ 2 ∂muN N) := by
          rw [← mul_assoc, h6, one_mul]
    _ ≤ _ := by gcongr

/-- The constant of `coupling_sq`. -/
def cD (N : ℕ) : ℝ := 64 * N / π ^ 2

theorem cD_nonneg : 0 ≤ cD N := by unfold cD; positivity

/-- **The energy controls the square of the coupling.** -/
theorem coupling_sq (u : QN N) : ∫⁻ z, (‖coupling z‖ₑ * ‖embN N u z‖ₑ) ^ 2 ∂muN N ≤
    ENNReal.ofReal (cD N * (‖u‖ ^ 2 - ‖embN N u‖ ^ 2)) := by
  have hm : ∀ i : Fin N, AEMeasurable (fun z : Fin N → ℍ => (ENNReal.ofReal (z i).im * ‖embN N u z‖ₑ) ^ 2) (muN N) := fun i =>
    ((ENNReal.measurable_ofReal.comp (continuous_im.measurable.comp (measurable_pi_apply i))).aemeasurable.mul
      (Lp.aestronglyMeasurable _).enorm).pow_const 2
  have h1 : ∫⁻ z, (‖coupling z‖ₑ * ‖embN N u z‖ₑ) ^ 2 ∂muN N ≤
      ∫⁻ z, ENNReal.ofReal (256 * N) * ∑ i, (ENNReal.ofReal (z i).im * ‖embN N u z‖ₑ) ^ 2 ∂muN N := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_tile N] with z hz
    have h2 := coupling_le_im N hz
    have h0 := coupling_nonneg N z
    have h3 : coupling z ^ 2 ≤ 256 * N * ∑ i, (z i).im ^ 2 := by
      have h4 : (∑ i, (z i).im) ^ 2 ≤ N * ∑ i, (z i).im ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => (z i).im)
        simpa using this
      have h5 := pow_le_pow_left₀ h0 h2 2
      nlinarith
    have e1 : ‖coupling z‖ₑ ^ 2 ≤ ENNReal.ofReal (256 * N) * ∑ i, ENNReal.ofReal (z i).im ^ 2 := by
      rw [enorm_sq_eq, Real.norm_of_nonneg h0]
      refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      congr 1
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_pow (z i).im_pos.le 2
    calc _ = ‖coupling z‖ₑ ^ 2 * ‖embN N u z‖ₑ ^ 2 := mul_pow _ _ _
      _ ≤ (ENNReal.ofReal (256 * N) * ∑ i, ENNReal.ofReal (z i).im ^ 2) * ‖embN N u z‖ₑ ^ 2 := by gcongr
      _ = _ := by rw [mul_assoc, Finset.sum_mul]; simp only [mul_pow]
  refine h1.trans ?_
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun i _ => hm i), lintegral_finsetSum' _ fun i _ => hm i]
  have h2 : ∑ i, ∫⁻ z, (ENNReal.ofReal (z i).im * ‖embN N u z‖ₑ) ^ 2 ∂muN N ≤
      ENNReal.ofReal (1 / (4 * π ^ 2) * (‖u‖ ^ 2 - ‖embN N u‖ ^ 2)) := by
    refine (Finset.sum_le_sum fun i _ => height_QN u i).trans ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl ?_
    simp only [enorm_sq_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact ENNReal.ofReal_le_ofReal (sum_dx_le u)
  refine (mul_le_mul' le_rfl h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold cD
  field_simp
  ring

/-! ## 2. The weight -/

/-- `e^{-θ c(z)}`. -/
def wt (θ : ℝ) (z : Fin N → ℍ) : ℝ := Real.exp (-(θ * coupling z))

theorem measurable_wt (θ : ℝ) : Measurable (wt θ : (Fin N → ℍ) → ℝ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_coupling).neg).measurable

theorem wt_nonneg (θ : ℝ) (z : Fin N → ℍ) : 0 ≤ wt θ z := (Real.exp_pos _).le

theorem wt_le_one {θ : ℝ} (hθ : 0 ≤ θ) (z : Fin N → ℍ) : wt θ z ≤ 1 := by
  unfold wt
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hθ (coupling_nonneg N z)

/-- **Multiplication by `e^{-θ c}`.** -/
def mulW (N : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : HN N →L[ℂ] HN N :=
  (exists_mul (ν := muN N) (wt θ) (measurable_wt θ) (wt_nonneg θ) (wt_le_one hθ)).choose

theorem mulW_ae {θ : ℝ} (hθ : 0 ≤ θ) (f : HN N) : (mulW N hθ f : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (wt θ z : ℂ) * f z :=
  (exists_mul (ν := muN N) (wt θ) (measurable_wt θ) (wt_nonneg θ) (wt_le_one hθ)).choose_spec f

theorem mulW_symm {θ : ℝ} (hθ : 0 ≤ θ) (f g : HN N) : ⟪mulW N hθ f, g⟫_ℂ = ⟪f, mulW N hθ g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulW_ae hθ f, mulW_ae hθ g] with z a b
  rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_mulW_le {θ : ℝ} (hθ : 0 ≤ θ) (f : HN N) : ‖mulW N hθ f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [mulW_ae hθ f] with z a
  rw [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg θ z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt_le_one hθ z)

theorem integrable_normsq (f : HN N) : Integrable (fun z => ‖f z‖ ^ 2) (muN N) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

theorem norm_sq_eq_integral (f : HN N) : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂muN N := by
  have h1 : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [← h1, L2.inner_def]
  have r1 : (∫ z, ⟪f z, f z⟫_ℂ ∂muN N).re = ∫ z, (⟪f z, f z⟫_ℂ).re ∂muN N := (integral_re (L2.integrable_inner (𝕜 := ℂ) f f)).symm
  rw [r1]
  exact integral_congr_ae (ae_of_all _ fun z => inner_self_eq_norm_sq (𝕜 := ℂ) (f z))

theorem re_inner_mulW {θ : ℝ} (hθ : 0 ≤ θ) (f : HN N) : (⟪f, mulW N hθ f⟫_ℂ).re = ∫ z, wt θ z * ‖f z‖ ^ 2 ∂muN N := by
  rw [L2.inner_def]
  have r1 : (∫ z, ⟪f z, mulW N hθ f z⟫_ℂ ∂muN N).re = ∫ z, (⟪f z, mulW N hθ f z⟫_ℂ).re ∂muN N :=
    (integral_re (L2.integrable_inner (𝕜 := ℂ) f (mulW N hθ f))).symm
  rw [r1]
  refine integral_congr_ae ?_
  filter_upwards [mulW_ae hθ f] with z a
  rw [a, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `∫ c |u|²` on the form domain. -/
def pot (u : QN N) : ℝ := (⟪u, coupOp N u⟫_ℂ).re

theorem pot_nonneg (u : QN N) : 0 ≤ pot u := (coupOp_isPositive N).re_inner_nonneg_right u

theorem pot_eq (u : QN N) : pot u = ∫ z, coupling z * ‖embN N u z‖ ^ 2 ∂muN N := by
  rw [pot, inner_coupOp]
  have h : ∫ z, ((coupling z : ℝ) : ℂ) * (conj (embN N u z) * embN N u z) ∂muN N =
      ((∫ z, coupling z * ‖embN N u z‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

theorem integrable_sq_coupling (u : QN N) : Integrable (fun z => coupling z ^ 2 * ‖embN N u z‖ ^ 2) (muN N) ∧
    ∫ z, coupling z ^ 2 * ‖embN N u z‖ ^ 2 ∂muN N ≤ cD N * (‖u‖ ^ 2 - ‖embN N u‖ ^ 2) := by
  have hm : AEStronglyMeasurable (fun z => coupling z ^ 2 * ‖embN N u z‖ ^ 2) (muN N) :=
    (continuous_coupling.pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)
  have h := coupling_sq u
  have e : ∀ z, ‖coupling z ^ 2 * ‖embN N u z‖ ^ 2‖ₑ = (‖coupling z‖ₑ * ‖embN N u z‖ₑ) ^ 2 := fun z => by
    rw [enorm_mul, enorm_pow, enorm_pow, enorm_norm, mul_pow]
  have hfin : ∫⁻ z, ‖coupling z ^ 2 * ‖embN N u z‖ ^ 2‖ₑ ∂muN N < ∞ := by
    simp only [e]; exact h.trans_lt ENNReal.ofReal_lt_top
  have h0 : 0 ≤ cD N * (‖u‖ ^ 2 - ‖embN N u‖ ^ 2) :=
    mul_nonneg cD_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (embN_contr u) 2))
  refine ⟨⟨hm, hfin⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff h0, ofReal_integral_eq_lintegral_ofReal ⟨hm, hfin⟩ (ae_of_all _ fun z => by positivity)]
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h
  rw [← e, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]

theorem integrable_coupling (u : QN N) : Integrable (fun z => coupling z * ‖embN N u z‖ ^ 2) (muN N) := by
  refine ((integrable_sq_coupling u).1.add (integrable_normsq (embN N u))).mono'
    (continuous_coupling.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (coupling_nonneg N z) (by positivity))]
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (by nlinarith [sq_nonneg (coupling z - 1 / 2)] : 0 ≤ coupling z ^ 2 + 1 - coupling z) (sq_nonneg ‖embN N u z‖)]

/-- **The loss of the weight**, from below. -/
theorem weight_lower {θ : ℝ} (hθ : 0 ≤ θ) (u : QN N) :
    θ * pot u - θ ^ 2 * (cD N * (‖u‖ ^ 2 - ‖embN N u‖ ^ 2)) ≤ ‖embN N u‖ ^ 2 - (⟪embN N u, mulW N hθ (embN N u)⟫_ℂ).re := by
  obtain ⟨i2, h2⟩ := integrable_sq_coupling u
  have i1 := integrable_coupling u
  have i0 := integrable_normsq (embN N u)
  have iw : Integrable (fun z => wt θ z * ‖embN N u z‖ ^ 2) (muN N) := by
    refine i0.mono' ((measurable_wt θ).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg θ z) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (wt_le_one hθ z)
  have key : ∫ z, (θ * (coupling z * ‖embN N u z‖ ^ 2) - θ ^ 2 * (coupling z ^ 2 * ‖embN N u z‖ ^ 2)) ∂muN N ≤
      ∫ z, (‖embN N u z‖ ^ 2 - wt θ z * ‖embN N u z‖ ^ 2) ∂muN N := by
    refine integral_mono ((i1.const_mul θ).sub (i2.const_mul (θ ^ 2))) (i0.sub iw) fun z => ?_
    simp only
    have hx := mul_nonneg hθ (coupling_nonneg N z)
    have h3 : θ * coupling z - (θ * coupling z) ^ 2 ≤ 1 - wt θ z := by
      unfold wt
      by_cases h1 : θ * coupling z ≤ 1
      · have h4 : Real.exp (-(θ * coupling z)) * (1 + θ * coupling z) ≤ 1 := by
          have h5 := Real.add_one_le_exp (θ * coupling z)
          calc _ ≤ Real.exp (-(θ * coupling z)) * Real.exp (θ * coupling z) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-(θ * coupling z)), mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
      · push Not at h1
        have : Real.exp (-(θ * coupling z)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖embN N u z‖)]
  rw [integral_sub (i1.const_mul θ) (i2.const_mul (θ ^ 2)), integral_const_mul, integral_const_mul, integral_sub i0 iw, ← pot_eq,
    ← norm_sq_eq_integral, ← re_inner_mulW hθ] at key
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg θ)]

/-! ## 3. The short uncoupled evolution -/

section heat

variable {κ : Type*} (T : WaveSystem κ) (N) [NeZero N]

theorem emb_adj : embN N ∘L ContinuousLinearMap.adjoint (embN N) = resR T N 0 := by
  have h : resR T N 0 = (formE T N).emb ∘L Ring.inverse (1 : QN N →L[ℂ] QN N) ∘L ContinuousLinearMap.adjoint (formE T N).emb := by
    unfold resR res; rw [pert_zero]
  rw [h, Ring.inverse_one]
  rfl

/-- **`e^{-hA} x` is in the form domain, with its energy bounded by the loss of norm.** -/
theorem exists_smooth {h : ℝ} (hh : 0 < h) (x : HN N) : ∃ φ : QN N, embN N φ = heatN T N hh.le x ∧
    2 * h * (‖φ‖ ^ 2 - ‖embN N φ‖ ^ 2) ≤ ‖x‖ ^ 2 - ‖heatN T N hh.le x‖ ^ 2 ∧
    ‖x - heatN T N hh.le x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖heatN T N hh.le x‖ ^ 2 := by
  set b := (spec0 T N).e with hb
  let l : ℕ → ℝ := fun n => lamN T N n 0
  have hl : ∀ n, 0 < l n := lam0_pos T N
  let m : ℕ → ℝ := fun n => (1 + l n) * Real.exp (-(h * l n))
  have hm : ∀ n, ‖((m n : ℝ) : ℂ)‖ ≤ 1 + 1 / h := fun n => by
    have h1 := Real.add_one_le_exp (h * l n)
    have h2 : Real.exp (-(h * l n)) * Real.exp (h * l n) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp (-(h * l n)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hh (hl n); linarith)
    have h4 : h * l n * Real.exp (-(h * l n)) ≤ 1 := by nlinarith [Real.exp_pos (-(h * l n))]
    have h5 : l n * Real.exp (-(h * l n)) ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by linarith [hl n]) (Real.exp_pos _).le)]
    show (1 + l n) * _ ≤ _
    linarith
  let D : HN N →L[ℂ] HN N := Evolution.diag b (fun n => ((m n : ℝ) : ℂ)) (1 + 1 / h) hm
  have hDb : ∀ n, D (b n) = ((m n : ℝ) : ℂ) • b n := fun n => Evolution.ext_coef b fun j => by
    rw [Evolution.repr_diag, Evolution.repr_smul', Evolution.repr_basis]
    split_ifs with hj
    · rw [hj]
    · simp
  have hop : resR T N 0 ∘L D = heatN T N hh.le := ext_basis b fun n => by
    rw [ContinuousLinearMap.comp_apply, hDb, map_smul, resR_basis T N le_rfl, heatN_basis, smul_smul, ← Complex.ofReal_mul]
    congr 2
    show (1 + l n) * Real.exp (-(h * l n)) * (1 + 0 + l n)⁻¹ = Real.exp (-(h * l n))
    have := hl n
    field_simp
    ring
  let φ : QN N := ContinuousLinearMap.adjoint (embN N) (D x)
  have hφ : embN N φ = heatN T N hh.le x := by rw [← hop, ← emb_adj]; rfl
  let c : ℕ → ℂ := fun n => b.repr x n
  have s0 : HasSum (fun n => ‖c n‖ ^ 2) (‖x‖ ^ 2) := norm_sq_repr b x
  have s1 : HasSum (fun n => Real.exp (-(h * l n)) ^ 2 * ‖c n‖ ^ 2) (‖heatN T N hh.le x‖ ^ 2) := by
    refine (norm_sq_repr b _).congr_fun fun n => ?_
    rw [repr_heatN, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have s2 : HasSum (fun n => (1 + l n) * Real.exp (-(h * l n)) ^ 2 * ‖c n‖ ^ 2) (‖φ‖ ^ 2) := by
    have e1 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ
    have e2 : ⟪φ, φ⟫_ℂ = ⟪heatN T N hh.le x, D x⟫_ℂ := by
      rw [← hφ]; exact ContinuousLinearMap.adjoint_inner_right (embN N) φ (D x)
    rw [← e1, e2, ← b.repr.inner_map_map]
    refine (Complex.hasSum_re (lp.hasSum_inner (b.repr (heatN T N hh.le x)) (b.repr (D x)))).congr_fun fun n => ?_
    have h1 : b.repr (D x) n = ((m n : ℝ) : ℂ) * c n := Evolution.repr_diag b hm x n
    have h2 : b.repr (heatN T N hh.le x) n = ((Real.exp (-(h * l n)) : ℝ) : ℂ) * c n := repr_heatN T N hh.le x n
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have h3 : ((m n : ℝ) : ℂ) * c n * (((Real.exp (-(h * l n)) : ℝ) : ℂ) * conj (c n)) =
        (((1 + l n) * Real.exp (-(h * l n)) ^ 2 * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      have := Complex.mul_conj' (c n)
      show (((1 + l n) * Real.exp (-(h * l n)) : ℝ) : ℂ) * c n * _ = _
      push_cast
      linear_combination ((1 + (l n : ℂ)) * Complex.exp (-(h * l n)) ^ 2) * this
    rw [h3, Complex.ofReal_re]
  have hE : ∀ n, 0 < Real.exp (-(h * l n)) ∧ Real.exp (-(h * l n)) ≤ 1 := fun n =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by have := mul_pos hh (hl n); linarith)⟩
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hφ]
    refine hasSum_le (fun n => ?_) ((s2.sub s1).mul_left (2 * h)) (s0.sub s1)
    have h1 := Real.add_one_le_exp (2 * (h * l n))
    have h2 : Real.exp (-(h * l n)) ^ 2 * Real.exp (2 * (h * l n)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
    have h3 : 2 * (h * l n) * Real.exp (-(h * l n)) ^ 2 ≤ 1 - Real.exp (-(h * l n)) ^ 2 := by
      nlinarith [pow_pos (hE n).1 2]
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖c n‖)]
  · have s3 : HasSum (fun n => (1 - Real.exp (-(h * l n))) ^ 2 * ‖c n‖ ^ 2) (‖x - heatN T N hh.le x‖ ^ 2) := by
      refine (norm_sq_repr b _).congr_fun fun n => ?_
      have h1 : b.repr (x - heatN T N hh.le x) n = ((1 - Real.exp (-(h * l n)) : ℝ) : ℂ) * c n := by
        have h2 : b.repr (heatN T N hh.le x) n = ((Real.exp (-(h * l n)) : ℝ) : ℂ) * c n := repr_heatN T N hh.le x n
        have h3 : b.repr (x - heatN T N hh.le x) n = b.repr x n - b.repr (heatN T N hh.le x) n := by rw [map_sub]; rfl
        rw [h3, h2]; push_cast; ring
      rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine hasSum_le (fun n => ?_) s3 (s0.sub s1)
    have := hE n
    nlinarith [mul_nonneg (mul_nonneg this.1.le (sub_nonneg.2 this.2)) (sq_nonneg ‖c n‖)]

/-- The uncoupled Hamiltonian on the core. -/
def lapC (F : Core N) : HN N := ∑ i, lv i F

theorem repr_lapC (F : Core N) (n : ℕ) :
    (spec0 T N).e.repr (lapC N F) n = (lamN T N n 0 : ℂ) * (spec0 T N).e.repr (cv none F) n := by
  have h1 := inner_toQ ((spec0 T N).φ n) F
  have h2 := (spec0 T N).eig n (toQ F)
  rw [one_apply_eq_self, spec0_lam] at h2
  have h3 : embN N ((spec0 T N).φ n) = (spec0 T N).e n := (spec0 T N).emb_φ n
  have h4 : (formE T N).emb (toQ F) = cv none F := rfl
  rw [h3, inner_add_right] at h1
  rw [h4] at h2
  have h5 := congrArg conj h2
  rw [q_conj, map_mul, inner_conj_symm, map_add, map_one, Complex.conj_ofReal] at h5
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  have h6 := h1.symm.trans h5
  unfold lapC
  linear_combination h6

/-- The energy of a function of the core. -/
theorem energy_core (F : Core N) : HasSum (fun n => lamN T N n 0 * ‖(spec0 T N).e.repr (cv none F) n‖ ^ 2)
    (‖toQ F‖ ^ 2 - ‖embN N (toQ F)‖ ^ 2) := by
  have e1 : (⟪toQ F, toQ F⟫_ℂ).re = ‖toQ F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (toQ F)
  have e0 : embN N (toQ F) = cv none F := rfl
  have e2 : (⟪cv none F, cv none F⟫_ℂ).re = ‖cv none F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h1 : ‖toQ F‖ ^ 2 - ‖embN N (toQ F)‖ ^ 2 = (⟪cv none F, lapC N F⟫_ℂ).re := by
    rw [← e1, inner_toQ, e0, inner_add_right, Complex.add_re, e2]
    unfold lapC; ring
  rw [h1, ← (spec0 T N).e.repr.inner_map_map]
  refine (Complex.hasSum_re (lp.hasSum_inner _ _)).congr_fun fun n => ?_
  rw [repr_lapC, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The short uncoupled evolution on the core.** -/
theorem core_heat {h : ℝ} (hh : 0 ≤ h) (F : Core N) :
    ‖cv none F - heatN T N hh (cv none F)‖ ≤ h * ‖lapC N F‖ ∧
    (⟪cv none F, cv none F - heatN T N hh (cv none F)⟫_ℂ).re ≤ h * (‖toQ F‖ ^ 2 - ‖embN N (toQ F)‖ ^ 2) := by
  set b := (spec0 T N).e with hb
  let c : ℕ → ℂ := fun n => b.repr (cv none F) n
  have hsub : ∀ n, b.repr (cv none F - heatN T N hh (cv none F)) n = ((1 - Real.exp (-(h * lamN T N n 0)) : ℝ) : ℂ) * c n := fun n => by
    have h3 : b.repr (cv none F - heatN T N hh (cv none F)) n = b.repr (cv none F) n - b.repr (heatN T N hh (cv none F)) n := by
      rw [map_sub]; rfl
    rw [h3, repr_heatN]; push_cast; ring
  have hx : ∀ n, 0 ≤ 1 - Real.exp (-(h * lamN T N n 0)) ∧ 1 - Real.exp (-(h * lamN T N n 0)) ≤ h * lamN T N n 0 := fun n => by
    have h1 := mul_nonneg hh (lam0_pos T N n).le
    have h2 := Real.add_one_le_exp (-(h * lamN T N n 0))
    exact ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)), by linarith⟩
  constructor
  · refine le_of_sq_le_sq ?_ (mul_nonneg hh (norm_nonneg _))
    rw [mul_pow]
    refine hasSum_le (fun n => ?_) (norm_sq_repr b _) ((norm_sq_repr b (lapC N F)).mul_left (h ^ 2))
    rw [hsub, repr_lapC, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hx n).1,
      Real.norm_of_nonneg (lam0_pos T N n).le, ← mul_pow, ← mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (hx n).1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right (hx n).2 (norm_nonneg _)) 2
  · rw [← b.repr.inner_map_map]
    refine hasSum_le (fun n => ?_) (Complex.hasSum_re (lp.hasSum_inner _ _)) ((energy_core N T F).mul_left h)
    rw [hsub, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx n).2 (by positivity)

end heat

/-- The coupling times a function of the core. -/
def potC (F : Core N) : HN N := (memLp_coupling_core N F.2).toLp _

/-- **The weight on the core.** -/
theorem core_weight {θ : ℝ} (hθ : 0 ≤ θ) (F : Core N) :
    ‖cv none F - mulW N hθ (cv none F)‖ ≤ θ * ‖potC F‖ ∧
    (⟪cv none F, cv none F - mulW N hθ (cv none F)⟫_ℂ).re ≤ θ * pot (toQ F) := by
  have hx : ∀ z : Fin N → ℍ, 0 ≤ 1 - wt θ z ∧ 1 - wt θ z ≤ θ * coupling z := fun z => by
    have h2 := Real.add_one_le_exp (-(θ * coupling z))
    exact ⟨sub_nonneg.2 (wt_le_one hθ z), by unfold wt; linarith⟩
  have hs : (cv none F - mulW N hθ (cv none F) : HN N) =ᵐ[muN N] fun z => ((1 - wt θ z : ℝ) : ℂ) * (cv none F : (Fin N → ℍ) → ℂ) z := by
    filter_upwards [Lp.coeFn_sub (cv none F) (mulW N hθ (cv none F)), mulW_ae hθ (cv none F)] with z a b
    rw [a, Pi.sub_apply, b]; push_cast; ring
  constructor
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hs, cv_ae none F, (memLp_coupling_core N F.2).coeFn_toLp] with z a b c
    have c' : potC F z = ((coupling z : ℝ) : ℂ) * F.1 (cz z) := c
    have b' : (cv none F : (Fin N → ℍ) → ℂ) z = F.1 (cz z) := b
    rw [a, c', b', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hx z).1,
      Real.norm_of_nonneg (coupling_nonneg N z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx z).2 (norm_nonneg _)
  · have i1 := integrable_coupling (toQ F)
    have h1 := L2.integrable_inner (𝕜 := ℂ) (cv none F) (cv none F - mulW N hθ (cv none F))
    rw [L2.inner_def, pot_eq, ← integral_const_mul]
    have r1 : (∫ z, ⟪(cv none F : (Fin N → ℍ) → ℂ) z, (cv none F - mulW N hθ (cv none F) : HN N) z⟫_ℂ ∂muN N).re =
      ∫ z, (⟪(cv none F : (Fin N → ℍ) → ℂ) z, (cv none F - mulW N hθ (cv none F) : HN N) z⟫_ℂ).re ∂muN N := (integral_re h1).symm
    rw [r1]
    refine integral_mono_ae h1.re (i1.const_mul θ) ?_
    filter_upwards [hs] with z a
    show (⟪(cv none F : (Fin N → ℍ) → ℂ) z, (cv none F - mulW N hθ (cv none F) : HN N) z⟫_ℂ).re ≤ _
    rw [a, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx z).2 (by positivity)

/-! ## 4. The coupled evolution -/

section coupled

variable {κ : Type*} (T : WaveSystem κ) (N) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

include hε in
theorem exists_specE : ∃ S : Spectral (formE T N) (formM N ε), ∀ n, S.lam n = lamN T N n ε := by
  have := separable_HN T N
  exact ⟨specAt (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) ε hε, fun n =>
    (lamAt_eq (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) hε _ n).symm⟩

/-- The eigenvectors of the coupled Hamiltonian. -/
def specE : Spectral (formE T N) (formM N ε) := (exists_specE N T hε).choose

theorem specE_lam (n : ℕ) : (specE N T hε).lam n = lamN T N n ε := (exists_specE N T hε).choose_spec n

include hε T in
theorem lamE_nonneg (n : ℕ) : 0 ≤ lamN T N n ε := le_trans (by positivity) (lamN_lower_bound T N hε n)

/-- The coupled evolution `e^{-tH}`. -/
def heatE {t : ℝ} (ht : 0 ≤ t) : HN N →L[ℂ] HN N :=
  Evolution.diag (specE N T hε).e (fun n => ((Real.exp (-(t * lamN T N n ε)) : ℝ) : ℂ)) 1
    fun n => norm_exp_le_one (mul_nonneg ht (lamE_nonneg N T hε n))

theorem norm_heatE_le {t : ℝ} (ht : 0 ≤ t) (f : HN N) : ‖heatE N T hε ht f‖ ≤ ‖f‖ := by
  have := Evolution.norm_diag_le (specE N T hε).e (fun n => norm_exp_le_one (mul_nonneg ht (lamE_nonneg N T hε n))) f
  rwa [one_mul] at this

theorem hasSum_heatE {t : ℝ} (ht : 0 ≤ t) (w : HN N) :
    HasSum (fun n => Real.exp (-(t * lamN T N n ε)) * ‖(specE N T hε).e.repr w n‖ ^ 2) (⟪w, heatE N T hε ht w⟫_ℂ).re := by
  rw [← (specE N T hε).e.repr.inner_map_map]
  refine (Complex.hasSum_re (lp.hasSum_inner _ _)).congr_fun fun n => ?_
  have h1 : (specE N T hε).e.repr (heatE N T hε ht w) n = ((Real.exp (-(t * lamN T N n ε)) : ℝ) : ℂ) * (specE N T hε).e.repr w n :=
    Evolution.repr_diag _ _ w n
  rw [h1, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The energy at coupling `ε`. -/
def enQ (ε : ℝ) (u : QN N) : ℝ := (‖u‖ ^ 2 - ‖embN N u‖ ^ 2) + ε * pot u

theorem enQ_eq (u : QN N) : (⟪u, formM N ε u⟫_ℂ).re = ‖embN N u‖ ^ 2 + enQ N ε u := by
  rw [re_inner_pert]; unfold enQ pot; ring

/-- Bessel's inequality in the energy (the first step of `Spectral.rayleigh_ge`, whose proof is followed). -/
theorem bessel_energy (u : QN N) (s : Finset ℕ) :
    ∑ k ∈ s, (1 + lamN T N k ε) * ‖(specE N T hε).e.repr (embN N u) k‖ ^ 2 ≤ (⟪u, formM N ε u⟫_ℂ).re := by
  set S := specE N T hε with hS
  have hM := one_le_formM N hε
  let c : ℕ → ℂ := fun k => ⟪S.e k, embN N u⟫_ℂ
  set w : QN N := ∑ k ∈ s, c k • S.φ k with hw
  have hlam : ∀ k, S.lam k = lamN T N k ε := specE_lam N T hε
  have h1 : ∀ k, ⟪u, formM N ε (S.φ k)⟫_ℂ = (1 + lamN T N k ε : ℂ) * conj (c k) := fun k => by
    rw [S.eig, hlam, inner_conj_symm]; rfl
  have h2 : ⟪u, formM N ε w⟫_ℂ = ((∑ k ∈ s, (1 + lamN T N k ε) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, map_sum, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, qsmul_right, h1, ← Complex.mul_conj']
    ring
  have h3 : ⟪w, formM N ε w⟫_ℂ = ((∑ k ∈ s, (1 + lamN T N k ε) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have : ∀ k ∈ s, ⟪w, formM N ε (S.φ k)⟫_ℂ = (1 + lamN T N k ε : ℂ) * conj (c k) := fun k hk => by
      rw [hw, sum_inner, Finset.sum_eq_single k]
      · rw [qsmul_left, S.inner_φ, if_pos rfl, hlam]; ring
      · intro m _ hm
        rw [qsmul_left, S.inner_φ, if_neg hm, mul_zero]
      · exact fun h => absurd hk h
    conv_lhs => rw [show formM N ε w = ∑ k ∈ s, c k • formM N ε (S.φ k) by rw [hw, map_sum]; simp only [map_smul]]
    rw [inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [qsmul_right, this k hk, ← Complex.mul_conj']
    ring
  have h4 : ⟪w, formM N ε u⟫_ℂ = ((∑ k ∈ s, (1 + lamN T N k ε) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← symm_of_one_le hM, ← q_conj, h2, Complex.conj_ofReal]
  have h5 := (sq_nonneg _).trans (norm_sq_le_inner hM (u - w))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h2, h3, h4] at h5
  simp only [Complex.sub_re, Complex.ofReal_re] at h5
  simp only [HilbertBasis.repr_apply_apply]
  show ∑ k ∈ s, (1 + lamN T N k ε) * ‖c k‖ ^ 2 ≤ _
  linarith

/-- **Jensen's inequality for the coupled evolution**, as the tangent line of `λ ↦ e^{-tλ}` at `q`. -/
theorem jensen {t : ℝ} (ht : 0 ≤ t) (u : QN N) (q : ℝ) :
    Real.exp (-(t * q)) * (‖embN N u‖ ^ 2 - t * (enQ N ε u - q * ‖embN N u‖ ^ 2)) ≤
      (⟪embN N u, heatE N T hε ht (embN N u)⟫_ℂ).re := by
  let d : ℕ → ℝ := fun n => ‖(specE N T hε).e.repr (embN N u) n‖ ^ 2
  have s0 : HasSum d (‖embN N u‖ ^ 2) := norm_sq_repr _ _
  have hd : ∀ n, 0 ≤ d n := fun n => by positivity
  have hle : ∀ s : Finset ℕ, ∑ k ∈ s, (1 + lamN T N k ε) * d k ≤ ‖embN N u‖ ^ 2 + enQ N ε u := fun s => by
    rw [← enQ_eq]; exact bessel_energy N T hε u s
  have hsum : Summable fun k => (1 + lamN T N k ε) * d k :=
    summable_of_sum_le (fun k => mul_nonneg (by linarith [lamE_nonneg N T hε k]) (hd k)) hle
  have hts : ∑' k, (1 + lamN T N k ε) * d k ≤ ‖embN N u‖ ^ 2 + enQ N ε u := hsum.tsum_le_of_sum_le hle
  have s1 := ((s0.mul_left (1 + t + t * q)).sub (hsum.hasSum.mul_left t)).mul_left (Real.exp (-(t * q)))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hasSum_le (fun n => ?_) s1 (hasSum_heatE N T hε ht (embN N u)))
  · nlinarith [mul_le_mul_of_nonneg_left hts ht]
  · have h1 := Real.add_one_le_exp (t * q - t * lamN T N n ε)
    have h2 : Real.exp (-(t * lamN T N n ε)) = Real.exp (-(t * q)) * Real.exp (t * q - t * lamN T N n ε) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right h1 (hd n)]

end coupled

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.coupling_sq
#print axioms RH.GravityLaw.CircleBox.exists_smooth
#print axioms RH.GravityLaw.CircleBox.core_heat
#print axioms RH.GravityLaw.CircleBox.core_weight
#print axioms RH.GravityLaw.CircleBox.jensen
