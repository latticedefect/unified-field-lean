import Vendor.Whole.Dec29.TwistedTorus.Laplace

/-!
# Laplace's method with a rate

Tom, 2026-12-29: "Make β₀(l) explicit, so the steps reach an l that grows with β".

* **`laplace_rate`**: if `f x ≥ c |x − z|²` everywhere and `f x` is `q (x − z)` up to the factor `η` for `|x − z| < r`, then `(√β)ⁿ ∫ e^{−βf}` is `∫ e^{−q}` up to the factor `3ε`, as soon as
  `n η ≤ ε` and `e^{−βcr²/2} (√(2C/c))ⁿ ≤ ε`, where `q h ≤ C |h|²`.

Why it is here: `laplace` in `Laplace.lean` is a limit; for a box whose size grows with the coupling the two conditions are needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory Filter Topology Metric Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem qform_norm_sq : QForm fun h : E => ‖h‖ ^ 2 :=
  ⟨by fun_prop, fun t h => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs], ⟨1, one_pos, fun h => by rw [one_mul]⟩⟩

/-- `∫ e^{−a|h|²}` is a power of `a`. -/
theorem scale_norm_sq {a : ℝ} (ha : 0 < a) (z : E) : (√a) ^ Module.finrank ℝ E * ∫ x, exp (-(a * ‖x - z‖ ^ 2)) ∂μ = ∫ h, exp (-‖h‖ ^ 2) ∂μ :=
  (qform_norm_sq (E := E)).integral_univ μ ha z

variable {q f : E → ℝ} {z : E} {c C r η ε β : ℝ}

/-- The part of a Gaussian off a ball, against the whole of a flatter one. -/
theorem tail_le (hc : 0 < c) (hC : 0 < C) (hq : QForm q) (hup : ∀ h, q h ≤ C * ‖h‖ ^ 2) (hr : 0 ≤ r) (hβ : 0 < β) :
    (√β) ^ Module.finrank ℝ E * ∫ x in (ball z r)ᶜ, exp (-(β * (c * ‖x - z‖ ^ 2))) ∂μ ≤ exp (-(β * c * r ^ 2 / 2)) * √(2 * C / c) ^ Module.finrank ℝ E * ∫ h, exp (-q h) ∂μ := by
  set n := Module.finrank ℝ E
  set K := ∫ h : E, exp (-‖h‖ ^ 2) ∂μ with hK
  have hi : ∀ a : ℝ, 0 < a → Integrable (fun x : E => exp (-(a * ‖x - z‖ ^ 2))) μ := fun a ha => (integrable_exp_norm_sq μ ha).comp_sub_right z
  have h1 : ∫ x in (ball z r)ᶜ, exp (-(β * (c * ‖x - z‖ ^ 2))) ∂μ ≤ exp (-(β * c * r ^ 2 / 2)) * ∫ x, exp (-(β * (c / 2) * ‖x - z‖ ^ 2)) ∂μ := by
    have hi1 : Integrable (fun x : E => exp (-(β * (c * ‖x - z‖ ^ 2)))) μ := by simpa only [mul_assoc] using hi (β * c) (by positivity)
    have hi2 := (hi (β * (c / 2)) (by positivity)).const_mul (exp (-(β * c * r ^ 2 / 2)))
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hi1.integrableOn hi2.integrableOn measurableSet_ball.compl fun x hx => ?_).trans (setIntegral_le_integral hi2 (Eventually.of_forall fun x => by positivity))
    have hx' : r ≤ ‖x - z‖ := by rw [← dist_eq_norm]; exact not_lt.1 fun h => hx (mem_ball.2 h)
    have h2 : r ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ hr hx' 2
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_pos hβ hc]
  have h2 := scale_norm_sq μ (show 0 < β * (c / 2) by positivity) z
  rw [sqrt_mul hβ.le, mul_pow, mul_assoc, ← hK] at h2
  have h3 := scale_norm_sq μ hC (0 : E)
  simp only [sub_zero] at h3
  rw [← hK] at h3
  have h4 : ∫ x, exp (-(C * ‖x‖ ^ 2)) ∂μ ≤ ∫ h, exp (-q h) ∂μ :=
    integral_mono (integrable_exp_norm_sq μ hC) (hq.integrable_one μ) fun h => exp_le_exp.2 (neg_le_neg (hup h))
  have hs : 0 < √(c / 2) ^ n := pow_pos (sqrt_pos.2 (by positivity)) n
  have h5 : √(2 * C / c) ^ n * √(c / 2) ^ n = √C ^ n := by
    rw [← mul_pow, ← sqrt_mul (by positivity)]; congr 2; field_simp
  calc (√β) ^ n * ∫ x in (ball z r)ᶜ, exp (-(β * (c * ‖x - z‖ ^ 2))) ∂μ
      ≤ (√β) ^ n * (exp (-(β * c * r ^ 2 / 2)) * ∫ x, exp (-(β * (c / 2) * ‖x - z‖ ^ 2)) ∂μ) := by gcongr
    _ = exp (-(β * c * r ^ 2 / 2)) * ((√β) ^ n * ∫ x, exp (-(β * (c / 2) * ‖x - z‖ ^ 2)) ∂μ) := by ring
    _ ≤ exp (-(β * c * r ^ 2 / 2)) * (√(2 * C / c) ^ n * ∫ h, exp (-q h) ∂μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
        rw [← mul_le_mul_iff_right₀ hs]
        refine le_of_eq ?_
        calc √(c / 2) ^ n * ((√β) ^ n * ∫ x, exp (-(β * (c / 2) * ‖x - z‖ ^ 2)) ∂μ) = (√β) ^ n * (√(c / 2) ^ n * ∫ x, exp (-(β * (c / 2) * ‖x - z‖ ^ 2)) ∂μ) := by ring
          _ = K := by rw [← h2]
          _ = √C ^ n * ∫ x, exp (-(C * ‖x‖ ^ 2)) ∂μ := h3.symm
          _ = _ := by rw [← h5]; ring
    _ = _ := by ring

theorem pow_sqrt_le {n : ℕ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (h : n * η ≤ ε) (hε : ε ≤ 1) : (√(1 - η) ^ n)⁻¹ ≤ 1 + 2 * ε ∧ 1 - ε ≤ (√(1 + η) ^ n)⁻¹ := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) h
  constructor
  · have h1 : (√(1 - η))⁻¹ ≤ exp η := by
      rw [inv_le_comm₀ (sqrt_pos.2 (by linarith)) (exp_pos _), ← exp_neg]
      refine le_sqrt_of_sq_le ?_
      rw [← exp_nat_mul]
      have h2 := one_sub_inv_le_log_of_pos (show 0 < 1 - η by linarith)
      have h3 : -(2 * η) ≤ 1 - (1 - η)⁻¹ := by
        rw [neg_le_sub_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      calc exp (((2 : ℕ) : ℝ) * -η) ≤ exp (log (1 - η)) := exp_le_exp.2 (by push_cast; linarith)
        _ = 1 - η := exp_log (by linarith)
    rw [← inv_pow]
    calc (√(1 - η))⁻¹ ^ n ≤ exp η ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = exp (n * η) := (exp_nat_mul η n).symm
      _ ≤ exp ε := exp_le_exp.2 h
      _ ≤ 1 + 2 * ε := by
          have := abs_le.1 (abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, hε⟩))
          nlinarith [this.2]
  · have h1 : √(1 + η) ≤ exp η := by
      refine sqrt_le_iff.2 ⟨(exp_pos _).le, ?_⟩
      have h2 := add_one_le_exp η
      nlinarith [one_le_exp hη]
    have h2 : √(1 + η) ^ n ≤ exp ε := (pow_le_pow_left₀ (sqrt_nonneg _) h1 n).trans (by rw [← exp_nat_mul]; exact exp_le_exp.2 h)
    have h3 : (exp ε)⁻¹ ≤ (√(1 + η) ^ n)⁻¹ := inv_anti₀ (pow_pos (sqrt_pos.2 (by linarith)) n) h2
    rw [← exp_neg] at h3
    linarith [add_one_le_exp (-ε)]

/-- **Laplace's method with a rate.** -/
theorem laplace_rate (hq : QForm q) (hc : 0 < c) (hC : 0 < C) (hlow : ∀ h, c * ‖h‖ ^ 2 ≤ q h) (hup : ∀ h, q h ≤ C * ‖h‖ ^ 2) (hm : Measurable f) (hf : ∀ x, c * ‖x - z‖ ^ 2 ≤ f x)
    (hr : 0 < r) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hloc : ∀ x, ‖x - z‖ < r → |f x - q (x - z)| ≤ η * q (x - z)) (hε : ε ≤ 1) (h1 : Module.finrank ℝ E * η ≤ ε) (hβ : 0 < β)
    (h2 : exp (-(β * c * r ^ 2 / 2)) * √(2 * C / c) ^ Module.finrank ℝ E ≤ ε) :
    (1 - 3 * ε) * ∫ h, exp (-q h) ∂μ ≤ (√β) ^ Module.finrank ℝ E * ∫ x, exp (-(β * f x)) ∂μ ∧ (√β) ^ Module.finrank ℝ E * ∫ x, exp (-(β * f x)) ∂μ ≤ (1 + 3 * ε) * ∫ h, exp (-q h) ∂μ := by
  set n := Module.finrank ℝ E with hn
  set I := ∫ h, exp (-q h) ∂μ with hI
  have hIpos : 0 < I := hq.integral_pos μ
  obtain ⟨p1, p2⟩ := pow_sqrt_le hη hη1 h1 hε
  have hsn : 0 < (√β) ^ n := pow_pos (sqrt_pos.2 hβ) n
  have htail := (tail_le μ (z := z) hc hC hq hup hr.le hβ).trans (mul_le_mul_of_nonneg_right h2 hIpos.le)
  rw [← hn] at htail
  have hgi0 : Integrable (fun x : E => exp (-(β * (c * ‖x - z‖ ^ 2)))) μ := by
    simpa only [mul_assoc] using (integrable_exp_norm_sq μ (show 0 < β * c by positivity)).comp_sub_right z
  set g : E → ℝ := fun x => exp (-(β * f x)) with hg
  have hle : ∀ x, g x ≤ exp (-(β * (c * ‖x - z‖ ^ 2))) := fun x => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hf x) hβ.le))
  have hgi : Integrable g μ := hgi0.mono' (by fun_prop) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle x)
  have hsplit := integral_add_compl (μ := μ) (measurableSet_ball (x := z) (ε := r)) hgi
  have hoff : (√β) ^ n * ∫ x in (ball z r)ᶜ, g x ∂μ ≤ ε * I :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_on hgi.integrableOn hgi0.integrableOn measurableSet_ball.compl fun x _ => hle x) hsn.le).trans htail
  have hoff0 : 0 ≤ ∫ x in (ball z r)ᶜ, g x ∂μ := setIntegral_nonneg measurableSet_ball.compl fun x _ => (exp_pos _).le
  have ha1 : 0 < β * (1 + η) := by positivity
  have ha2 : 0 < β * (1 - η) := mul_pos hβ (by linarith)
  have hu1 := hq.integral_univ μ ha1 z
  have hu2 := hq.integral_univ μ ha2 z
  rw [sqrt_mul hβ.le, mul_pow, ← hn, ← hI] at hu1 hu2
  have hs1 : 0 < √(1 + η) ^ n := pow_pos (sqrt_pos.2 (by linarith)) n
  have hs2 : 0 < √(1 - η) ^ n := pow_pos (sqrt_pos.2 (by linarith)) n
  have hi1 := (hq.integrable μ ha1).comp_sub_right z
  have hi2 := (hq.integrable μ ha2).comp_sub_right z
  constructor
  · -- from below
    have a1 : ∫ x in ball z r, exp (-(β * (1 + η) * q (x - z))) ∂μ ≤ ∫ x in ball z r, g x ∂μ := by
      refine setIntegral_mono_on hi1.integrableOn hgi.integrableOn measurableSet_ball fun x hx => ?_
      have := (abs_le.1 (hloc x (by rwa [← dist_eq_norm]))).2
      show exp _ ≤ exp _
      rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have a2 := integral_add_compl (μ := μ) (measurableSet_ball (x := z) (ε := r)) hi1
    have a3 : (√β) ^ n * ∫ x in (ball z r)ᶜ, exp (-(β * (1 + η) * q (x - z))) ∂μ ≤ ε * I := by
      refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hi1.integrableOn hgi0.integrableOn measurableSet_ball.compl fun x _ => ?_) hsn.le).trans htail
      rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hlow _).trans ?_) hβ.le
      nlinarith [hq.nonneg (x - z)]
    have a4 : (√β) ^ n * ∫ x, exp (-(β * (1 + η) * q (x - z))) ∂μ = (√(1 + η) ^ n)⁻¹ * I := by
      rw [eq_inv_mul_iff_mul_eq₀ hs1.ne', ← hu1]; ring
    have a5 : (1 - ε) * I ≤ (√(1 + η) ^ n)⁻¹ * I := mul_le_mul_of_nonneg_right p2 hIpos.le
    have a6 : (√β) ^ n * ∫ x in ball z r, exp (-(β * (1 + η) * q (x - z))) ∂μ ≤ (√β) ^ n * ∫ x, g x ∂μ :=
      mul_le_mul_of_nonneg_left (a1.trans (by rw [← hsplit]; linarith)) hsn.le
    rw [← a2, mul_add] at a4
    nlinarith [mul_nonneg hsn.le hoff0, le_trans (mul_nonneg hsn.le hoff0) hoff]
  · have a1 : ∫ x in ball z r, g x ∂μ ≤ ∫ x, exp (-(β * (1 - η) * q (x - z))) ∂μ := by
      refine (setIntegral_mono_on hgi.integrableOn hi2.integrableOn measurableSet_ball fun x hx => ?_).trans (setIntegral_le_integral hi2 (Eventually.of_forall fun x => (exp_pos _).le))
      have := (abs_le.1 (hloc x (by rwa [← dist_eq_norm]))).1
      show exp _ ≤ exp _
      rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have a4 : (√β) ^ n * ∫ x, exp (-(β * (1 - η) * q (x - z))) ∂μ = (√(1 - η) ^ n)⁻¹ * I := by
      rw [eq_inv_mul_iff_mul_eq₀ hs2.ne', ← hu2]; ring
    have a5 := mul_le_mul_of_nonneg_right p1 hIpos.le
    have a6 := mul_le_mul_of_nonneg_left a1 hsn.le
    rw [← hsplit, mul_add]
    linarith

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.laplace_rate
