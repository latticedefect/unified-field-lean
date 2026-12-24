import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Kernels

/-!
# The trace formula in the test function `h`

For `g` of class `GT`, `hh g r = ∫ g(t) cos(rt) dt`.

* `decay4`: four integrable derivatives give `|hh g r| (1 + r⁴) ≤ ∫ |g| + ∫ |g⁗|`.
* `inversion`, `inversion_deriv`: `g` and `g′` from `hh g`.
* `geoK_kinv`: the area, rotation and cusp terms of the kernel of `g` are `∫ hh g r · oddKernel r dr`.
* `trace_GT`: **the trace formula for test functions `h = hh g`, `g` smooth of compact support.**

On the proof path: this is the trace formula with the terms the tree's `TraceData` asks for, on a dense class.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real FourierTransform
open MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis

/-- The area, elliptic and boundary terms of the table:
`r tanh(πr)/24 + 1/(16 cosh πr) + cosh(πr/3)/(6√3 cosh πr) − (Re ψ(½ + ir) + (3/2) log 2)/(4π)`. -/
def oddKernel (r : ℝ) : ℝ :=
  r * Real.tanh (π * r) / 24 + 1 / (16 * Real.cosh (π * r)) + Real.cosh (π * r / 3) / (6 * √3 * Real.cosh (π * r)) -
    (RH.TriangleFamily.reDigammaHalf r + 3 / 2 * Real.log 2) / (4 * π)

/-- The cosine transform. -/
def hh (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t, g t * Real.cos (r * t)

/-- Integrating by parts twice. -/
theorem parts_two {f f' f'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t) (hi : Integrable f)
    (hi1 : Integrable f') (hi2 : Integrable f'') (r : ℝ) : ∫ t, f'' t * Real.cos (r * t) = -(r ^ 2) * ∫ t, f t * Real.cos (r * t) := by
  have hc : ∀ t, HasDerivAt (fun t => Real.cos (r * t)) (-(r * Real.sin (r * t))) t := fun t => by
    have := (Real.hasDerivAt_cos (r * t)).comp t ((hasDerivAt_id t).const_mul r)
    exact this.congr_deriv (by simp; ring)
  have hs : ∀ t, HasDerivAt (fun t => r * Real.sin (r * t)) (r ^ 2 * Real.cos (r * t)) t := fun t => by
    have := ((Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).const_mul r
    exact this.congr_deriv (by simp; ring)
  have bc : ∀ {φ : ℝ → ℝ}, Integrable φ → Integrable fun t => φ t * Real.cos (r * t) := fun {φ} hφ =>
    hφ.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have bs : ∀ {φ : ℝ → ℝ}, Integrable φ → Integrable fun t => φ t * (r * Real.sin (r * t)) := fun {φ} hφ =>
    hφ.mul_bdd (c := |r|) (by fun_prop) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have k1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t => Real.cos (r * t)) (v := f') (u' := fun t => -(r * Real.sin (r * t)))
    (v' := f'') (fun t _ => hc t) (fun t _ => h2 t) ((bc hi2).congr (ae_of_all _ fun t => mul_comm _ _))
    ((bs hi1).neg.congr (ae_of_all _ fun t => by simp only [Pi.neg_apply, Pi.mul_apply]; ring)) ((bc hi1).congr (ae_of_all _ fun t => mul_comm _ _))
  have k2 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t => r * Real.sin (r * t)) (v := f) (u' := fun t => r ^ 2 * Real.cos (r * t))
    (v' := f') (fun t _ => hs t) (fun t _ => h1 t) ((bs hi1).congr (ae_of_all _ fun t => mul_comm _ _))
    (((bc hi).const_mul (r ^ 2)).congr (ae_of_all _ fun t => by simp only [Pi.mul_apply]; ring)) ((bs hi).congr (ae_of_all _ fun t => mul_comm _ _))
  have e1 : ∫ t, f'' t * Real.cos (r * t) = ∫ t, Real.cos (r * t) * f'' t := integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have e2 : ∫ t, -(r * Real.sin (r * t)) * f' t = -∫ t, r * Real.sin (r * t) * f' t := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have e3 : ∫ t, r ^ 2 * Real.cos (r * t) * f t = r ^ 2 * ∫ t, f t * Real.cos (r * t) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [e1, k1, e2, k2, e3]; ring

theorem abs_hh_le {f : ℝ → ℝ} (hi : Integrable f) (r : ℝ) : |hh f r| ≤ ∫ t, |f t| := by
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi.abs (ae_of_all _ fun t => ?_))
  simp only
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **Decay of the transform.** -/
theorem decay4 {f : ℕ → ℝ → ℝ} (hd : ∀ j < 4, ∀ t, HasDerivAt (f j) (f (j + 1) t) t) (hi : ∀ j ≤ 4, Integrable (f j)) (r : ℝ) :
    |hh (f 0) r| * (1 + r ^ 4) ≤ (∫ t, |f 0 t|) + ∫ t, |f 4 t| := by
  have k1 := parts_two (hd 0 (by norm_num)) (hd 1 (by norm_num)) (hi 0 (by norm_num)) (hi 1 (by norm_num)) (hi 2 (by norm_num)) r
  have k2 := parts_two (hd 2 (by norm_num)) (hd 3 (by norm_num)) (hi 2 (by norm_num)) (hi 3 (by norm_num)) (hi 4 (by norm_num)) r
  have k3 : hh (f 4) r = r ^ 4 * hh (f 0) r := by
    show ∫ t, f 4 t * Real.cos (r * t) = r ^ 4 * ∫ t, f 0 t * Real.cos (r * t)
    rw [k2, k1]; ring
  have k4 := abs_hh_le (hi 0 (by norm_num)) r
  have k5 := abs_hh_le (hi 4 le_rfl) r
  rw [k3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 4)] at k5
  linarith

variable {g : ℝ → ℝ} {T : ℝ}

theorem GT.compact (h : GT g T) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => h.zero t (by
    by_contra hcon; push Not at hcon; exact ht (abs_le.1 hcon.le))

theorem GT.iter (h : GT g T) : (∀ j < 4, ∀ t, HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g t) t) ∧
    ∀ j ≤ 4, Continuous (iteratedDeriv j g) ∧ HasCompactSupport (iteratedDeriv j g) := by
  have hs : ∀ j : ℕ, HasCompactSupport (iteratedDeriv j g) := fun j => by
    induction j with
    | zero => rw [iteratedDeriv_zero]; exact h.compact
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  constructor
  · intro j hj t
    rw [iteratedDeriv_succ]
    exact (h.smooth.differentiable_iteratedDeriv j (by exact_mod_cast hj) t).hasDerivAt
  · exact fun j hj => ⟨h.smooth.continuous_iteratedDeriv j (by exact_mod_cast hj), hs j⟩

theorem GT.integrable (h : GT g T) : Integrable g := h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem GT.decay (h : GT g T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |hh g r| * (1 + r ^ 4) ≤ C := by
  obtain ⟨h1, h2⟩ := h.iter
  refine ⟨_, by positivity, fun r => ?_⟩
  have := decay4 h1 (fun j hj => (h2 j hj).1.integrable_of_hasCompactSupport (h2 j hj).2) r
  rwa [iteratedDeriv_zero] at this

theorem continuous_hh {f : ℝ → ℝ} (hi : Integrable f) : Continuous (hh f) := by
  refine continuous_of_dominated (bound := fun t => |f t|) (fun r => ?_) (fun r => ae_of_all _ fun t => ?_) hi.abs (ae_of_all _ fun t => by fun_prop)
  · exact hi.aestronglyMeasurable.mul (by fun_prop)
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem hh_even (f : ℝ → ℝ) (r : ℝ) : hh f (-r) = hh f r := by
  unfold hh; exact integral_congr_ae (ae_of_all _ fun t => by simp only; rw [neg_mul, Real.cos_neg])

theorem weight_integrable : Integrable fun r : ℝ => (1 + r ^ 2) / (1 + r ^ 4) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul 2) (by
    refine Continuous.aestronglyMeasurable (Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity)) (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (r ^ 2 - 1)]

theorem GT.hh_integrable (h : GT g T) : Integrable (hh g) ∧ Integrable fun r => hh g r * r ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := h.decay
  have hc := continuous_hh h.integrable
  have key : ∀ r, |hh g r| ≤ C / (1 + r ^ 4) := fun r => by rw [le_div_iff₀ (by positivity)]; exact hC r
  constructor
  · refine Integrable.mono' (weight_integrable.const_mul C) hc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    refine (key r).trans ?_
    rw [← mul_div_assoc]
    gcongr
    nlinarith [sq_nonneg r]
  · refine Integrable.mono' (weight_integrable.const_mul C) (hc.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    calc |hh g r| * r ^ 2 ≤ C / (1 + r ^ 4) * r ^ 2 := by gcongr; exact key r
      _ ≤ C * ((1 + r ^ 2) / (1 + r ^ 4)) := by
          rw [div_mul_eq_mul_div, ← mul_div_assoc]; gcongr; linarith

/-- **Fourier inversion** for an even continuous integrable function with an integrable transform. -/
theorem inversion {f : ℝ → ℝ} (hc : Continuous f) (hev : ∀ t, f (-t) = f t) (hi : Integrable f) (hhi : Integrable (hh f)) (u : ℝ) :
    f u = 1 / (2 * π) * ∫ r, hh f r * Real.cos (r * u) := by
  set F : ℝ → ℂ := fun t => (f t : ℂ) with hF
  -- the odd part of the transform vanishes
  have hodd : ∀ r : ℝ, ∫ t, f t * Real.sin (r * t) = 0 := fun r => by
    have h1 := integral_neg_eq_self (fun t => f t * Real.sin (r * t)) volume
    have h2 : ∀ t, f (-t) * Real.sin (r * -t) = -(f t * Real.sin (r * t)) := fun t => by rw [hev, mul_neg, Real.sin_neg]; ring
    simp_rw [h2, integral_neg] at h1
    linarith
  have hbs : ∀ r : ℝ, Integrable fun t => f t * Real.sin (r * t) := fun r =>
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hbc : ∀ r : ℝ, Integrable fun t => f t * Real.cos (r * t) := fun r =>
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hft : ∀ v : ℝ, 𝓕 F v = ((hh f (2 * π * v) : ℝ) : ℂ) := fun v => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e : ∀ t : ℝ, Complex.exp (↑(-2 * π * t * v) * Complex.I) • F t =
        ((f t * Real.cos (2 * π * v * t) : ℝ) : ℂ) - ((f t * Real.sin (2 * π * v * t) : ℝ) : ℂ) * Complex.I := fun t => by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show -2 * π * t * v = -(2 * π * v * t) by ring, Real.cos_neg,
        Real.sin_neg, smul_eq_mul, hF]
      push_cast; ring
    simp_rw [e]
    rw [integral_sub (hbc _).ofReal ((hbs _).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hodd]
    simp [hh]
  have hFi : Integrable (𝓕 F) := by
    rw [show 𝓕 F = fun v => ((hh f (2 * π * v) : ℝ) : ℂ) from funext hft]
    exact (hhi.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).ofReal
  have h1 := congrFun ((Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq hi.ofReal hFi) u
  rw [Real.fourierInv_eq'] at h1
  have h2 := congrArg Complex.re h1
  simp only [Function.comp, Complex.ofReal_re] at h2
  have hint : Integrable fun v : ℝ => Complex.exp (↑(2 * π * inner ℝ v u) * Complex.I) • 𝓕 F v := by
    refine hFi.bdd_mul (c := 1) ?_ (ae_of_all _ fun v => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have : Continuous fun v : ℝ => inner ℝ v u := continuous_id.inner continuous_const
      fun_prop
    · rw [Complex.norm_exp_ofReal_mul_I]
  have h3 := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at h3
  have h4 : ∀ v : ℝ, (Complex.exp (↑(2 * π * inner ℝ v u) * Complex.I) • 𝓕 F v).re = hh f (2 * π * v) * Real.cos (2 * π * v * u) := fun v => by
    rw [hft, smul_eq_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]
    congr 2
    simp; ring
  rw [← h2]
  show (∫ v : ℝ, Complex.exp (↑(2 * π * inner ℝ v u) * Complex.I) • 𝓕 F v).re = _
  rw [← h3, integral_congr_ae (ae_of_all _ h4), Measure.integral_comp_mul_left (fun r => hh f r * Real.cos (r * u)) (2 * π), smul_eq_mul,
    abs_of_pos (by positivity), one_div]

/-- The derivative from the transform. -/
theorem inversion_deriv {f : ℝ → ℝ} (hf : ∀ u, f u = 1 / (2 * π) * ∫ r, hh f r * Real.cos (r * u)) (hc : Continuous (hh f))
    (hi0 : Integrable (hh f)) (hi2 : Integrable fun r => hh f r * r ^ 2) (u : ℝ) :
    deriv f u = -(1 / (2 * π)) * ∫ r, hh f r * (r * Real.sin (r * u)) := by
  have hb : Integrable fun r => |hh f r| * |r| := by
    refine Integrable.mono' (hi0.abs.add hi2.abs) (hc.abs.mul continuous_abs).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg r)]
    have : |r| ≤ 1 + r ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|r| - 1), abs_nonneg r]
    nlinarith [abs_nonneg (hh f r)]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun u r => hh f r * Real.cos (r * u))
    (F' := fun u r => -(hh f r * (r * Real.sin (r * u)))) (x₀ := u) (s := univ) (bound := fun r => |hh f r| * |r|) univ_mem
    (Eventually.of_forall fun u => (hc.mul (by fun_prop)).aestronglyMeasurable)
    (hi0.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
    ((hc.mul (by fun_prop)).neg.aestronglyMeasurable) (ae_of_all _ fun r x _ => by
      rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) hb (ae_of_all _ fun r x _ => by
      have := ((Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r)).const_mul (hh f r)
      exact this.congr_deriv (by simp; ring))).2
  have h1 : f = fun u => 1 / (2 * π) * ∫ r, hh f r * Real.cos (r * u) := funext hf
  have h2 := (hd.const_mul (1 / (2 * π))).deriv
  rw [← h1] at h2
  rw [h2, integral_neg]; ring

/-- Against an integrable even kernel. -/
theorem parseval_cos {f m : ℝ → ℝ} (hf : ∀ u, f u = 1 / (2 * π) * ∫ r, hh f r * Real.cos (r * u)) (hc : Continuous (hh f)) (hi : Integrable (hh f))
    (hm : Integrable m) (hmm : Measurable m) : (Integrable fun r => hh f r * ∫ u, m u * Real.cos (r * u)) ∧
    ∫ u, f u * m u = 1 / (2 * π) * ∫ r, hh f r * ∫ u, m u * Real.cos (r * u) := by
  set Ψ : ℝ × ℝ → ℝ := fun p => hh f p.1 * (m p.2 * Real.cos (p.1 * p.2)) with hΨ
  have hΨi : Integrable Ψ (volume.prod volume) := by
    refine Integrable.mono' (hi.norm.mul_prod hm.norm) ?_ (ae_of_all _ fun p => ?_)
    · exact ((hc.measurable.comp measurable_fst).mul ((hmm.comp measurable_snd).mul (by fun_prop))).aestronglyMeasurable
    · simp only [hΨ]
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have e1 : ∀ r, ∫ u, Ψ (r, u) = hh f r * ∫ u, m u * Real.cos (r * u) := fun r => integral_const_mul _ _
  constructor
  · have := hΨi.integral_prod_left
    simpa only [e1] using this
  · have h1 : ∀ u, f u * m u = 1 / (2 * π) * ∫ r, Ψ (r, u) := fun u => by
      rw [hf u, mul_assoc, ← integral_mul_const]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun r => by simp only [hΨ]; ring)
    rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul, ← integral_integral_swap (f := fun r u => Ψ (r, u)) hΨi]
    simp_rw [e1]

/-- The derivative against a kernel on the half line that may be singular at `0`. -/
theorem parseval_sin {f m : ℝ → ℝ} (hf : ∀ u, deriv f u = -(1 / (2 * π)) * ∫ r, hh f r * (r * Real.sin (r * u))) (hc : Continuous (hh f))
    (hi : Integrable fun r => hh f r * r ^ 2) (hm : IntegrableOn (fun t => t * m t) (Ioi 0)) (hmm : Measurable m) :
    (Integrable fun r => hh f r * (r * ∫ u in Ioi (0 : ℝ), m u * Real.sin (r * u))) ∧ (IntegrableOn (fun u => deriv f u * m u) (Ioi 0)) ∧
    ∫ u in Ioi (0 : ℝ), deriv f u * m u = -(1 / (2 * π)) * ∫ r, hh f r * (r * ∫ u in Ioi (0 : ℝ), m u * Real.sin (r * u)) := by
  set Ψ : ℝ × ℝ → ℝ := fun p => hh f p.1 * (p.1 * (m p.2 * Real.sin (p.1 * p.2))) with hΨ
  have hΨi : Integrable Ψ (volume.prod (volume.restrict (Ioi 0))) := by
    refine Integrable.mono' (hi.norm.mul_prod hm.norm) ?_ ?_
    · exact ((hc.measurable.comp measurable_fst).mul (measurable_fst.mul ((hmm.comp measurable_snd).mul (by fun_prop)))).aestronglyMeasurable
    · have h0 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))), 0 < p.2 := by
        have := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)
        exact this
      filter_upwards [h0] with p hp
      simp only [hΨ]
      simp only [norm_mul, Real.norm_eq_abs, abs_pow]
      have h1 := Real.abs_sin_le_abs (x := p.1 * p.2)
      rw [abs_mul] at h1
      calc |hh f p.1| * (|p.1| * (|m p.2| * |Real.sin (p.1 * p.2)|)) ≤ |hh f p.1| * (|p.1| * (|m p.2| * (|p.1| * |p.2|))) := by gcongr
        _ = _ := by ring
  have e1 : ∀ r, ∫ u in Ioi (0 : ℝ), Ψ (r, u) = hh f r * (r * ∫ u in Ioi (0 : ℝ), m u * Real.sin (r * u)) := fun r => by
    simp only [hΨ]; rw [integral_const_mul, integral_const_mul]
  have h1 : ∀ u, deriv f u * m u = -(1 / (2 * π)) * ∫ r, Ψ (r, u) := fun u => by
    rw [hf u, mul_assoc, ← integral_mul_const]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun r => by simp only [hΨ]; ring)
  refine ⟨?_, ?_, ?_⟩
  · have := hΨi.integral_prod_left
    simpa only [e1] using this
  · refine (hΨi.integral_prod_right.const_mul (-(1 / (2 * π)))).congr (ae_of_all _ fun u => (h1 u).symm)
  · rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul, ← integral_integral_swap (f := fun r u => Ψ (r, u)) hΨi]
    simp_rw [e1]

end RH.GravityLaw.ClassicalLimit
