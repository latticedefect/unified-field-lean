import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.TraceAdm

/-!
# The waves equidistribute in the mean

For `f` continuous of compact support on the half plane, `μ_j(f) = ∫_tile f |ψ_j|²`.

* `mean_equidist`: for `h = hh g`, `t² ∑_j h(t Im s_j) μ_j(f) → (1/4π) ∫ h(r)|r| dr · ∫_tile f` as `t → 0`.
* `mean_count`: `t² ∑_j h(t Im s_j) → (1/4π) ∫ h(r)|r| dr · area`.
* `que_of_limit`: **if `μ_j(f)` converges, its limit is the mean of `f`.**

On the proof path: it is the part of quantum unique ergodicity that the trace formula gives; what is left is that the limits exist.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ComplexConjugate ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ} {g : ℝ → ℝ} {T : ℝ}

/-! ## The trace with a weight -/

theorem pretrace_weight (hb : IsWaveBasis b ψ s lam) {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (hsum : Summable fun j => ‖hsel k (s j)‖)
    {f : ℍ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    ∫ z in tile, (f z : ℂ) * Kd k z = ∑' j, conj (hsel k (s j)) * ((∫ z in tile, f z * ‖ψ j z‖ ^ 2 : ℝ) : ℂ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM I)
  set F : ℕ → ℍ → ℂ := fun j z => conj (hsel k (s j)) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) with hF
  have hFi : ∀ j, Integrable (F j) ((volume : Measure ℍ).restrict tile) := fun j => (norm_wave hb j).1.const_mul _
  have hFn : ∀ j z, ‖F j z‖ = ‖hsel k (s j)‖ * ‖ψ j z‖ ^ 2 := fun j z => by
    rw [hF]; simp only
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn : ∀ j, ∫ z in tile, ‖F j z‖ = ‖hsel k (s j)‖ := fun j => by
    simp_rw [hFn]
    rw [integral_const_mul]
    have h1 : ((∫ z in tile, ‖ψ j z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← integral_complex_ofReal]; exact (norm_wave hb j).2
    have h2 : (∫ z in tile, ‖ψ j z‖ ^ 2 : ℝ) = 1 := by exact_mod_cast h1
    rw [h2, mul_one]
  have hfin : ∑' j, ∫⁻ z in tile, ‖F j z‖ₑ ≠ ⊤ := by
    have h1 : ∀ j, ∫⁻ z in tile, ‖F j z‖ₑ = ENNReal.ofReal ‖hsel k (s j)‖ := fun j => by
      rw [← hn j, ofReal_integral_norm_eq_lintegral_enorm (hFi j)]
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hm : ∀ j, AEMeasurable (fun z => ‖F j z‖ₑ) ((volume : Measure ℍ).restrict tile) := fun j => (hFi j).aestronglyMeasurable.enorm
  rw [← lintegral_tsum hm] at hfin
  have hae := ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin
  have heq : ∀ᵐ z ∂((volume : Measure ℍ).restrict tile), (f z : ℂ) * Kd k z = ∑' j, (f z : ℂ) * F j z := by
    filter_upwards [hae, ae_restrict_mem measurableSet_tile] with z h1 h2
    rw [tsum_mul_left]
    congr 1
    refine (pretrace_point hb hk h2 ?_).symm
    have h3 : Summable fun j => ‖F j z‖ := by
      have := ENNReal.summable_toReal h1.ne
      simpa using this
    simpa only [hFn] using h3
  have hbd : ∀ j z, ‖(f z : ℂ) * F j z‖ ≤ M * ‖F j z‖ := fun j z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
  have hGi : ∀ j, Integrable (fun z => (f z : ℂ) * F j z) ((volume : Measure ℍ).restrict tile) := fun j =>
    Integrable.mono' ((hFi j).norm.const_mul M) ((Complex.continuous_ofReal.comp hf).aestronglyMeasurable.mul (hFi j).aestronglyMeasurable)
      (ae_of_all _ (hbd j))
  have hs : Summable fun j => ∫ z in tile, ‖(f z : ℂ) * F j z‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_) (hsum.mul_left M)
    rw [← hn j, ← integral_const_mul]
    exact integral_mono (hGi j).norm ((hFi j).norm.const_mul M) (hbd j)
  rw [integral_congr_ae heq, ← (hasSum_integral_of_summable_integral_norm hGi hs).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← integral_complex_ofReal, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hF]; push_cast; ring)

/-! ## Scaling the lengths -/

/-- `g(u/t)/t`. -/
def gsc (g : ℝ → ℝ) (t : ℝ) (u : ℝ) : ℝ := g (u / t) / t

theorem GT.scale (h : GT g T) {t : ℝ} (ht : 0 < t) : GT (gsc g t) (t * T) where
  pos := mul_pos ht h.pos
  even u := by unfold gsc; rw [neg_div, h.even]
  smooth := (h.smooth.comp (contDiff_id.div_const t)).div_const t
  zero u hu := by
    unfold gsc
    rw [h.zero _ (by rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]; linarith), zero_div]

theorem hh_gsc (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) : hh (gsc g t) r = hh g (t * r) := by
  have h := Measure.integral_comp_div (fun u => g u * Real.cos (t * r * u)) t
  rw [abs_of_pos ht, smul_eq_mul] at h
  unfold hh gsc
  have e : ∀ u, g (u / t) / t * Real.cos (r * u) = t⁻¹ * (g (u / t) * Real.cos (t * r * (u / t))) := fun u => by
    rw [show t * r * (u / t) = r * u by field_simp]; ring
  simp_rw [e]
  rw [integral_const_mul, h, inv_mul_cancel_left₀ ht.ne']

theorem GT.deriv_gsc (h : GT g T) {t : ℝ} (u : ℝ) : deriv (gsc g t) u = deriv g (u / t) / t ^ 2 := by
  have h1 := ((h.hasDerivAt (u / t)).comp u ((hasDerivAt_id u).div_const t)).div_const t
  have h2 : HasDerivAt (gsc g t) (deriv g (u / t) * (1 / t) / t) u := h1
  rw [h2.deriv]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp

/-- `g′` is at most linear. -/
theorem GT.deriv_lin (h : GT g T) : ∃ G : ℝ, 0 ≤ G ∧ ∀ u, |deriv g u| ≤ G * |u| := by
  have hd : Differentiable ℝ (deriv g) := h.contDiff_deriv.differentiable (by norm_num)
  have hc : Continuous (deriv (deriv g)) := h.contDiff_deriv.continuous_deriv (by norm_num)
  obtain ⟨G, hG⟩ := (h.compact.deriv.deriv).exists_bound_of_continuous hc
  refine ⟨G, (norm_nonneg _).trans (hG 0), fun u => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (x := 0) (y := u) (fun x _ => hd x) (fun x _ => hG x) trivial trivial
  rwa [h.deriv_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this

theorem sinh_le_lin {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) : Real.sinh x ≤ x * Real.cosh X := by
  have h := (convex_Icc (0 : ℝ) X).norm_image_sub_le_of_norm_deriv_le (f := Real.sinh) (C := Real.cosh X) (x := 0) (y := x)
    (fun y _ => Real.differentiable_sinh y) (fun y hy => by
      rw [Real.deriv_sinh, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh, abs_of_nonneg hy.1, abs_of_nonneg (hx.trans hX)]
      exact hy.2) ⟨le_rfl, hx.trans hX⟩ ⟨hx, hX⟩
  rw [Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx)] at h
  linarith

/-- **The size of the scaled profile**: `|k_t| ≤ M/t²`. -/
theorem GT.kinv_scale_le (h : GT g T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w, |kinv (gsc g t) w| ≤ M / t ^ 2 := by
  obtain ⟨G, hG0, hG⟩ := h.deriv_lin
  have hT := h.pos
  have hC := Real.cosh_pos (T / 2)
  refine ⟨G * T * Real.cosh (T / 2) / π, by positivity, fun t ht ht1 w => ?_⟩
  have hs := h.scale ht
  set L := t * T * Real.cosh (T / 2) with hL
  have hL0 : 0 < L := by positivity
  -- the bound on the integrand
  have hq : ∀ η : ℝ, η ≠ 0 → |qg (gsc g t) (η ^ 2 + max w 0)| ≤ (Icc (-L) L).indicator (fun _ => G / (2 * t ^ 3)) η := fun η hη => by
    set W := η ^ 2 + max w 0 with hW
    have hW0 : 0 < W := by have := le_max_right w 0; have := sq_pos_of_ne_zero hη; linarith
    set τ := tw W with hτ
    have hsh : Real.sinh (τ / 2) = √W / 2 := by rw [hτ, tw, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
    have hτ0 : 0 < τ := by
      have h1 : 0 < Real.sinh (τ / 2) := by rw [hsh]; have := Real.sqrt_pos.2 hW0; positivity
      linarith [Real.sinh_pos_iff.1 h1]
    have hWe : W = 4 * Real.sinh (τ / 2) ^ 2 := by rw [hsh, div_pow, Real.sq_sqrt hW0.le]; ring
    have hqv := hs.qg_sinh hτ0
    rw [← hWe] at hqv
    by_cases hηL : η ∈ Icc (-L) L
    · rw [indicator_of_mem hηL, hqv, h.deriv_gsc, abs_div, abs_div, abs_of_pos (by positivity : 0 < t ^ 2),
        abs_of_pos (by have := Real.sinh_pos_iff.2 hτ0; positivity : 0 < 2 * Real.sinh τ)]
      have h1 := hG (τ / t)
      rw [abs_div, abs_of_pos hτ0, abs_of_pos ht] at h1
      have h2 : τ ≤ Real.sinh τ := Real.self_le_sinh_iff.2 hτ0.le
      rw [div_div, div_le_div_iff₀ (by have := Real.sinh_pos_iff.2 hτ0; positivity) (by positivity)]
      calc |deriv g (τ / t)| * (2 * t ^ 3) ≤ (G * (τ / t)) * (2 * t ^ 3) := by gcongr
        _ = G * (t ^ 2 * (2 * τ)) := by field_simp
        _ ≤ G * (t ^ 2 * (2 * Real.sinh τ)) := by gcongr
    · rw [indicator_of_notMem hηL]
      have h1 : L < |η| := by by_contra hcon; push Not at hcon; exact hηL (abs_le.1 hcon)
      have h2 : Real.sinh (t * T / 2) ≤ t * T / 2 * Real.cosh (T / 2) := sinh_le_lin (by positivity) (by nlinarith)
      have h3 : Rg (t * T) ≤ W := by
        have h4 : 0 ≤ Real.sinh (t * T / 2) := Real.sinh_nonneg_iff.2 (by positivity)
        have h5 : (2 * Real.sinh (t * T / 2)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [hL]; linarith) 2
        have h6 : L ^ 2 ≤ η ^ 2 := by rw [← sq_abs η]; exact pow_le_pow_left₀ hL0.le h1.le 2
        have := le_max_right w 0
        unfold Rg; nlinarith
      rw [hs.qg_out h3, abs_zero]
  have hint : Integrable ((Icc (-L) L).indicator fun _ : ℝ => G / (2 * t ^ 3)) := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h1 : |∫ η : ℝ, qg (gsc g t) (η ^ 2 + max w 0)| ≤ ∫ η : ℝ, (Icc (-L) L).indicator (fun _ => G / (2 * t ^ 3)) η := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ η : ℝ, η ≠ 0)] with η hη
    rw [Real.norm_eq_abs]; exact hq η hη
  rw [integral_indicator measurableSet_Icc, setIntegral_const] at h1
  have h2 : volume.real (Icc (-L) L) = 2 * L := by rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [h2, smul_eq_mul] at h1
  have hp := Real.pi_pos
  rw [kinv, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / π)]
  calc 1 / π * |∫ η : ℝ, qg (gsc g t) (η ^ 2 + max w 0)| ≤ 1 / π * (2 * L * (G / (2 * t ^ 3))) := by gcongr
    _ = _ := by rw [hL]; field_simp

/-- The value at `0` from the transform. -/
theorem GT.kinv_zero_hh (h : GT g T) : kinv g 0 = 1 / (4 * π) * ∫ r, hh g r * (r * Real.tanh (π * r)) := by
  have hc := continuous_hh h.integrable
  obtain ⟨hi0, hi2⟩ := h.hh_integrable
  have hinvd := inversion_deriv (inversion h.smooth.continuous h.even h.integrable hi0) hc hi0 hi2
  obtain ⟨-, -, a3⟩ := parseval_sin (m := fun t => 1 / Real.sinh (t / 2)) hinvd hc hi2 KA.1 (by fun_prop)
  simp only [KA.2] at a3
  have e : ∀ t, deriv g t / Real.sinh (t / 2) = deriv g t * (1 / Real.sinh (t / 2)) := fun t => by rw [mul_one_div]
  have e2 : ∫ r, hh g r * (r * (π * Real.tanh (π * r))) = π * ∫ r, hh g r * (r * Real.tanh (π * r)) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun r => by ring)
  rw [h.kinv_zero]; simp_rw [e]; rw [a3, e2]
  have := Real.pi_pos.ne'
  field_simp; ring

/-- `(1/4π) ∫ h(r)|r| dr`. -/
def cW (g : ℝ → ℝ) : ℝ := 1 / (4 * π) * ∫ r, hh g r * |r|

theorem tanh_lim {r : ℝ} {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => r * Real.tanh (π * (r / τ n))) atTop (𝓝 |r|) := by
  have hinf : Tendsto (fun n => (τ n)⁻¹) atTop atTop := (tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτ0⟩).inv_tendsto_nhdsGT_zero
  have ht : Tendsto Real.tanh atTop (𝓝 1) := by
    have e : ∀ x : ℝ, Real.tanh x = 1 - 2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) := fun x => by
      have h1 := Real.exp_pos x
      have h2 : Real.exp (-(2 * x)) = (Real.exp x ^ 2)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      rw [Real.tanh_eq, h2, Real.exp_neg]; field_simp; ring
    have h0 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have := ((h0.const_mul 2).div (h0.const_add 1) (by norm_num)).const_sub 1
    simp only [mul_zero, add_zero, zero_div, sub_zero] at this
    exact this.congr fun x => (e x).symm
  have hp := Real.pi_pos
  rcases lt_trichotomy r 0 with h | h | h
  · have h1 : Tendsto (fun n => π * (-r) * (τ n)⁻¹) atTop atTop := hinf.const_mul_atTop (mul_pos hp (by linarith))
    have h2 := (ht.comp h1).const_mul (-r)
    rw [mul_one, ← abs_of_neg h] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    rw [abs_of_neg h, show π * (r / τ n) = -(π * -r * (τ n)⁻¹) by rw [div_eq_mul_inv]; ring, Real.tanh_neg]; ring
  · subst h; simp
  · have h1 : Tendsto (fun n => π * r * (τ n)⁻¹) atTop atTop := hinf.const_mul_atTop (mul_pos hp h)
    have h2 := (ht.comp h1).const_mul r
    rw [mul_one, ← abs_of_pos h] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    rw [abs_of_pos h, div_eq_mul_inv, mul_assoc]

theorem abs_tanh_le (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _), div_le_one (Real.cosh_pos _), Real.abs_sinh, ← Real.cosh_abs]
  exact (Real.sinh_lt_cosh _).le

theorem GT.hh_abs_integrable (h : GT g T) : Integrable fun r => |hh g r| * (1 + |r|) := by
  obtain ⟨hi0, hi2⟩ := h.hh_integrable
  refine Integrable.mono' ((hi0.abs.mul_const 2).add hi2.abs) ((continuous_hh h.integrable).abs.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg r)]
  have : |r| ≤ 1 + r ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|r| - 1), abs_nonneg r]
  nlinarith [abs_nonneg (hh g r)]

theorem GT.kinv_zero_lim (h : GT g T) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => τ n ^ 2 * kinv (gsc g (τ n)) 0) atTop (𝓝 (cW g)) := by
  have e : ∀ n, τ n ^ 2 * kinv (gsc g (τ n)) 0 = 1 / (4 * π) * ∫ r, hh g r * (r * Real.tanh (π * (r / τ n))) := fun n => by
    have ht := hτ0 n
    rw [(h.scale ht).kinv_zero_hh]
    simp_rw [hh_gsc g ht]
    have h1 := Measure.integral_comp_mul_left (fun r => hh g r * (r * Real.tanh (π * (r / τ n)))) (τ n)
    rw [abs_of_pos (inv_pos.2 ht), smul_eq_mul] at h1
    have h2 : ∀ r, hh g (τ n * r) * (τ n * r * Real.tanh (π * (τ n * r / τ n))) = τ n * (hh g (τ n * r) * (r * Real.tanh (π * r))) := fun r => by
      rw [mul_div_cancel_left₀ _ ht.ne']; ring
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    have h3 : ∫ r, hh g r * (r * Real.tanh (π * (r / τ n))) = τ n * (τ n * ∫ r, hh g (τ n * r) * (r * Real.tanh (π * r))) := by
      rw [h1, mul_inv_cancel_left₀ ht.ne']
    rw [h3]; ring
  simp_rw [e]
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) h.hh_abs_integrable (fun n => ae_of_all _ fun r => ?_)
    (ae_of_all _ fun r => (tanh_lim hτ0 hτ).const_mul _)
  · have h2 : Measurable fun r : ℝ => Real.tanh (π * (r / τ n)) := by
      have : (fun r : ℝ => Real.tanh (π * (r / τ n))) = fun r => Real.sinh (π * (r / τ n)) / Real.cosh (π * (r / τ n)) := funext fun r => Real.tanh_eq_sinh_div_cosh _
      rw [this]; fun_prop
    exact ((continuous_hh h.integrable).measurable.mul (measurable_id.mul h2)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (abs_tanh_le (π * (r / τ n))) (abs_nonneg r)
    linarith

/-! ## Equidistribution in the mean -/

theorem GT.summable_hsel (hb : IsWaveBasis b ψ s lam) (h : GT g T) : Summable fun j => ‖hsel (kinv g) (s j)‖ := by
  obtain ⟨C, hC0, hC⟩ := h.decay
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ((summable_waves hb (p := 3) (by norm_num)).mul_left (8 * C))
  rw [h.hsel_kinv (hb j).wave.half, Complex.norm_real, Real.norm_eq_abs]
  have h1 := cube_le (s j).im
  have h2 := hC (s j).im
  have h3 : (1 + |(s j).im|) ^ (-3 : ℝ) = 1 / (1 + |(s j).im|) ^ 3 := by
    rw [Real.rpow_neg (by positivity), one_div]; norm_num
  rw [h3, mul_one_div, le_div_iff₀ (by positivity)]
  calc |hh g (s j).im| * (1 + |(s j).im|) ^ 3 ≤ |hh g (s j).im| * (8 * (1 + (s j).im ^ 4)) := by gcongr
    _ ≤ 8 * C := by linarith

theorem GT.summable_hh (hb : IsWaveBasis b ψ s lam) (h : GT g T) : Summable fun j => |hh g (s j).im| :=
  (h.summable_hsel hb).congr fun j => by rw [h.hsel_kinv (hb j).wave.half, Complex.norm_real, Real.norm_eq_abs]

/-- `∫_tile f |ψ_j|²`. -/
def muW (ψ : ℕ → ℂ → ℂ) (f : ℍ → ℝ) (j : ℕ) : ℝ := ∫ z in tile, f z * ‖ψ j z‖ ^ 2

theorem muW_eq (hb : IsWaveBasis b ψ s lam) (h : GT g T) {f : ℍ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    ∫ z in tile, (f z : ℂ) * Kd (kinv g) z = ((∑' j, hh g (s j).im * muW ψ f j : ℝ) : ℂ) := by
  rw [pretrace_weight hb h.kinv_prf (h.summable_hsel hb) hf hM, Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [h.hsel_kinv (hb j).wave.half, Complex.conj_ofReal]; push_cast; rfl

theorem Rg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Rg a ≤ Rg b := by
  unfold Rg
  have h1 : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have h2 : Real.sinh (a / 2) ≤ Real.sinh (b / 2) := Real.sinh_le_sinh.2 (by linarith)
  nlinarith [pow_le_pow_left₀ h1 h2 2]

/-- **Equidistribution in the mean**: `τ² ∑_j h(τ Im s_j) μ_j(f)` tends to `cW g · ∫_tile f` as `τ → 0`. -/
theorem mean_equidist (hb : IsWaveBasis b ψ s lam) (h : GT g T) {f : ℍ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => τ n ^ 2 * ∑' j, hh g (τ n * (s j).im) * muW ψ f j) atTop (𝓝 (cW g * ∫ z in tile, f z)) := by
  classical
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨K, hK0, hK⟩ := h.kinv_scale_le
  have hT := h.pos
  -- the elements that matter
  obtain ⟨ρ, hρ⟩ := hfc.isCompact.isBounded.subset_closedBall I
  set ρ' := ρ + rad (Rg T) with hρ'
  have hfin := finite_meet (isCompact_closedBall I ρ) (isCompact_closedBall I ρ')
  set S : Finset BilliardBound.W := insert 1 hfin.toFinset with hS
  have hprf : ∀ n, Prf (kinv (gsc g (τ n))) (Rg (τ n * T)) := fun n => (h.scale (hτ0 n)).kinv_prf
  have hRg : ∀ n, 0 ≤ Rg (τ n * T) ∧ Rg (τ n * T) ≤ Rg T := fun n =>
    ⟨(Rg_pos (mul_pos (hτ0 n) hT)).le, Rg_mono (mul_pos (hτ0 n) hT).le (by nlinarith [hτ1 n, hτ0 n])⟩
  have hsum : ∀ n z, (f z : ℂ) * Kd (kinv (gsc g (τ n))) z =
      ∑ γ ∈ S, (f z : ℂ) * ((chi γ : ℂ) * (kinv (gsc g (τ n)) (uu z (γ • z : ℍ)) : ℂ)) := fun n z => by
    by_cases hz : z ∈ tsupport f
    · rw [Kd, tsum_eq_sum (s := S) fun γ hγ => ?_, Finset.mul_sum]
      have h1 : ¬dist z (γ • z) ≤ rad (Rg (τ n * T)) := fun hd => hγ (by
        rw [hS, Finset.mem_insert]; right
        rw [Set.Finite.mem_toFinset]
        refine ⟨z, hρ hz, ?_⟩
        have h2 : dist z I ≤ ρ := hρ hz
        have h3 := dist_triangle (γ • z) z I
        rw [dist_comm (γ • z) z] at h3
        have h4 : rad (Rg (τ n * T)) ≤ rad (Rg T) := by
          unfold rad; rw [abs_of_nonneg (hRg n).1, abs_of_nonneg ((hRg n).1.trans (hRg n).2)]; linarith [(hRg n).2]
        show dist (γ • z) I ≤ ρ'
        linarith)
      rw [(hprf n).zero_of_dist (not_le.1 h1)]; simp
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  -- each element
  have hlim : ∀ γ ∈ S, Tendsto (fun n => ∫ z in tile, ((τ n ^ 2 : ℝ) : ℂ) * ((f z : ℂ) * ((chi γ : ℂ) * (kinv (gsc g (τ n)) (uu z (γ • z : ℍ)) : ℂ)))) atTop
      (𝓝 (if γ = 1 then ((cW g * ∫ z in tile, f z : ℝ) : ℂ) else 0)) := fun γ _ => by
    have hbd : ∀ n z, ‖((τ n ^ 2 : ℝ) : ℂ) * ((f z : ℂ) * ((chi γ : ℂ) * (kinv (gsc g (τ n)) (uu z (γ • z : ℍ)) : ℂ)))‖ ≤ K * |f z| := fun n z => by
      have ht := hτ0 n
      rw [norm_mul, norm_mul, norm_chi_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < τ n ^ 2)]
      have h1 := hK (τ n) ht (hτ1 n) (uu z (γ • z : ℍ))
      calc τ n ^ 2 * (|f z| * |kinv (gsc g (τ n)) (uu z (γ • z : ℍ))|) ≤ τ n ^ 2 * (|f z| * (K / τ n ^ 2)) := by gcongr
        _ = _ := by field_simp
    have hmeas : ∀ n, AEStronglyMeasurable (fun z : ℍ => ((τ n ^ 2 : ℝ) : ℂ) * ((f z : ℂ) * ((chi γ : ℂ) * (kinv (gsc g (τ n)) (uu z (γ • z : ℍ)) : ℂ))))
        ((volume : Measure ℍ).restrict tile) := fun n =>
      (continuous_const.mul ((Complex.continuous_ofReal.comp hf).mul ((hprf n).continuous_fk γ))).aestronglyMeasurable
    have hbi : Integrable (fun z => K * |f z|) ((volume : Measure ℍ).restrict tile) :=
      ((hf.integrable_of_hasCompactSupport hfc).abs.const_mul K).restrict
    by_cases hγ : γ = 1
    · subst hγ
      rw [if_pos rfl, ← integral_const_mul, ← integral_complex_ofReal]
      refine tendsto_integral_of_dominated_convergence _ hmeas hbi (fun n => ae_of_all _ (hbd n)) (ae_of_all _ fun z => ?_)
      have h1 := (Complex.continuous_ofReal.tendsto _).comp ((h.kinv_zero_lim hτ0 hτ).mul_const (f z))
      refine h1.congr fun n => ?_
      simp only [Function.comp]
      rw [one_smul, uu_self, chi_one]; push_cast; ring
    · rw [if_neg hγ, ← integral_zero ℍ ℂ (μ := (volume : Measure ℍ).restrict tile)]
      refine tendsto_integral_of_dominated_convergence _ hmeas hbi (fun n => ae_of_all _ (hbd n)) ?_
      filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
      have hne : γ • z ≠ z := fun h' => hγ (eq_one_of_mem_tile hz (by rw [h']; exact hz))
      have hu : 0 < uu z (γ • z : ℍ) := by
        have h1 : 0 < dist z (γ • z) := dist_pos.2 (Ne.symm hne)
        exact lt_of_lt_of_le (by positivity) (sq_dist_le_uu z (γ • z))
      have hR0 : Tendsto (fun n => Rg (τ n * T)) atTop (𝓝 0) := by
        have hc : Continuous Rg := by unfold Rg; fun_prop
        have h2 := (hc.tendsto 0).comp (by simpa using hτ.mul_const T : Tendsto (fun n => τ n * T) atTop (𝓝 0))
        have h3 : Rg 0 = 0 := by simp [Rg]
        rw [h3] at h2; exact h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hR0.eventually (gt_mem_nhds hu)] with n hn
      rw [(hprf n).zero _ hn.le]; simp
  have h1 := tendsto_finset_sum S hlim
  have hone : (1 : BilliardBound.W) ∈ S := Finset.mem_insert_self _ _
  rw [Finset.sum_ite_eq' S 1, if_pos hone] at h1
  have h2 : ∀ n, ∑ γ ∈ S, ∫ z in tile, ((τ n ^ 2 : ℝ) : ℂ) * ((f z : ℂ) * ((chi γ : ℂ) * (kinv (gsc g (τ n)) (uu z (γ • z : ℍ)) : ℂ))) =
      ((τ n ^ 2 * ∑' j, hh g (τ n * (s j).im) * muW ψ f j : ℝ) : ℂ) := fun n => by
    have h3 := muW_eq hb (h.scale (hτ0 n)) hf hM
    simp only [hh_gsc g (hτ0 n)] at h3
    rw [Complex.ofReal_mul, ← h3, ← integral_const_mul, ← integral_finset_sum]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [hsum n z, Finset.mul_sum]
    · intro γ _
      refine Integrable.restrict ?_
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp hf).mul ((hprf n).continuous_fk γ))).integrable_of_hasCompactSupport
        ((hfc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right.mul_left)
  rw [tendsto_congr h2] at h1
  have h4 := (Complex.continuous_re.tendsto _).comp h1
  exact h4

/-! ## The number of waves in the mean -/

theorem oddKernel_lim {r : ℝ} {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => τ n * oddKernel (r / τ n)) atTop (𝓝 (|r| / 24)) := by
  -- the digamma series is `O(√|r|)`
  have hs : Summable fun j : ℕ => 1 / ((j : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h.mul_left ((2 : ℝ) ^ (3 / 2 : ℝ)))
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow (by norm_num) (by positivity)]
    push_cast
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  set S1 := ∑' j : ℕ, 1 / ((j : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) with hS1
  have hS10 : 0 ≤ S1 := tsum_nonneg fun j => by positivity
  have hS : ∀ r : ℝ, |∑' j : ℕ, r ^ 2 / (((j : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) ^ 2 + r ^ 2))| ≤ √|r| * S1 := fun r => by
    have hsum : HasSum (fun j : ℕ => √|r| * (1 / ((j : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) (√|r| * S1) := hs.hasSum.mul_left _
    rw [← Real.norm_eq_abs, ← hsum.tsum_eq]
    refine tsum_of_norm_bounded hsum.summable.hasSum fun j => ?_
    have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs r]
    have h0 := abs_nonneg r
    generalize |r| = x at *
    generalize (j : ℝ) + 1 / 2 = a at *
    have hx : √x ^ 2 = x := Real.sq_sqrt h0
    have ha2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    have hsa : 0 < √a := Real.sqrt_pos.2 ha
    have hsx := Real.sqrt_nonneg x
    have h32 : a ^ (3 / 2 : ℝ) = a * √a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h32, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    generalize √x = X at *
    generalize √a = A at *
    subst hx; subst ha2
    -- `X⁴ A³ ≤ X A² (A⁴ + X⁴)`
    have h5 : X ^ 3 * A ≤ A ^ 4 + X ^ 4 := by
      nlinarith [sq_nonneg (X ^ 2 - A ^ 2), sq_nonneg (X ^ 2 - X * A), sq_nonneg (X - A), mul_nonneg hsx hsa.le, sq_nonneg (X * A), sq_nonneg (X ^ 2), sq_nonneg (A ^ 2)]
    calc (X ^ 2) ^ 2 * (A ^ 2 * A) = X * A ^ 2 * (X ^ 3 * A) := by ring
      _ ≤ X * A ^ 2 * (A ^ 4 + X ^ 4) := by gcongr
      _ = _ := by ring
  set c0 := 1 + 1 + (|(-2 * Real.log 2 - Real.eulerMascheroniConstant + 3 / 2 * Real.log 2)|) with hc0
  have hp : 3 < π := Real.pi_gt_three
  have hrest : ∀ r, |oddKernel r - r * Real.tanh (π * r) / 24| ≤ c0 + √|r| * S1 := fun r => by
    have t2 : |1 / (16 * Real.cosh (π * r))| ≤ 1 := by
      have := Real.one_le_cosh (π * r)
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    have t3 : |Real.cosh (π * r / 3) / (6 * √3 * Real.cosh (π * r))| ≤ 1 := by
      have h1 : Real.cosh (π * r / 3) ≤ Real.cosh (π * r) := by
        rw [Real.cosh_le_cosh, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [abs_nonneg (π * r)]
      have h2 := Real.cosh_pos (π * r)
      have h3 : 1 ≤ √(3 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
      rw [abs_of_pos (by have := Real.cosh_pos (π * r / 3); positivity), div_le_one (by positivity)]; nlinarith
    have t4 : |(RH.TriangleFamily.reDigammaHalf r + 3 / 2 * Real.log 2) / (4 * π)| ≤
        √|r| * S1 + |(-2 * Real.log 2 - Real.eulerMascheroniConstant + 3 / 2 * Real.log 2)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π), digamma_bounds]
      refine (div_le_self (abs_nonneg _) (by linarith)).trans ?_
      refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (hS r) le_rfl))
      congr 1; ring
    have e : oddKernel r - r * Real.tanh (π * r) / 24 = 1 / (16 * Real.cosh (π * r)) + Real.cosh (π * r / 3) / (6 * √3 * Real.cosh (π * r)) -
        (RH.TriangleFamily.reDigammaHalf r + 3 / 2 * Real.log 2) / (4 * π) := by unfold oddKernel; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have h1 : Tendsto (fun n => τ n * (oddKernel (r / τ n) - r / τ n * Real.tanh (π * (r / τ n)) / 24)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => √(τ n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hτ
      rwa [Real.sqrt_zero] at this
    have h2 : Tendsto (fun n => τ n * c0 + √(τ n) * (√|r| * S1)) atTop (𝓝 0) := by
      simpa using (hτ.mul_const c0).add (hsq.mul_const (√|r| * S1))
    refine squeeze_zero_norm (fun n => ?_) h2
    have ht := hτ0 n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (hrest _) ht.le).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos ht, Real.sqrt_div (abs_nonneg r)]
    have h3 : √(τ n) ^ 2 = τ n := Real.sq_sqrt ht.le
    have h4 : 0 < √(τ n) := Real.sqrt_pos.2 ht
    field_simp
    linear_combination -(√|r| * S1) * h3
  have h2 := h1.add ((tanh_lim (r := r) hτ0 hτ).div_const 24)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  have := (hτ0 n).ne'
  field_simp; ring

/-- **The number of waves in the mean.** -/
theorem mean_count (hb : IsWaveBasis b ψ s lam) (h : GT g T) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : Tendsto τ atTop (𝓝 0)) : Tendsto (fun n => τ n ^ 2 * ∑' j, hh g (τ n * (s j).im)) atTop (𝓝 (cW g * (π / 6))) := by
  obtain ⟨D, hD0, hD⟩ := oddKernel_le
  have hT := h.pos
  have h1 : Tendsto (fun n => ∫ r, hh g r * (τ n * oddKernel (r / τ n))) atTop (𝓝 (∫ r, hh g r * (|r| / 24))) := by
    refine tendsto_integral_of_dominated_convergence (fun r => D * (|hh g r| * (1 + |r|))) (fun n => ?_) (h.hh_abs_integrable.const_mul D)
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => (oddKernel_lim hτ0 hτ).const_mul _)
    · exact ((continuous_hh h.integrable).measurable.mul (measurable_const.mul (measurable_oddKernel.comp (measurable_id.div_const _)))).aestronglyMeasurable
    · have ht := hτ0 n
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
      have h2 := hD (r / τ n)
      rw [abs_div, abs_of_pos ht] at h2
      calc |hh g r| * (τ n * |oddKernel (r / τ n)|) ≤ |hh g r| * (τ n * (D * (1 + |r| / τ n))) := by gcongr
        _ = |hh g r| * (D * (τ n + |r|)) := by field_simp
        _ ≤ |hh g r| * (D * (1 + |r|)) := by have := hτ1 n; gcongr
        _ = _ := by ring
  have h2 : ∫ r, hh g r * (|r| / 24) = cW g * (π / 6) := by
    have e : ∀ r, hh g r * (|r| / 24) = 1 / 24 * (hh g r * |r|) := fun r => by ring
    simp_rw [e]; rw [integral_const_mul, cW]
    have := Real.pi_pos.ne'
    field_simp; ring
  rw [h2] at h1
  refine h1.congr' ?_
  have hsmall : ∀ᶠ n in atTop, τ n * T < Real.log (9 / 4) := by
    have h3 : Tendsto (fun n => τ n * T) atTop (𝓝 0) := by simpa using hτ.mul_const T
    exact h3.eventually (gt_mem_nhds (Real.log_pos (by norm_num)))
  filter_upwards [hsmall] with n hn
  have ht := hτ0 n
  have h3 := trace_GT hb (h.scale ht)
  simp only [hh_gsc g ht] at h3
  have h4 : ∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * gsc g (τ n) (ellO p) = 0 := by
    rw [tsum_congr fun p => ?_, tsum_zero]
    have h5 : Real.log (9 / 4) ≤ ellO p := by rw [Real.log_le_iff_le_exp (by norm_num)]; exact ell_lower p
    rw [(h.scale ht).zero _ (by rw [abs_of_pos (ellO_pos p)]; linarith), mul_zero]
  rw [h3, h4, add_zero]
  have h5 := Measure.integral_comp_mul_left (fun r => hh g r * (τ n * oddKernel (r / τ n))) (τ n)
  rw [abs_of_pos (inv_pos.2 ht), smul_eq_mul] at h5
  have e : ∀ r, hh g (τ n * r) * (τ n * oddKernel (τ n * r / τ n)) = τ n * (hh g (τ n * r) * oddKernel r) := fun r => by
    rw [mul_div_cancel_left₀ _ ht.ne']; ring
  simp_rw [e] at h5
  rw [integral_const_mul] at h5
  rw [sq, mul_assoc, h5, mul_inv_cancel_left₀ ht.ne']

/-! ## A positive test function -/

/-- The bump convolved with itself. -/
def gPos (u : ℝ) : ℝ := ∫ v, cutB v * cutB (u - v)

theorem gPos_GT : GT gPos 4 := by
  have hc := cutB_GT
  refine ⟨by norm_num, fun t => ?_, ?_, fun t ht => ?_⟩
  · have h1 := integral_neg_eq_self (fun v => cutB v * cutB (-t - v)) volume
    unfold gPos
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [cutB.neg, show -t - -v = -(t - v) by ring, cutB.neg]
  · have h1 := cutB_GT.compact.contDiff_convolution_right (n := 4) (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      (f := fun u => cutB u) (g := fun u => cutB u) hc.integrable.locallyIntegrable hc.smooth
    exact h1
  · unfold gPos
    rw [integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)]
    by_cases hv : 2 ≤ |v|
    · have : cutB v = 0 := hc.zero v hv
      simp [this]
    · push Not at hv
      have h2 : 2 ≤ |t - v| := by
        have := abs_sub_abs_le_abs_sub t v
        linarith
      have : cutB (t - v) = 0 := hc.zero _ h2
      simp [this]

theorem hh_gPos (r : ℝ) : hh gPos r = hh (fun u => cutB u) r ^ 2 := by
  have hc := cutB_GT
  have hi := hc.integrable
  have hodd : ∫ t, cutB t * Real.sin (r * t) = 0 := by
    have h1 := integral_neg_eq_self (fun t => cutB t * Real.sin (r * t)) volume
    have h2 : ∀ t, cutB (-t) * Real.sin (r * -t) = -(cutB t * Real.sin (r * t)) := fun t => by rw [cutB.neg, mul_neg, Real.sin_neg]; ring
    simp_rw [h2, integral_neg] at h1
    linarith
  have hbs : Integrable fun t => cutB t * Real.sin (r * t) :=
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hbc : Integrable fun t => cutB t * Real.cos (r * t) :=
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  set Ψ : ℝ × ℝ → ℝ := fun q => cutB q.2 * cutB (q.1 - q.2) * Real.cos (r * q.1) with hΨ
  have hΨc : Continuous Ψ := by
    have := hc.smooth.continuous
    exact ((this.comp continuous_snd).mul (this.comp (continuous_fst.sub continuous_snd))).mul (by fun_prop)
  have hΨi : Integrable Ψ (volume.prod volume) := by
    refine hΨc.integrable_of_hasCompactSupport (HasCompactSupport.intro ((isCompact_Icc (a := -4) (b := (4 : ℝ))).prod (isCompact_Icc (a := -2) (b := (2 : ℝ)))) fun q hq => ?_)
    by_cases h1 : 2 ≤ |q.2|
    · have : cutB q.2 = 0 := hc.zero _ h1
      simp only [hΨ, this]; ring
    · push Not at h1
      have h2 : 4 < |q.1| := by
        by_contra hcon; push Not at hcon
        exact hq ⟨abs_le.1 hcon, abs_le.1 h1.le⟩
      have h3 : 2 ≤ |q.1 - q.2| := by have := abs_sub_abs_le_abs_sub q.1 q.2; linarith
      have : cutB (q.1 - q.2) = 0 := hc.zero _ h3
      simp only [hΨ, this]; ring
  have h1 : hh gPos r = ∫ v, ∫ u, Ψ (u, v) := by
    rw [← integral_integral_swap (f := fun u v => Ψ (u, v)) hΨi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [hΨ, gPos]; rw [integral_mul_const]
  have h2 : ∀ v, ∫ u, Ψ (u, v) = cutB v * Real.cos (r * v) * hh (fun u => cutB u) r := fun v => by
    rw [← integral_add_right_eq_self (fun u => Ψ (u, v)) v]
    have e : ∀ u, Ψ (u + v, v) = cutB v * Real.cos (r * v) * (cutB u * Real.cos (r * u)) - cutB v * Real.sin (r * v) * (cutB u * Real.sin (r * u)) := fun u => by
      simp only [hΨ]
      rw [add_sub_cancel_right, mul_add, Real.cos_add]; ring
    simp_rw [e]
    rw [integral_sub (hbc.const_mul _) (hbs.const_mul _), integral_const_mul, integral_const_mul, hodd]
    simp [hh]
  rw [h1]
  simp_rw [h2]
  rw [integral_mul_const, sq]; rfl

theorem cW_gPos : 0 < cW gPos := by
  have hc := continuous_hh cutB_GT.integrable
  have hp := Real.pi_pos
  have h0 : 0 < hh (fun u => cutB u) 0 := by
    have : hh (fun u => cutB u) 0 = ∫ u, cutB u := by unfold hh; simp
    rw [this]; exact cutB.integral_pos
  set F : ℝ → ℝ := fun r => hh gPos r * |r| with hF
  have hFc : Continuous F := (continuous_hh gPos_GT.integrable).mul continuous_abs
  have hFi : Integrable F := by
    refine Integrable.mono' gPos_GT.hh_abs_integrable hFc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hF0 : 0 ≤ F := fun r => by simp only [hF]; rw [hh_gPos]; exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have h1 : 0 < ∫ r, F r := by
    rw [integral_pos_iff_support_of_nonneg hF0 hFi]
    refine hFc.isOpen_support.measure_pos volume ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto 0).eventually (lt_mem_nhds h0))
    refine ⟨δ / 2, ?_⟩
    have h2 := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    simp only [hF, Function.mem_support]
    rw [hh_gPos, abs_of_pos (by linarith)]
    positivity
  unfold cW
  positivity

/-! ## If the limit exists it is the mean -/

/-- **The limit of the wave densities can only be the mean of `f`.** -/
theorem que_of_limit (hb : IsWaveBasis b ψ s lam) {f : ℍ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {L : ℝ}
    (hL : Tendsto (muW ψ f) atTop (𝓝 L)) : L = (volume.real tile)⁻¹ * ∫ z in tile, f z := by
  have h := gPos_GT
  set τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hτd
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  have hτ1 : ∀ n, τ n ≤ 1 := fun n => by
    simp only [hτd]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have m1 := mean_equidist hb h hf hfc hτ0 hτ1 hτ
  have m2 := mean_count hb h hτ0 hτ1 hτ
  have hnn : ∀ r, 0 ≤ hh gPos r := fun r => by rw [hh_gPos]; exact sq_nonneg _
  have hsw : ∀ n, Summable fun j => hh gPos (τ n * (s j).im) := fun n => by
    have := (h.scale (hτ0 n)).summable_hh hb
    simp only [hh_gsc gPos (hτ0 n)] at this
    exact this.congr fun j => abs_of_nonneg (hnn _)
  obtain ⟨Bd, hBd⟩ := hL.bddAbove_range
  obtain ⟨Bd', hBd'⟩ := hL.bddBelow_range
  set Q := |Bd| + |Bd'| + |L| with hQ
  have hdiff : ∀ j, |muW ψ f j - L| ≤ Q := fun j => by
    have h1 : muW ψ f j ≤ Bd := hBd ⟨j, rfl⟩
    have h2 : Bd' ≤ muW ψ f j := hBd' ⟨j, rfl⟩
    rw [abs_le]
    constructor <;> linarith [le_abs_self Bd, neg_abs_le Bd', le_abs_self L, neg_abs_le L, abs_nonneg Bd, abs_nonneg Bd']
  have hsd : ∀ n, Summable fun j => hh gPos (τ n * (s j).im) * (muW ψ f j - L) := fun n =>
    Summable.of_norm_bounded ((hsw n).mul_right Q) fun j => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn _)]
      exact mul_le_mul_of_nonneg_left (hdiff j) (hnn _)
  -- the difference tends to `0`
  obtain ⟨C, hC0, hC⟩ := h.decay
  have hCle : ∀ r, hh gPos r ≤ C := fun r => by
    have := hC r
    rw [abs_of_nonneg (hnn r)] at this
    nlinarith [mul_nonneg (hnn r) (by positivity : (0 : ℝ) ≤ r ^ 4)]
  have key : Tendsto (fun n => τ n ^ 2 * ∑' j, hh gPos (τ n * (s j).im) * (muW ψ f j - L)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set W := cW gPos * (π / 6) + 1 with hW
    have hW0 : 0 < W := by have := cW_gPos; have := Real.pi_pos; positivity
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hL (ε / (2 * W)) (by positivity)
    have e1 : ∀ᶠ n in atTop, τ n ^ 2 * ∑' j, hh gPos (τ n * (s j).im) < W := m2.eventually (gt_mem_nhds (by linarith))
    have e2 : ∀ᶠ n in atTop, τ n ^ 2 * (J * (C * Q)) < ε / 2 := by
      have : Tendsto (fun n => τ n ^ 2 * (J * (C * Q))) atTop (𝓝 0) := by simpa using (hτ.pow 2).mul_const (J * (C * Q))
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := (e1.and e2).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have ht2 : 0 < τ n ^ 2 := pow_pos (hτ0 n) 2
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos ht2]
    have h3 : |∑' j, hh gPos (τ n * (s j).im) * (muW ψ f j - L)| ≤ ∑' j, ((if j < J then C * Q else 0) + ε / (2 * W) * hh gPos (τ n * (s j).im)) := by
      have hfs : Summable fun j : ℕ => if j < J then C * Q else 0 :=
        (hasSum_sum_of_ne_finset_zero (s := Finset.range J) fun j hj => if_neg fun h => hj (Finset.mem_range.2 h)).summable
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded (hfs.add ((hsw n).mul_left _)).hasSum fun j => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn _)]
      split_ifs with hj
      · have h4 : hh gPos (τ n * (s j).im) * |muW ψ f j - L| ≤ C * Q := mul_le_mul (hCle _) (hdiff j) (abs_nonneg _) hC0
        have h5 : 0 ≤ ε / (2 * W) * hh gPos (τ n * (s j).im) := mul_nonneg (by positivity) (hnn _)
        linarith
      · have h4 := (hJ j (not_lt.1 hj)).le
        rw [Real.dist_eq] at h4
        rw [zero_add, mul_comm]
        exact mul_le_mul_of_nonneg_right h4 (hnn _)
    have hfs : Summable fun j : ℕ => if j < J then C * Q else 0 :=
      (hasSum_sum_of_ne_finset_zero (s := Finset.range J) fun j hj => if_neg fun h => hj (Finset.mem_range.2 h)).summable
    have h6 : ∑' j : ℕ, (if j < J then C * Q else 0) = J * (C * Q) := by
      rw [tsum_eq_sum (s := Finset.range J) fun j hj => if_neg fun h => hj (Finset.mem_range.2 h),
        Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hfs.tsum_add ((hsw n).mul_left _), h6, tsum_mul_left] at h3
    calc τ n ^ 2 * |∑' j, hh gPos (τ n * (s j).im) * (muW ψ f j - L)|
        ≤ τ n ^ 2 * (J * (C * Q) + ε / (2 * W) * ∑' j, hh gPos (τ n * (s j).im)) := by gcongr
      _ = τ n ^ 2 * (J * (C * Q)) + ε / (2 * W) * (τ n ^ 2 * ∑' j, hh gPos (τ n * (s j).im)) := by ring
      _ < ε / 2 + ε / (2 * W) * W := by
          have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < ε / (2 * W))
          linarith
      _ = ε := by field_simp; ring
  have h7 := key.add (m2.mul_const L)
  have h8 : ∀ n, τ n ^ 2 * (∑' j, hh gPos (τ n * (s j).im) * (muW ψ f j - L)) + τ n ^ 2 * (∑' j, hh gPos (τ n * (s j).im)) * L =
      τ n ^ 2 * ∑' j, hh gPos (τ n * (s j).im) * muW ψ f j := fun n => by
    rw [mul_assoc, ← tsum_mul_right, ← mul_add, ← (hsd n).tsum_add ((hsw n).mul_right L)]
    congr 1
    exact tsum_congr fun j => by ring
  have h9 := tendsto_nhds_unique (h7.congr h8) m1
  rw [zero_add] at h9
  have hcw := cW_gPos
  have h10 : π / 6 * L = ∫ z in tile, f z := mul_left_cancel₀ hcw.ne' (by linarith)
  rw [WeylLaw.area_tile_real, ← h10]
  have := Real.pi_pos.ne'
  field_simp

end RH.GravityLaw.ClassicalLimit
