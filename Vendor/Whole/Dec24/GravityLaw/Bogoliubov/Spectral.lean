import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Packets

/-!
# The Kruskal frequencies of a packet, frequency by frequency

For a packet `f(u)` with amplitudes `ft f ω`, the weights of its positive and negative frequencies in `U = −e^{−κu}` are
`(κ/2π²) ∫ |ft f ω|² |Γ(1 + iω/κ)|² e^{±πω/κ} dω` (`posPart_toU`, `negPart_toU`): the change of modes is diagonal in `ω`, and the
two densities stand in the ratio `e^{2πω/κ}`.

The proof: in the variable `log k` the transform in `U` is a convolution with `κ e^{κx} e^{−c e^{κx}}`, whose Fourier transform is the
Gamma integral `gammaLaplace`; Plancherel's formula for `Re c > 0`, then `c → ±i`.

On the proof path: this is `|α|² = e^{2πω/κ} |β|²`, the second hypothesis of `RH.HawkingRungs.planck_of_bogoliubov`, for packets.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Complex MeasureTheory Set Filter Topology FourierTransform
open scoped ComplexConjugate Convolution

/-- Smoothness of every finite order (Mathlib's `∞`, whose scope also takes the letter `ω`). -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Plancherel's formula for integrable functions with integrable transform -/

/-- Plancherel's formula for a continuous integrable function with integrable Fourier transform. -/
theorem plancherel_of_integrable {h : ℝ → ℂ} (hc : Continuous h) (hi : Integrable h) (hF : Integrable (𝓕 h)) :
    ∫ s, ‖h s‖ ^ 2 = ∫ w, ‖𝓕 h w‖ ^ 2 := by
  have hinv : 𝓕⁻ (𝓕 h) = h := hc.fourierInv_fourier_eq hi hF
  have hci : Integrable (fun s => conj (h s)) := (integrable_norm_iff
    (continuous_conj.comp hc).aestronglyMeasurable).1 (by simpa using hi.norm)
  have hex : ∫ w, 𝓕 (fun s => conj (h s)) w * 𝓕 h (-w) = ∫ s, conj (h s) * 𝓕 (fun w => 𝓕 h (-w)) s := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
      (ν := volume) Real.continuous_fourierChar continuous_inner hci hF.comp_neg
    simpa using! this
  have h1 : ∀ s, 𝓕 (fun w => 𝓕 h (-w)) s = h s := by
    intro s
    conv_rhs => rw [← hinv]
    rw [Real.fourierInv_eq_fourier_comp_neg]
  have h2 : ∀ w, 𝓕 (fun s => conj (h s)) w = conj (𝓕 h (-w)) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, conj_ofReal, conj_I]
    congr 2; push_cast; ring
  have hsq : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  simp only [h1, h2, hsq] at hex
  rw [integral_complex_ofReal, integral_complex_ofReal] at hex
  have hex' : (∫ w, ‖𝓕 h (-w)‖ ^ 2) = ∫ s, ‖h s‖ ^ 2 := by exact_mod_cast hex
  rw [← hex', integral_neg_eq_self (fun w => ‖𝓕 h w‖ ^ 2)]

/-! ## The substitution `y = e^{κx}` -/

theorem hasDerivAt_expK (κ x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (κ * x)) (κ * Real.exp (κ * x)) x := by
  have h : HasDerivAt (fun u : ℝ => κ * u) κ x := by
    simpa only [id, mul_one] using (hasDerivAt_id x).const_mul κ
  exact h.exp.congr_deriv (by ring)

theorem range_expK {κ : ℝ} (hκ : κ ≠ 0) : (fun x : ℝ => Real.exp (κ * x)) '' univ = Ioi 0 := by
  ext y
  simp only [image_univ, mem_range, mem_Ioi]
  constructor
  · rintro ⟨x, rfl⟩; exact Real.exp_pos _
  · intro h; exact ⟨Real.log y / κ, by rw [mul_div_cancel₀ _ hκ, Real.exp_log h]⟩

theorem expK_inj {κ : ℝ} (hκ : κ ≠ 0) : Function.Injective (fun x : ℝ => Real.exp (κ * x)) := fun _ _ h =>
  mul_left_cancel₀ hκ (Real.exp_injective h)

theorem integral_expK {κ : ℝ} (hκ : 0 < κ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : ℝ → V) :
    ∫ y in Ioi (0 : ℝ), F y = ∫ x, (κ * Real.exp (κ * x)) • F (Real.exp (κ * x)) := by
  rw [← range_expK hκ.ne', integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_expK κ x).hasDerivWithinAt) (expK_inj hκ.ne').injOn, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [abs_of_pos (by positivity)]

theorem integrable_expK {κ : ℝ} (hκ : 0 < κ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ → V}
    (hF : IntegrableOn F (Ioi 0)) : Integrable (fun x => (κ * Real.exp (κ * x)) • F (Real.exp (κ * x))) := by
  rw [← range_expK hκ.ne', integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_expK κ x).hasDerivWithinAt) (expK_inj hκ.ne').injOn, integrableOn_univ] at hF
  refine hF.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [abs_of_pos (by positivity)]

/-! ## The kernel -/

/-- The kernel `κ e^{κx} e^{−c e^{κx}}` of the transform in the variable `log k`. -/
def ker (κ : ℝ) (c : ℂ) (x : ℝ) : ℂ := ((κ * Real.exp (κ * x) : ℝ) : ℂ) * cexp (-(c * (Real.exp (κ * x) : ℝ)))

theorem ker_continuous (κ : ℝ) (c : ℂ) : Continuous (ker κ c) := by unfold ker; fun_prop

theorem ker_integrable {κ : ℝ} (hκ : 0 < κ) {c : ℂ} (hc : 0 < c.re) : Integrable (ker κ c) := by
  have h := integrable_expK hκ (integrableOn_cpow_cexp (a := 1) (by simp) hc)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [sub_self, cpow_zero, one_mul, real_smul]; rfl

/-- The Fourier transform of the kernel is the Gamma integral: `c^{−(1 + iω/κ)} Γ(1 + iω/κ)`. -/
theorem ft_ker {κ : ℝ} (hκ : 0 < κ) {c : ℂ} (hc : 0 < c.re) (ω : ℝ) :
    ft (ker κ c) ω = c ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I)) * Gamma (1 + ((ω / κ : ℝ) : ℂ) * I) := by
  rw [← gammaLaplace (by simp) hc, integral_expK hκ, ft]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_smul, ker, add_sub_cancel_left]
  have h1 : ((Real.exp (κ * x) : ℝ) : ℂ) ^ (((ω / κ : ℝ) : ℂ) * I) = cexp (I * ω * x) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
    congr 1
    have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    push_cast; field_simp
  rw [h1]; ring

/-! ## The transform in `U` as an integral over `u` -/

/-- `∫ f(u) κ e^{−κu} e^{−ck e^{−κu}} du`: at `c = i` the transform in `U` of the packet at `k`, at `c = −i` the one at `−k`. -/
def lap (κ : ℝ) (f : ℝ → ℂ) (c : ℂ) (k : ℝ) : ℂ :=
  ∫ u, f u * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * cexp (-(c * k * (Real.exp (-(κ * u)) : ℝ))))

theorem ft_toU {κ : ℝ} (hκ : 0 < κ) (f : ℝ → ℂ) (k : ℝ) :
    ft (toU κ f) k = lap κ f I k ∧ ft (toU κ f) (-k) = lap κ f (-I) k := by
  have h : ∀ j : ℝ, ft (toU κ f) j = ∫ u, f u * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) *
      cexp (-(I * j * (Real.exp (-(κ * u)) : ℝ)))) := by
    intro j
    rw [ft, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iio (0 : ℝ)), integral_kruskal hκ]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [toU_kruskal hκ.ne']
      rw [show I * (j : ℂ) * (kruskalU κ u : ℂ) = -(I * j * (Real.exp (-(κ * u)) : ℝ)) by
        rw [kruskalU]; push_cast; ring]
      ring
    · intro U hU
      have : ¬ U < 0 := hU
      simp [toU, this]
  refine ⟨h k, ?_⟩
  rw [h (-k), lap]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  congr 3
  push_cast; ring

/-- In the variable `s = log k/κ` the transform is a convolution with the kernel. -/
theorem conv_eq {κ : ℝ} (f : ℝ → ℂ) (c : ℂ) (s : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ker κ c) s = ((Real.exp (κ * s) : ℝ) : ℂ) * lap κ f c (Real.exp (κ * s)) := by
  rw [convolution, lap, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ContinuousLinearMap.mul_apply', ker]
  have : Real.exp (κ * (s - u)) = Real.exp (κ * s) * Real.exp (-(κ * u)) := by rw [← Real.exp_add]; ring_nf
  rw [this]
  push_cast
  ring_nf

/-- **The weight of the regularised transform**: for `Re c > 0`,
`∫₀^∞ k |lap f c k|² dk = (κ/2π) ∫ |ft f ω|² |c^{−(1+iω/κ)}|² |Γ(1 + iω/κ)|² dω`. -/
theorem lap_weight {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) {c : ℂ}
    (hc : 0 < c.re) :
    ∫ k in Ioi (0 : ℝ), k * ‖lap κ f c k‖ ^ 2 =
      κ / (2 * Real.pi) * ∫ ω, ‖ft f ω‖ ^ 2 *
        (‖c ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I))‖ ^ 2 * ‖Gamma (1 + ((ω / κ : ℝ) : ℂ) * I)‖ ^ 2) := by
  set h := f ⋆[ContinuousLinearMap.mul ℂ ℂ] ker κ c with hh
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcf
  have hki := ker_integrable hκ hc
  have hhc : Continuous h := hcf.continuous_convolution_left _ hf.continuous hki.locallyIntegrable
  have hhi : Integrable h := hfi.integrable_convolution _ hki
  have hF : ∀ w, 𝓕 h w = 𝓕 f w * 𝓕 (ker κ c) w := fun w => Real.fourier_mul_convolution_eq hfi hki w
  have hcF : ∀ {p : ℝ → ℂ}, Integrable p → Continuous (𝓕 p) := fun hp =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hp
  have hfF : Integrable (𝓕 f) := by
    have : 𝓕 f = (𝓕 (hcf.toSchwartzMap hf) : SchwartzMap ℝ ℂ) := by rw [SchwartzMap.fourier_coe]; rfl
    rw [this]; exact SchwartzMap.integrable _
  have hFi : Integrable (𝓕 h) := by
    refine (hfF.norm.mul_const (∫ x, ‖ker κ c x‖)).mono' (hcF hhi).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [hF, norm_mul]
    gcongr
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hP := plancherel_of_integrable hhc hhi hFi
  have e1 : ∫ k in Ioi (0 : ℝ), k * ‖lap κ f c k‖ ^ 2 = κ * ∫ s, ‖h s‖ ^ 2 := by
    rw [integral_expK hκ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hh, conv_eq, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, smul_eq_mul]
    ring
  have e2 : ∫ w, ‖𝓕 h w‖ ^ 2 = 1 / (2 * Real.pi) * ∫ ω, ‖ft f ω‖ ^ 2 * ‖ft (ker κ c) ω‖ ^ 2 := by
    have := Measure.integral_comp_mul_left (fun ω : ℝ => ‖ft f ω‖ ^ 2 * ‖ft (ker κ c) ω‖ ^ 2) (-(2 * Real.pi))
    have hp : |(-(2 * Real.pi))⁻¹| = 1 / (2 * Real.pi) := by
      rw [inv_neg, abs_neg, abs_of_pos (by positivity), one_div]
    rw [hp, smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF, fourier_eq_ft, norm_mul, neg_mul, mul_pow]
  rw [e1, hP, e2]
  simp only [ft_ker hκ hc, norm_mul, mul_pow]
  ring

/-! ## Bounds that do not depend on `c` -/

/-- One integration by parts: `lap f c k = −(1/(ck)) lap f₁ c k` with `f₁ = f′ e^{κu}/κ`. -/
def byParts (κ : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ := deriv f u * ((Real.exp (κ * u) / κ : ℝ) : ℂ)

theorem byParts_smooth {κ : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    ContDiff ℝ ∞ (byParts κ f) ∧ HasCompactSupport (byParts κ f) := by
  refine ⟨?_, hcf.deriv.mul_right⟩
  have h1 : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => ((Real.exp (κ * u) / κ : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (ContDiff.div_const (by fun_prop) κ)
  exact h1.mul h2

theorem lap_byParts {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (c : ℂ) (k : ℝ) :
    c * k * lap κ f c k = -lap κ (byParts κ f) c k := by
  set v : ℝ → ℂ := fun u => cexp (-(c * k * (Real.exp (-(κ * u)) : ℝ))) with hv
  have hexp : ∀ u, HasDerivAt (fun u : ℝ => ((Real.exp (-(κ * u)) : ℝ) : ℂ)) ((-(κ * Real.exp (-(κ * u))) : ℝ) : ℂ) u := by
    intro u
    have := (hasDerivAt_kruskalU κ u).fun_neg
    simp only [kruskalU, neg_neg] at this
    exact this.ofReal_comp
  have hvd : ∀ u, HasDerivAt v (c * k * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * v u)) u := by
    intro u
    have h1 := ((hexp u).const_mul (c * k)).fun_neg.cexp
    refine h1.congr_deriv ?_
    simp only [hv]; push_cast; ring
  have hvc : Continuous v := by simp only [hv]; fun_prop
  have hd : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hP := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := v) (u' := deriv f)
    (v' := fun u => c * k * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * v u))
    (fun u _ => (hf.differentiable (by simp) u).hasDerivAt) (fun u _ => hvd u)
    ((hf.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hcf.mul_right)
    ((hd.continuous.mul hvc).integrable_of_hasCompactSupport hcf.deriv.mul_right)
    ((hf.continuous.mul hvc).integrable_of_hasCompactSupport hcf.mul_right)
  rw [lap, lap, ← integral_const_mul, ← integral_neg]
  have e1 : ∀ u, c * k * (f u * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * cexp (-(c * k * (Real.exp (-(κ * u)) : ℝ))))) =
      f u * (c * k * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * v u)) := fun u => by simp only [hv]; ring
  have e2 : ∀ u, -(byParts κ f u * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * cexp (-(c * k * (Real.exp (-(κ * u)) : ℝ))))) =
      -(deriv f u * v u) := fun u => by
    have hx : ((Real.exp (κ * u) / κ : ℝ) : ℂ) * ((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, show Real.exp (κ * u) / κ * (κ * Real.exp (-(κ * u))) = Real.exp (κ * u) * Real.exp (-(κ * u)) by
        field_simp, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    rw [byParts]; simp only [hv]
    linear_combination (-(deriv f u * cexp (-(c * k * (Real.exp (-(κ * u)) : ℝ))))) * hx
  simp only [e1, e2]
  rw [hP, integral_neg]

/-- The bound on the transform by the integral of `|f| κ e^{−κu}`. -/
def bnd (κ : ℝ) (f : ℝ → ℂ) : ℝ := ∫ u, ‖f u‖ * (κ * Real.exp (-(κ * u)))

theorem bnd_nonneg {κ : ℝ} (hκ : 0 < κ) (f : ℝ → ℂ) : 0 ≤ bnd κ f := integral_nonneg fun u => by positivity

theorem norm_kernel_le {κ : ℝ} (hκ : 0 < κ) {c : ℂ} (hc : 0 ≤ c.re) {k : ℝ} (hk : 0 ≤ k) (z : ℂ) (u : ℝ) :
    ‖z * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * cexp (-(c * k * (Real.exp (-(κ * u)) : ℝ))))‖ ≤
      ‖z‖ * (κ * Real.exp (-(κ * u))) := by
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  have : (-(c * k * (Real.exp (-(κ * u)) : ℝ))).re = -(c.re * k * Real.exp (-(κ * u))) := by
    generalize Real.exp (-(κ * u)) = x
    simp [mul_re]
  rw [this]
  have h1 : Real.exp (-(c.re * k * Real.exp (-(κ * u)))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c.re * k * Real.exp (-(κ * u)) := by positivity
    linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (norm_nonneg _)

theorem bnd_integrable (κ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable (fun u => ‖f u‖ * (κ * Real.exp (-(κ * u)))) :=
  (hf.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hcf.norm.mul_right

theorem norm_lap_le {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f) {c : ℂ}
    (hc : 0 ≤ c.re) {k : ℝ} (hk : 0 ≤ k) : ‖lap κ f c k‖ ≤ bnd κ f :=
  norm_integral_le_of_norm_le (bnd_integrable κ hf hcf) (Eventually.of_forall fun u => norm_kernel_le hκ hc hk _ u)

/-- A bound of `k |lap f c k|²` by an integrable function of `k`, for every `c` with `Re c ≥ 0`, `|c| ≥ 1`. -/
theorem lap_dominated {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    ∃ B : ℝ, ∀ c : ℂ, 0 ≤ c.re → 1 ≤ ‖c‖ → ∀ k : ℝ, 0 < k → k * ‖lap κ f c k‖ ^ 2 ≤ B / (1 + k ^ 2) := by
  obtain ⟨hf1, hcf1⟩ := byParts_smooth (κ := κ) hf hcf
  obtain ⟨hf2, hcf2⟩ := byParts_smooth (κ := κ) hf1 hcf1
  set f1 := byParts κ f
  set f2 := byParts κ f1
  refine ⟨bnd κ f * bnd κ f1 + bnd κ f1 * bnd κ f2, fun c hc hc1 k hk => ?_⟩
  have b0 := norm_lap_le hκ hf.continuous hcf hc hk.le
  have b1 := norm_lap_le hκ hf1.continuous hcf1 hc hk.le
  have b2 := norm_lap_le hκ hf2.continuous hcf2 hc hk.le
  have p1 := congrArg norm (lap_byParts hκ hf hcf c k)
  have p2 := congrArg norm (lap_byParts hκ hf1 hcf1 c k)
  rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hk.le] at p1 p2
  change _ = ‖lap κ f1 c k‖ at p1
  change _ = ‖lap κ f2 c k‖ at p2
  set L0 := ‖lap κ f c k‖ with hL0
  set L1 := ‖lap κ f1 c k‖ with hL1
  set L2 := ‖lap κ f2 c k‖ with hL2
  have n0 : 0 ≤ L0 := norm_nonneg _
  have n1 : 0 ≤ L1 := norm_nonneg _
  have q1 : k * L0 ≤ L1 := by rw [← p1]; nlinarith [mul_nonneg hk.le n0]
  have q2 : k * L1 ≤ L2 := by rw [← p2]; nlinarith [mul_nonneg hk.le n1]
  have m0 := bnd_nonneg hκ f
  have m1 := bnd_nonneg hκ f1
  rw [le_div_iff₀ (by positivity)]
  have t1 : (k * L0) * L0 ≤ bnd κ f1 * bnd κ f := mul_le_mul (q1.trans b1) b0 n0 m1
  have t2 : (k * L0) * (k * (k * L0)) ≤ bnd κ f1 * bnd κ f2 :=
    mul_le_mul (q1.trans b1) (((mul_le_mul_of_nonneg_left q1 hk.le).trans q2).trans b2) (by positivity) m1
  nlinarith

/-! ## The Gamma weight -/

/-- `|Γ(1 + iν)|²`. -/
def gammaSq (ν : ℝ) : ℝ := ‖Gamma (1 + (ν : ℂ) * I)‖ ^ 2

theorem gammaSq_neg (ν : ℝ) : gammaSq (-ν) = gammaSq ν := by
  unfold gammaSq
  rw [show (1 : ℂ) + ((-ν : ℝ) : ℂ) * I = conj (1 + (ν : ℂ) * I) by simp, Gamma_conj, norm_conj]

/-- `|Γ(1 + iν)|² = πν/sinh(πν)` for `ν > 0`, from `RH.HawkingRungs.gamma_planck`. -/
theorem gammaSq_eq {ν : ℝ} (hν : 0 < ν) : gammaSq ν = Real.pi * ν / Real.sinh (Real.pi * ν) := by
  have hz : (ν : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hν.ne') I_ne_zero
  have hs : 0 < Real.sinh (Real.pi * ν) := Real.sinh_pos_iff.2 (by positivity)
  rw [gammaSq, add_comm, Gamma_add_one _ hz, norm_mul, mul_pow, RH.HawkingRungs.gamma_planck hν, norm_mul, norm_I,
    norm_real, Real.norm_of_nonneg hν.le]
  field_simp

/-- `|Γ(1 + iν)|² e^{π|ν|} ≤ 1 + 2π|ν|`. -/
theorem gammaSq_bound (ν : ℝ) : gammaSq ν * Real.exp (Real.pi * |ν|) ≤ 1 + 2 * (Real.pi * |ν|) := by
  have pos : ∀ y : ℝ, 0 < y → gammaSq y * Real.exp (Real.pi * y) ≤ 1 + 2 * (Real.pi * y) := by
    intro y hy
    have hs : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.2 (by positivity)
    rw [gammaSq_eq hy, div_mul_eq_mul_div, div_le_iff₀ hs, Real.sinh_eq]
    set x := Real.pi * y with hx
    have h1 : 1 + 2 * x ≤ Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; linarith [Real.add_one_le_exp (x + x)]
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 : (1 + 2 * x) * Real.exp (-x) ≤ Real.exp x := by
      calc (1 + 2 * x) * Real.exp (-x) ≤ Real.exp x * Real.exp x * Real.exp (-x) := by gcongr
        _ = Real.exp x := by rw [mul_assoc, h2, mul_one]
    nlinarith
  rcases lt_trichotomy ν 0 with h | h | h
  · rw [abs_of_neg h, ← gammaSq_neg]; exact pos _ (by linarith)
  · subst h; simp [gammaSq]
  · rw [abs_of_pos h]; exact pos _ h

theorem gammaSq_nonneg (ν : ℝ) : 0 ≤ gammaSq ν := sq_nonneg _

theorem gammaSq_continuous : Continuous gammaSq := by
  unfold gammaSq
  refine (Continuous.norm ?_).pow 2
  refine continuous_iff_continuousAt.2 fun ν => ?_
  have h : ContinuousAt Gamma (1 + (ν : ℂ) * I) :=
    (differentiableAt_Gamma _ fun m h => by
      have := congrArg re h
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  exact ContinuousAt.comp (f := fun ν : ℝ => 1 + (ν : ℂ) * I) h (by fun_prop)

theorem norm_cpow_sq {c : ℂ} (hc : c ≠ 0) (ν : ℝ) :
    ‖c ^ (-(1 + (ν : ℂ) * I))‖ ^ 2 = (‖c‖ ^ 2)⁻¹ * Real.exp (2 * (arg c * ν)) := by
  rw [norm_cpow_of_ne_zero hc]
  simp only [neg_re, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_self, add_zero,
    neg_im, add_im, one_im, mul_im, mul_one, zero_add, Real.rpow_neg_one]
  rw [mul_neg, Real.exp_neg, div_inv_eq_mul, mul_pow, inv_pow, ← Real.exp_nat_mul]
  norm_num

/-! ## The limit `c → ±i` -/

/-- **The weight of the transform on the boundary**: for `c = σi`, `σ = ±1`,
`∫₀^∞ k |lap f c k|² dk = (κ/2π) ∫ |ft f ω|² |Γ(1 + iω/κ)|² e^{σπω/κ} dω`. -/
theorem lap_weight_boundary {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∫ k in Ioi (0 : ℝ), k * ‖lap κ f (σ * I) k‖ ^ 2 =
      κ / (2 * Real.pi) * ∫ ω, ‖ft f ω‖ ^ 2 * (gammaSq (ω / κ) * Real.exp (σ * (Real.pi * (ω / κ)))) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set c : ℝ → ℂ := fun η => (η : ℂ) + σ * I with hcdef
  have hcre : ∀ η, (c η).re = η := fun η => by simp [hcdef]
  have hcn : ∀ η, 1 ≤ ‖c η‖ := fun η => by
    have : ‖c η‖ ^ 2 = η ^ 2 + 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp [hcdef]; nlinarith
    nlinarith [norm_nonneg (c η), sq_nonneg η]
  have hc0 : ∀ η, c η ≠ 0 := fun η h => by have := hcn η; rw [h, norm_zero] at this; linarith
  have hcc : Continuous c := by simp only [hcdef]; fun_prop
  have hc00 : c 0 = σ * I := by simp [hcdef]
  have hcl : Tendsto c (𝓝[>] 0) (𝓝 (σ * I)) := by
    rw [← hc00]; exact (hcc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hσI : (σ * I : ℂ) ∈ slitPlane := Or.inr (by rcases hσ with rfl | rfl <;> simp)
  -- left side
  have L : Tendsto (fun η => ∫ k in Ioi (0 : ℝ), k * ‖lap κ f (c η) k‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ k in Ioi (0 : ℝ), k * ‖lap κ f (σ * I) k‖ ^ 2)) := by
    have hlapc : ∀ k : ℝ, 0 < k → Tendsto (fun η => lap κ f (c η) k) (𝓝[>] 0) (𝓝 (lap κ f (σ * I) k)) := by
      intro k hk
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (bnd_integrable κ hf.continuous hcf) ?_
      · refine Eventually.of_forall fun η => Continuous.aestronglyMeasurable ?_
        exact hf.continuous.mul (by fun_prop)
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact Eventually.of_forall fun u => norm_kernel_le hκ (by rw [hcre]; exact le_of_lt hη) hk.le _ u
      · refine Eventually.of_forall fun u => ?_
        have : Continuous (fun z : ℂ => f u * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) *
          cexp (-(z * k * (Real.exp (-(κ * u)) : ℝ))))) := by fun_prop
        exact (this.tendsto _).comp hcl
    obtain ⟨B, hB⟩ := lap_dominated hκ hf hcf
    refine tendsto_integral_filter_of_dominated_convergence (fun k => B / (1 + k ^ 2)) ?_ ?_
      (integrable_inv_one_add_sq' B).integrableOn ?_
    · refine Eventually.of_forall fun η => ?_
      have hj : Continuous (fun p : ℝ × ℝ => f p.2 * (((κ * Real.exp (-(κ * p.2)) : ℝ) : ℂ) *
          cexp (-(c η * p.1 * (Real.exp (-(κ * p.2)) : ℝ))))) :=
        (hf.continuous.comp continuous_snd).mul (by fun_prop)
      have hm : StronglyMeasurable (lap κ f (c η)) := hj.stronglyMeasurable.integral_prod_right'
      exact (measurable_id.mul (hm.norm.measurable.pow_const 2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with k hk
      have hk' : (0 : ℝ) < k := hk
      rw [Real.norm_of_nonneg (by positivity)]
      exact hB _ (by rw [hcre]; exact le_of_lt hη) (hcn η) k hk'
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with k hk
      exact ((hlapc k hk).norm.pow 2).const_mul k
  -- right side
  have harg : ∀ η : ℝ, 0 ≤ η → ∀ ν : ℝ, 2 * (arg (c η) * ν) ≤ Real.pi * |ν| := by
    intro η hη ν
    have h1 : |arg (c η)| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 (by rw [hcre]; exact hη)
    have h2 : arg (c η) * ν ≤ |arg (c η)| * |ν| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg ν]
  have R : Tendsto (fun η => ∫ ω, ‖ft f ω‖ ^ 2 *
        (‖c η ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I))‖ ^ 2 * ‖Gamma (1 + ((ω / κ : ℝ) : ℂ) * I)‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ ω, ‖ft f ω‖ ^ 2 * (gammaSq (ω / κ) * Real.exp (σ * (Real.pi * (ω / κ)))))) := by
    have hw : Integrable (fun ω => ‖ft f ω‖ ^ 2 * (1 + 2 * (Real.pi * |ω / κ|))) := by
      refine integrable_weight hf hcf (by fun_prop) (A := 1 + 2 * Real.pi / κ) fun ω => ?_
      rw [abs_of_nonneg (by positivity), abs_div, abs_of_pos hκ]
      have e : (1 + 2 * Real.pi / κ) * (1 + |ω|) = 1 + 2 * (Real.pi * (|ω| / κ)) + (|ω| + 2 * Real.pi / κ) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ |ω| + 2 * Real.pi / κ := by positivity
      linarith
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hw ?_
    · refine Eventually.of_forall fun η => Continuous.aestronglyMeasurable ?_
      have h1 := (ft_decay hf hcf).1
      have h2 : Continuous (fun ω : ℝ => gammaSq (ω / κ)) := gammaSq_continuous.comp (by fun_prop)
      have h3 : Continuous (fun ω : ℝ => ‖c η ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I))‖ ^ 2) := by
        simp only [norm_cpow_sq (hc0 η)]; fun_prop
      exact (h1.norm.pow 2).mul (h3.mul h2)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans ?_ (gammaSq_bound (ω / κ))
      rw [norm_cpow_sq (hc0 η), mul_comm]
      change gammaSq (ω / κ) * _ ≤ _
      refine mul_le_mul_of_nonneg_left ?_ (gammaSq_nonneg _)
      have h1 : (‖c η‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hcn η))
      calc _ ≤ 1 * Real.exp (2 * (arg (c η) * (ω / κ))) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.2 (harg η (le_of_lt hη) _)
    · refine Eventually.of_forall fun ω => ?_
      have h1 : Tendsto (fun η => c η ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I))) (𝓝[>] 0)
          (𝓝 ((σ * I : ℂ) ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I)))) :=
        ((continuousAt_id.cpow continuousAt_const hσI).tendsto).comp hcl
      have h2 := ((h1.norm.pow 2).mul_const (gammaSq (ω / κ))).const_mul (‖ft f ω‖ ^ 2)
      have h3 : ‖(σ * I : ℂ) ^ (-(1 + ((ω / κ : ℝ) : ℂ) * I))‖ ^ 2 = Real.exp (σ * (Real.pi * (ω / κ))) := by
        rw [norm_cpow_sq (slitPlane_ne_zero hσI)]
        rcases hσ with rfl | rfl
        · simp [arg_I]; ring
        · simp [arg_neg_I]; ring
      rw [h3, mul_comm (Real.exp _)] at h2
      exact h2
  refine tendsto_nhds_unique L ((R.const_mul (κ / (2 * Real.pi))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [lap_weight hκ hf hcf (by rw [hcre]; exact hη)]

/-- The density of the positive (`σ = 1`) and negative (`σ = −1`) Kruskal frequencies at the frequency `ω`. -/
def density (κ σ ω : ℝ) : ℝ := κ / (2 * Real.pi ^ 2) * (gammaSq (ω / κ) * Real.exp (σ * (Real.pi * (ω / κ))))

/-- **The Bogoliubov transformation of a packet**: the weights of the positive and negative Kruskal frequencies of `f` are the
integrals of `|ft f ω|²` against the densities `(κ/2π²) |Γ(1 + iω/κ)|² e^{±πω/κ}`. -/
theorem posPart_toU {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    posPart (toU κ f) = ∫ ω, ‖ft f ω‖ ^ 2 * density κ 1 ω := by
  have h := lap_weight_boundary hκ hf hcf (Or.inl rfl)
  simp only [ofReal_one, one_mul] at h
  simp only [posPart, (ft_toU hκ f _).1, h, density, one_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; field_simp

theorem negPart_toU {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    negPart (toU κ f) = ∫ ω, ‖ft f ω‖ ^ 2 * density κ (-1) ω := by
  have h := lap_weight_boundary hκ hf hcf (Or.inr rfl)
  simp only [ofReal_neg, ofReal_one, neg_mul, one_mul] at h
  simp only [negPart, (ft_toU hκ f _).2, h, density, neg_mul, one_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; field_simp

/-- **`|α|² = e^{2πω/κ} |β|²` at each frequency.** -/
theorem density_ratio (κ ω : ℝ) : density κ 1 ω = Real.exp (2 * Real.pi * (ω / κ)) * density κ (-1) ω := by
  unfold density
  rw [show (1 : ℝ) * (Real.pi * (ω / κ)) = 2 * Real.pi * (ω / κ) + -1 * (Real.pi * (ω / κ)) by ring, Real.exp_add]
  ring

end RH.GravityLaw.Bogoliubov
