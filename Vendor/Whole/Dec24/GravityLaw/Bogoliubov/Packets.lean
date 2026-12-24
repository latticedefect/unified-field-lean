import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Gamma

/-!
# Wave packets: the two signs of frequency and the Klein–Gordon form

For a function `g` of a null coordinate (an outgoing solution `φ(t, x) = g(t − x)`): its frequency amplitudes
`ft g k = ∫ g(U) e^{ikU} dU`, the weights `posPart g` and `negPart g` of its positive and negative frequencies, and the
Klein–Gordon form `kgForm g h = i ∫ (ḡ h' − ḡ' h)`.

* `kg_slice`: the Klein–Gordon form of an outgoing solution on a slice of constant time is this form, at every time.
* `kg_split`: `kgForm g g = posPart g − negPart g`.
* `kg_conserved`: the form does not change under `u ↦ U = −e^{−κu}`.
* `bogoliubov_normalisation`: hence `posPart − negPart` in the Kruskal frequencies is the form in the frequencies of `u`.

On the proof path: the relation `|α|² − |β|² = 1` that `RH.HawkingRungs.planck_of_bogoliubov` takes as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Complex MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff ComplexConjugate

/-- The amplitude of `e^{−ikU}` in `g`: `∫ g(U) e^{ikU} dU`. -/
def ft (g : ℝ → ℂ) (k : ℝ) : ℂ := ∫ U, g U * cexp (I * k * U)

/-- The weight of the positive frequencies of `g`: `(1/π) ∫₀^∞ k |ft g k|² dk`; this is `|α|²` of the packet. -/
def posPart (g : ℝ → ℂ) : ℝ := (1 / Real.pi) * ∫ k in Ioi (0 : ℝ), k * ‖ft g k‖ ^ 2

/-- The weight of the negative frequencies of `g`: `(1/π) ∫₀^∞ k |ft g (−k)|² dk`; this is `|β|²` of the packet. -/
def negPart (g : ℝ → ℂ) : ℝ := (1 / Real.pi) * ∫ k in Ioi (0 : ℝ), k * ‖ft g (-k)‖ ^ 2

/-- The Klein–Gordon form on functions of a null coordinate: `i ∫ (ḡ h' − ḡ' h) dU`. -/
def kgForm (g h : ℝ → ℂ) : ℂ := I * ∫ U, (conj (g U) * deriv h U - conj (deriv g U) * h U)

/-- The amplitude is Mathlib's Fourier transform at `−k/2π`. -/
theorem ft_eq_fourier (g : ℝ → ℂ) (k : ℝ) : ft g k = 𝓕 g (-(k / (2 * Real.pi))) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ft]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem fourier_eq_ft (g : ℝ → ℂ) (w : ℝ) : 𝓕 g w = ft g (-(2 * Real.pi * w)) := by
  rw [ft_eq_fourier]; congr 1; field_simp

/-- The amplitudes of a smooth compactly supported function are continuous and `O(1/(1 + k²)²)`. -/
theorem ft_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (ft g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖ft g k‖ ≤ C / (1 + k ^ 2) := by
  set G := hc.toSchwartzMap hg with hG
  have hGe : ∀ w, 𝓕 g w = (𝓕 G : SchwartzMap ℝ ℂ) w := fun w => by
    rw [SchwartzMap.fourier_coe]; rfl
  have hcont : Continuous (ft g) := by
    have : ft g = fun k => (𝓕 G : SchwartzMap ℝ ℂ) (-(k / (2 * Real.pi))) := by
      funext k; rw [ft_eq_fourier, hGe]
    rw [this]
    exact (𝓕 G : SchwartzMap ℝ ℂ).continuous.comp (by fun_prop)
  refine ⟨hcont, ?_⟩
  obtain ⟨C0, hC0, h0⟩ := (𝓕 G : SchwartzMap ℝ ℂ).decay 0 0
  obtain ⟨C2, hC2, h2⟩ := (𝓕 G : SchwartzMap ℝ ℂ).decay 2 0
  refine ⟨C0 + C2 * (2 * Real.pi) ^ 2, by positivity, fun k => ?_⟩
  rw [ft_eq_fourier, hGe, le_div_iff₀ (by positivity)]
  have a0 := h0 (-(k / (2 * Real.pi)))
  have a2 := h2 (-(k / (2 * Real.pi)))
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_neg, Real.norm_eq_abs, sq_abs, div_pow] at a0 a2
  have : k ^ 2 * ‖(𝓕 G : SchwartzMap ℝ ℂ) (-(k / (2 * Real.pi)))‖ ≤ C2 * (2 * Real.pi) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at a2; exact a2
  nlinarith

theorem integrable_inv_one_add_sq' (C : ℝ) : Integrable (fun k : ℝ => C / (1 + k ^ 2)) := by
  simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C

/-- A continuous weight of at most linear growth is integrable against `|ft g|²`. -/
theorem integrable_weight {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {h : ℝ → ℝ} (hh : Continuous h)
    {A : ℝ} (hA : ∀ k, |h k| ≤ A * (1 + |k|)) : Integrable (fun k => ‖ft g k‖ ^ 2 * h k) := by
  obtain ⟨hcont, C, hC, hb⟩ := ft_decay hg hc
  have hA0 : 0 ≤ A := by have := (abs_nonneg _).trans (hA 0); simpa using this
  refine (integrable_inv_one_add_sq' (C ^ 2 * (2 * A))).mono' (by fun_prop) (Eventually.of_forall fun k => ?_)
  rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
  have h1 : ‖ft g k‖ ^ 2 ≤ (C / (1 + k ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb k) 2
  have h2 : 1 + |k| ≤ 2 * (1 + k ^ 2) := by nlinarith [sq_abs k, sq_nonneg (|k| - 1), abs_nonneg k]
  calc ‖ft g k‖ ^ 2 * |h k| ≤ (C / (1 + k ^ 2)) ^ 2 * (A * (2 * (1 + k ^ 2))) :=
        mul_le_mul h1 ((hA k).trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ = C ^ 2 * (2 * A) / (1 + k ^ 2) := by field_simp

/-- **The Klein–Gordon form in frequencies**: `kgForm g g = (1/π) ∫ k |ft g k|² dk`. -/
theorem kg_spectral {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    kgForm g g = (((1 / Real.pi) * ∫ k, ‖ft g k‖ ^ 2 * k : ℝ) : ℂ) := by
  have hdc : HasCompactSupport (deriv g) := hc.deriv
  have hd : ContDiff ℝ ∞ (deriv g) := hg.deriv'
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hdi : Integrable (deriv g) := hd.continuous.integrable_of_hasCompactSupport hdc
  set z : ℂ := ∫ U, conj (g U) * deriv g U with hz
  have i1 : Integrable (fun U => conj (g U) * deriv g U) :=
    ((continuous_conj.comp hg.continuous).mul hd.continuous).integrable_of_hasCompactSupport hdc.mul_left
  have i2 : Integrable (fun U => conj (deriv g U) * g U) :=
    ((continuous_conj.comp hd.continuous).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have e1 : kgForm g g = I * (z - conj z) := by
    rw [kgForm, integral_sub i1 i2, hz, ← integral_conj]
    congr 3
    funext U; simp [mul_comm]
  -- Plancherel
  have hP := SchwartzMap.integral_inner_fourier_fourier (hc.toSchwartzMap hg) (hdc.toSchwartzMap hd)
  have e2 : z = ∫ w : ℝ, ((‖𝓕 g w‖ ^ 2 * (2 * Real.pi * w) : ℝ) : ℂ) * I := by
    have r1 : z = ∫ x, inner ℂ (hc.toSchwartzMap hg x) (hdc.toSchwartzMap hd x) := by
      rw [hz]; refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp [mul_comm]
    rw [r1, ← hP]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have a1 : (𝓕 (hc.toSchwartzMap hg) : SchwartzMap ℝ ℂ) w = 𝓕 g w := by rw [SchwartzMap.fourier_coe]; rfl
    have a2 : (𝓕 (hdc.toSchwartzMap hd) : SchwartzMap ℝ ℂ) w = 𝓕 (deriv g) w := by rw [SchwartzMap.fourier_coe]; rfl
    simp only [a1, a2, Real.fourier_deriv hgi hgd hdi, smul_eq_mul, RCLike.inner_apply]
    have hn : 𝓕 g w * conj (𝓕 g w) = ((‖𝓕 g w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
    push_cast at hn ⊢
    linear_combination (2 * Real.pi * w * I : ℂ) * hn
  have e3 : z = ((∫ w : ℝ, ‖𝓕 g w‖ ^ 2 * (2 * Real.pi * w) : ℝ) : ℂ) * I := by
    rw [e2, integral_mul_const, integral_complex_ofReal]
  have e4 : ∫ w : ℝ, ‖𝓕 g w‖ ^ 2 * (2 * Real.pi * w) = -(1 / (2 * Real.pi)) * ∫ k, ‖ft g k‖ ^ 2 * k := by
    have := Measure.integral_comp_mul_left (fun k : ℝ => ‖ft g k‖ ^ 2 * k) (-(2 * Real.pi))
    have hp : |(-(2 * Real.pi))⁻¹| = 1 / (2 * Real.pi) := by
      rw [inv_neg, abs_neg, abs_of_pos (by positivity), one_div]
    rw [hp, smul_eq_mul] at this
    rw [neg_mul, ← this, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [fourier_eq_ft]
    rw [show -(2 * Real.pi * w) = -(2 * Real.pi) * w by ring]; ring
  rw [e1, e3, e4]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [map_mul, conj_ofReal, conj_I]
  push_cast
  field_simp
  linear_combination (-2 * (∫ k, ‖ft g k‖ ^ 2 * k : ℝ) : ℂ) * I_sq

theorem abs_le_linear (k : ℝ) : |k| ≤ 1 * (1 + |k|) := by linarith

/-- **`|α|² − |β|²` is the Klein–Gordon form**: `kgForm g g = posPart g − negPart g`. -/
theorem kg_split {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    kgForm g g = ((posPart g - negPart g : ℝ) : ℂ) := by
  rw [kg_spectral hg hc]
  congr 1
  have hi := integrable_weight hg hc continuous_id (fun k => abs_le_linear k)
  simp only [id] at hi
  rw [← integral_add_compl measurableSet_Ioi hi (s := Ioi (0 : ℝ)), compl_Ioi, posPart, negPart, ← mul_sub]
  congr 1
  have h := integral_comp_neg_Ioi (0 : ℝ) (fun k : ℝ => ‖ft g k‖ ^ 2 * k)
  rw [neg_zero] at h
  rw [← h, sub_eq_add_neg, ← integral_neg]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun k => ?_); simp only; ring
  · refine integral_congr_ae (Eventually.of_forall fun k => ?_); simp only; ring

/-- **The form is the Klein–Gordon product of the solutions**: for outgoing solutions `φ(t, x) = g(t − x)`, `χ(t, x) = h(t − x)`,
`i ∫ (φ̄ ∂_tχ − ∂_tφ̄ χ) dx` on the slice of any time `t` is `kgForm g h`. -/
theorem kg_slice (g h : ℝ → ℂ) (t : ℝ) :
    I * ∫ x : ℝ, (conj (g (t - x)) * deriv (fun s => h (s - x)) t - conj (deriv (fun s => g (s - x)) t) * h (t - x)) =
      kgForm g h := by
  rw [kgForm]
  congr 1
  simp only [deriv_comp_sub_const]
  exact integral_sub_left_eq_self (fun U => conj (g U) * deriv h U - conj (deriv g U) * h U) volume t

/-! ## The change to the Kruskal coordinate -/

/-- The packet `f(u)` as a function of `U = −e^{−κu}` on the whole line: `f(−log(−U)/κ)` for `U < 0`, zero for `U ≥ 0`. -/
def toU (κ : ℝ) (f : ℝ → ℂ) (U : ℝ) : ℂ := if U < 0 then f (-(Real.log (-U) / κ)) else 0

theorem kruskalU_neg (κ u : ℝ) : kruskalU κ u < 0 := neg_neg_of_pos (Real.exp_pos _)

theorem toU_kruskal {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℂ) (u : ℝ) : toU κ f (kruskalU κ u) = f u := by
  rw [toU, if_pos (kruskalU_neg κ u)]
  congr 1
  rw [kruskalU, neg_neg, Real.log_exp]; field_simp

theorem hasDerivAt_kruskalU (κ u : ℝ) : HasDerivAt (kruskalU κ) (κ * Real.exp (-(κ * u))) u := by
  have h : HasDerivAt (fun u : ℝ => -(κ * u)) (-κ) u := by
    simpa only [id, mul_one] using ((hasDerivAt_id u).const_mul κ).fun_neg
  have := h.exp.fun_neg
  refine this.congr_deriv (by ring)

theorem kruskalU_inj {κ : ℝ} (hκ : κ ≠ 0) : Function.Injective (kruskalU κ) := fun a b h => by
  have : -(κ * a) = -(κ * b) := Real.exp_injective (neg_injective h)
  exact mul_left_cancel₀ hκ (neg_injective this)

theorem range_kruskalU {κ : ℝ} (hκ : κ ≠ 0) : kruskalU κ '' univ = Iio 0 := by
  ext U
  simp only [image_univ, mem_range, mem_Iio]
  constructor
  · rintro ⟨u, rfl⟩; exact kruskalU_neg κ u
  · intro h
    refine ⟨-(Real.log (-U) / κ), ?_⟩
    rw [kruskalU, show -(κ * -(Real.log (-U) / κ)) = Real.log (-U) by field_simp, Real.exp_log (by linarith), neg_neg]

/-- Integrals over `U < 0` in the coordinate `u`. -/
theorem integral_kruskal {κ : ℝ} (hκ : 0 < κ) (F : ℝ → ℂ) :
    ∫ U in Iio (0 : ℝ), F U = ∫ u, ((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * F (kruskalU κ u) := by
  rw [← range_kruskalU hκ.ne', integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hasDerivAt_kruskalU κ u).hasDerivWithinAt) (kruskalU_inj hκ.ne').injOn, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [abs_of_pos (by positivity), real_smul]

/-- A smooth compactly supported packet in `u` is smooth and compactly supported in `U`. -/
theorem toU_smooth {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (toU κ f) ∧ HasCompactSupport (toU κ f) := by
  have hcont : Continuous (kruskalU κ) := by unfold kruskalU; fun_prop
  have hK : IsCompact (kruskalU κ '' tsupport f) := hc.isCompact.image hcont
  have hout : ∀ U, U ∉ kruskalU κ '' tsupport f → toU κ f U = 0 := by
    intro U hU
    by_cases h : U < 0
    · have : U ∈ kruskalU κ '' univ := by rw [range_kruskalU hκ.ne']; exact h
      obtain ⟨u, -, rfl⟩ := this
      rw [toU_kruskal hκ.ne']
      exact image_eq_zero_of_notMem_tsupport fun h' => hU ⟨u, h', rfl⟩
    · rw [toU, if_neg h]
  refine ⟨contDiff_iff_contDiffAt.2 fun U => ?_, HasCompactSupport.intro hK hout⟩
  by_cases h : U < 0
  · have hs : ContDiffAt ℝ ∞ (fun U : ℝ => f (-(Real.log (-U) / κ))) U := by
      refine hf.contDiffAt.comp U ?_
      exact ((contDiffAt_id.neg.log (by simp; linarith)).div_const κ).neg
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h] with V hV
    exact if_pos hV
  · have hU : U ∉ kruskalU κ '' tsupport f := by rintro ⟨u, -, rfl⟩; exact h (kruskalU_neg κ u)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hU] with V hV
    exact hout V hV

/-- **The Klein–Gordon form is conserved**: it does not depend on the null coordinate, `u` or `U = −e^{−κu}`. -/
theorem kg_conserved {κ : ℝ} (hκ : 0 < κ) {f h : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hcf : HasCompactSupport f) (hch : HasCompactSupport h) : kgForm (toU κ f) (toU κ h) = kgForm f h := by
  have hder : ∀ {p : ℝ → ℂ}, ContDiff ℝ ∞ p → HasCompactSupport p → ∀ u,
      ((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * deriv (toU κ p) (kruskalU κ u) = deriv p u := by
    intro p hp hcp u
    have h1 : HasDerivAt (toU κ p) (deriv (toU κ p) (kruskalU κ u)) (kruskalU κ u) :=
      ((toU_smooth hκ hp hcp).1.differentiable (by simp) _).hasDerivAt
    have h2 := h1.scomp u (hasDerivAt_kruskalU κ u)
    have h3 : toU κ p ∘ kruskalU κ = p := funext fun u => toU_kruskal hκ.ne' p u
    rw [h3, real_smul] at h2
    exact h2.deriv.symm
  unfold kgForm
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iio (0 : ℝ)), integral_kruskal hκ]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [← hder hf hcf u, ← hder hh hch u, toU_kruskal hκ.ne', toU_kruskal hκ.ne', map_mul, conj_ofReal]
    ring
  · intro U hU
    have : ¬ U < 0 := hU
    simp [toU, this]

/-- **The normalisation of the change of modes**, `|α|² − |β|² = 1`, derived: for a packet `f(u)` the weights of the positive and
negative Kruskal frequencies differ by the weights of the positive and negative frequencies of `u`, both being the
Klein–Gordon form of the one solution. -/
theorem bogoliubov_normalisation {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    posPart (toU κ f) - negPart (toU κ f) = posPart f - negPart f := by
  obtain ⟨h1, h2⟩ := toU_smooth hκ hf hc
  have := (kg_split h1 h2).symm.trans ((kg_conserved hκ hf hf hc hc).trans (kg_split hf hc))
  exact_mod_cast this

end RH.GravityLaw.Bogoliubov
