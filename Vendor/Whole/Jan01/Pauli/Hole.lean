import Vendor.Whole.Dec24.GravityLaw.Bogoliubov
import Vendor.Whole.Jan01.Pauli.Warm

/-!
# Hawking's radiation of massless spin one half, from the metric

**In plain words.** `RH.GravityLaw.Bogoliubov` derives Hawking's radiation for quanta that may share a state. Here it is derived for quanta of spin one half, without mass and without charge, which exclude each other. Two things change. A spinor does not keep its value when the ray is renamed: it takes the square root of the change of scale, so that what is kept is the total `∫ |ψ|²` and not the Klein–Gordon form. And empty space is the filled sea (`RH.Pauli.electron_is_anti`): what a far observer finds of a packet is the share of its negative frequencies, one quantum for each state at most.
The share is `1/(e^{2πω/κ} + 1)`: Fermi's law, at the same temperature `κ/2π`.

* `spinorU κ f`: the packet `f(u)` in the coordinate `U = −e^{−κu}` of the horizon, as a spinor: `f(u)/√(κ|U|)`. **`spinor_mass`**: `∫ |ψ|²` is kept.
* `below g`: the share of the negative frequencies, `(1/2π) ∫₀^∞ |ĝ(−k)|² dk`. **`below_spinorU`**: for every packet, with no limit, it is the average of Fermi's law over the packet's frequencies.
* `spinHalfNumber κ f`: that share over the total. **`spin_half_le_one`**: never more than one. `spin_half_number`: the limit of a sharp packet.
* **`hole_spin_half`**: for the hole of Kerr, with `Ω` and `κ` read off the metric, and for every frequency, those with `ω < mΩ` too.

* **`hole_is_shy`**: so the hole is, for them, the warm world of quanta that exclude each other (`Warm.lean`). `more_than_half`: for `ω < mΩ` the number is over one half.

**What it teaches.** One calculation, two laws: the same transform gives `−1` with the form of a field that shares and `+1` with the total of one that excludes. A turning hole amplifies light with `ω < mΩ` (superradiance) and does not amplify these: there the number is between one half and one.

**What it is not.** Not the electron, which has a mass and a charge: neither is here. They are in `Electron.lean`, where the mass drops out at the horizon (`electron_at_horizon`). The wave near the horizon is a function of one null coordinate, as for the scalar wave there; how the spinor of the whole metric comes down to this is not here (the separated equation is `RH.DiracTwistor`), nor the part that scatters back. That the number found is the share of the negative frequencies in the filled sea is the definition of `spinHalfNumber`, and not derived from a field operator.

`RH.HawkingRungs.fermi_of_bogoliubov` takes the two relations as hypotheses; here they are theorems.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Complex MeasureTheory Set Filter Topology FourierTransform RH.GravityLaw.Bogoliubov
open RH.RadiationEntropy (fermi)
open RH.KerrComplexTime (rp kp omp)
open RH.GravityLaw (Coord)
open scoped ComplexConjugate Convolution

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {κ : ℝ} {f : ℝ → ℂ}

/-- The factor `1/√(dU/du)`, in the coordinate `u`. -/
def half (κ : ℝ) (u : ℝ) : ℝ := (√κ)⁻¹ * Real.exp (κ * u / 2)

/-- **The packet as a spinor in the coordinate `U`** of the horizon. -/
def spinorU (κ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := toU κ fun u => f u * (half κ u : ℂ)

theorem half_sq (hκ : 0 < κ) (u : ℝ) : κ * Real.exp (-(κ * u)) * half κ u ^ 2 = 1 := by
  rw [half, mul_pow, inv_pow, Real.sq_sqrt hκ.le, ← Real.exp_nat_mul]
  have : Real.exp (-(κ * u)) * Real.exp (((2 : ℕ) : ℝ) * (κ * u / 2)) = 1 := by rw [← Real.exp_add, show -(κ * u) + ((2 : ℕ) : ℝ) * (κ * u / 2) = 0 by push_cast; ring, Real.exp_zero]
  calc _ = κ * κ⁻¹ * (Real.exp (-(κ * u)) * Real.exp (((2 : ℕ) : ℝ) * (κ * u / 2))) := by ring
    _ = 1 := by rw [this, mul_inv_cancel₀ hκ.ne', one_mul]

theorem half_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ContDiff ℝ ∞ (fun u => f u * (half κ u : ℂ)) ∧ HasCompactSupport (fun u => f u * (half κ u : ℂ)) := by
  have h : ContDiff ℝ ∞ (half κ) := by unfold half; fun_prop
  exact ⟨hf.mul (ofRealCLM.contDiff.comp h), hc.mul_right⟩

/-- **The total is kept**: `∫ |ψ|² dU = ∫ |f|² du`. -/
theorem spinor_mass (hκ : 0 < κ) (f : ℝ → ℂ) : ∫ U, ‖spinorU κ f U‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 := by
  have h := integral_kruskal hκ fun U => ((‖spinorU κ f U‖ ^ 2 : ℝ) : ℂ)
  have e1 : ∫ U in Iio (0 : ℝ), ((‖spinorU κ f U‖ ^ 2 : ℝ) : ℂ) = ((∫ U, ‖spinorU κ f U‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro U hU
    have : ¬ U < 0 := hU
    simp [spinorU, toU, this]
  have e2 : ∀ u, ((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * ((‖spinorU κ f (kruskalU κ u)‖ ^ 2 : ℝ) : ℂ) = ((‖f u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [spinorU, toU_kruskal hκ.ne', norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, ← ofReal_mul]
    congr 1
    linear_combination ‖f u‖ ^ 2 * half_sq hκ u
  rw [e1] at h
  simp only [e2] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-! ## The transform -/

/-- The kernel of the transform of a spinor in the variable `log k`. -/
def kerH (κ : ℝ) (c : ℂ) (x : ℝ) : ℂ := ((√κ * Real.exp (κ * x / 2) : ℝ) : ℂ) * cexp (-(c * (Real.exp (κ * x) : ℝ)))

theorem kerH_eq (hκ : 0 < κ) (c : ℂ) (w x : ℝ) : ((κ * Real.exp (κ * x) : ℝ) : ℂ) * (((Real.exp (κ * x) : ℝ) : ℂ) ^ ((1 / 2 + ((w / κ : ℝ) : ℂ) * I) - 1) * cexp (-(c * (Real.exp (κ * x) : ℝ)))) =
    (√κ : ℂ) * (kerH κ c x * cexp (I * w * x)) := by
  have h1 : ((Real.exp (κ * x) : ℝ) : ℂ) ^ ((1 / 2 + ((w / κ : ℝ) : ℂ) * I) - 1) = ((Real.exp (-(κ * x / 2)) : ℝ) : ℂ) * cexp (I * w * x) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_exp, ← Complex.exp_add]
    congr 1
    have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    push_cast; field_simp; ring
  have h2 : Real.exp (κ * x) * Real.exp (-(κ * x / 2)) = Real.exp (κ * x / 2) := by rw [← Real.exp_add]; ring_nf
  have h3 : √κ * √κ = κ := Real.mul_self_sqrt hκ.le
  have h2' : ((Real.exp (κ * x) : ℝ) : ℂ) * ((Real.exp (-(κ * x / 2)) : ℝ) : ℂ) = ((Real.exp (κ * x / 2) : ℝ) : ℂ) := by exact_mod_cast h2
  have h3' : (√κ : ℂ) * (√κ : ℂ) = (κ : ℂ) := by exact_mod_cast h3
  rw [h1, kerH, ofReal_mul, ofReal_mul]
  calc _ = (κ : ℂ) * (((Real.exp (κ * x) : ℝ) : ℂ) * ((Real.exp (-(κ * x / 2)) : ℝ) : ℂ)) * cexp (I * w * x) * cexp (-(c * (Real.exp (κ * x) : ℝ))) := by ring
    _ = _ := by rw [h2', ← h3']; ring

theorem kerH_continuous (κ : ℝ) (c : ℂ) : Continuous (kerH κ c) := by unfold kerH; fun_prop

theorem kerH_integrable (hκ : 0 < κ) {c : ℂ} (hc : 0 < c.re) : Integrable (kerH κ c) := by
  have h := integrable_expK hκ (integrableOn_cpow_cexp (a := 1 / 2 + ((0 / κ : ℝ) : ℂ) * I) (by norm_num) hc)
  have s0 : (√κ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hκ).ne'
  refine (h.const_mul (√κ : ℂ)⁻¹).congr (Eventually.of_forall fun x => ?_)
  simp only [real_smul]
  have := kerH_eq hκ c 0 x
  rw [this, inv_mul_cancel_left₀ s0]; simp

/-- Its Fourier transform is `κ^{−1/2} c^{−(1/2 + iω/κ)} Γ(1/2 + iω/κ)`. -/
theorem ft_kerH (hκ : 0 < κ) {c : ℂ} (hc : 0 < c.re) (w : ℝ) :
    (√κ : ℂ) * ft (kerH κ c) w = c ^ (-(1 / 2 + ((w / κ : ℝ) : ℂ) * I)) * Gamma (1 / 2 + ((w / κ : ℝ) : ℂ) * I) := by
  rw [← gammaLaplace (by norm_num) hc, integral_expK hκ, ft, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_smul]
  exact (kerH_eq hκ c w x).symm

theorem conv_half (hκ : 0 < κ) (f : ℝ → ℂ) (c : ℂ) (s : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ] kerH κ c) s = ((Real.exp (κ * s / 2) : ℝ) : ℂ) * lap κ (fun u => f u * (half κ u : ℂ)) c (Real.exp (κ * s)) := by
  rw [convolution, lap, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ContinuousLinearMap.mul_apply', kerH]
  have e1 : Real.exp (κ * (s - u)) = Real.exp (κ * s) * Real.exp (-(κ * u)) := by rw [← Real.exp_add]; ring_nf
  have e2 : √κ * Real.exp (κ * (s - u) / 2) = Real.exp (κ * s / 2) * (half κ u * (κ * Real.exp (-(κ * u)))) := by
    have a : Real.exp (κ * (s - u) / 2) = Real.exp (κ * s / 2) * (Real.exp (κ * u / 2) * Real.exp (-(κ * u))) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have b : (√κ)⁻¹ * κ = √κ := by nth_rewrite 2 [← Real.mul_self_sqrt hκ.le]; have := (Real.sqrt_pos.2 hκ).ne'; field_simp
    rw [a, half]; linear_combination (-(Real.exp (κ * s / 2) * (Real.exp (κ * u / 2) * Real.exp (-(κ * u))))) * b
  rw [e2, e1]
  push_cast
  ring_nf

/-- **The weight of the transform for `Re c > 0`.** -/
theorem half_weight (hκ : 0 < κ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) {c : ℂ} (hc : 0 < c.re) :
    ∫ k in Ioi (0 : ℝ), ‖lap κ (fun u => f u * (half κ u : ℂ)) c k‖ ^ 2 =
      1 / (2 * Real.pi) * ∫ w, ‖ft f w‖ ^ 2 * (‖c ^ (-(1 / 2 + ((w / κ : ℝ) : ℂ) * I))‖ ^ 2 * ‖Gamma (1 / 2 + ((w / κ : ℝ) : ℂ) * I)‖ ^ 2) := by
  set h := f ⋆[ContinuousLinearMap.mul ℂ ℂ] kerH κ c with hh
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcf
  have hki := kerH_integrable hκ hc
  have hhc : Continuous h := hcf.continuous_convolution_left _ hf.continuous hki.locallyIntegrable
  have hhi : Integrable h := hfi.integrable_convolution _ hki
  have hF : ∀ w, 𝓕 h w = 𝓕 f w * 𝓕 (kerH κ c) w := fun w => Real.fourier_mul_convolution_eq hfi hki w
  have hcF : ∀ {p : ℝ → ℂ}, Integrable p → Continuous (𝓕 p) := fun hp =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hp
  have hfF : Integrable (𝓕 f) := by
    have : 𝓕 f = (𝓕 (hcf.toSchwartzMap hf) : SchwartzMap ℝ ℂ) := by rw [SchwartzMap.fourier_coe]; rfl
    rw [this]; exact SchwartzMap.integrable _
  have hFi : Integrable (𝓕 h) := by
    refine (hfF.norm.mul_const (∫ x, ‖kerH κ c x‖)).mono' (hcF hhi).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [hF, norm_mul]
    gcongr
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hP := plancherel_of_integrable hhc hhi hFi
  have e1 : ∫ k in Ioi (0 : ℝ), ‖lap κ (fun u => f u * (half κ u : ℂ)) c k‖ ^ 2 = κ * ∫ s, ‖h s‖ ^ 2 := by
    rw [integral_expK hκ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hh, conv_half hκ, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, smul_eq_mul, mul_pow]
    have : Real.exp (κ * s / 2) ^ 2 = Real.exp (κ * s) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; ring
  have e2 : ∫ w, ‖𝓕 h w‖ ^ 2 = 1 / (2 * Real.pi) * ∫ w, ‖ft f w‖ ^ 2 * ‖ft (kerH κ c) w‖ ^ 2 := by
    have := Measure.integral_comp_mul_left (fun w : ℝ => ‖ft f w‖ ^ 2 * ‖ft (kerH κ c) w‖ ^ 2) (-(2 * Real.pi))
    have hp : |(-(2 * Real.pi))⁻¹| = 1 / (2 * Real.pi) := by rw [inv_neg, abs_neg, abs_of_pos (by positivity), one_div]
    rw [hp, smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF, fourier_eq_ft, norm_mul, neg_mul, mul_pow]
  rw [e1, hP, e2, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e3 := congrArg (fun z : ℂ => ‖z‖ ^ 2) (ft_kerH hκ hc w)
  simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hκ.le] at e3
  simp only
  rw [← e3]; ring

/-- `|Γ(½ + iν)|² = π/cosh(πν)`. -/
theorem gamma_half (ν : ℝ) : ‖Gamma (1 / 2 + (ν : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * ν) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (ν : ℂ) * I)
  have e1 : (1 : ℂ) - (1 / 2 + (ν : ℂ) * I) = conj (1 / 2 + (ν : ℂ) * I) := by
    apply Complex.ext <;> simp <;> norm_num
  have e2 : Complex.sin (Real.pi * (1 / 2 + (ν : ℂ) * I)) = ((Real.cosh (Real.pi * ν) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + (ν : ℂ) * I) = ((Real.pi * ν : ℝ) : ℂ) * I + Real.pi / 2 by push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ofReal_cosh]
  rw [e1, Gamma_conj, mul_conj, normSq_eq_norm_sq, e2, ← ofReal_div] at h
  exact_mod_cast h

theorem norm_cpow_half {c : ℂ} (hc : c ≠ 0) (ν : ℝ) : ‖c ^ (-(1 / 2 + (ν : ℂ) * I))‖ ^ 2 = ‖c‖⁻¹ * Real.exp (2 * (arg c * ν)) := by
  have hr : (-(1 / 2 + (ν : ℂ) * I)).re = -(1 / 2) := by simp
  have hi : (-(1 / 2 + (ν : ℂ) * I)).im = -ν := by simp
  have n0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [norm_cpow_of_ne_zero hc, hr, hi, mul_neg, Real.exp_neg, div_inv_eq_mul, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.exp_nat_mul]
  norm_num [Real.rpow_neg_one]

/-- `e^{πσν}/cosh(πν) ≤ 2`, and for `σ = −1` it is twice Fermi's law. -/
theorem exp_cosh (ν : ℝ) : Real.exp (-(Real.pi * ν)) * (Real.pi / Real.cosh (Real.pi * ν)) = 2 * Real.pi * fermi (2 * Real.pi * ν) := by
  rw [fermi, Real.cosh_eq, show 2 * Real.pi * ν = Real.pi * ν + Real.pi * ν by ring, Real.exp_add]
  have h : Real.exp (-(Real.pi * ν)) * Real.exp (Real.pi * ν) = 1 := by rw [← Real.exp_add]; simp
  have := Real.exp_pos (Real.pi * ν)
  have := Real.exp_pos (-(Real.pi * ν))
  rw [mul_div_assoc', mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination Real.pi * Real.exp (Real.pi * ν) * h

/-- **The weight of the negative frequencies**, `c → −i`. -/
theorem half_boundary (hκ : 0 < κ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    ∫ k in Ioi (0 : ℝ), ‖lap κ (fun u => f u * (half κ u : ℂ)) (-I) k‖ ^ 2 = ∫ w, ‖ft f w‖ ^ 2 * fermi (2 * Real.pi * (w / κ)) := by
  obtain ⟨hF, hcF⟩ := half_smooth (κ := κ) hf hcf
  set F : ℝ → ℂ := fun u => f u * (half κ u : ℂ)
  obtain ⟨hF1, hcF1⟩ := byParts_smooth (κ := κ) hF hcF
  set c : ℝ → ℂ := fun η => (η : ℂ) + -I with hcdef
  have hcre : ∀ η, (c η).re = η := fun η => by simp [hcdef]
  have hcn : ∀ η, 1 ≤ ‖c η‖ := fun η => by
    have : ‖c η‖ ^ 2 = η ^ 2 + 1 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp [hcdef]; ring
    nlinarith [norm_nonneg (c η), sq_nonneg η]
  have hc0 : ∀ η, c η ≠ 0 := fun η h => by have := hcn η; rw [h, norm_zero] at this; linarith
  have hcc : Continuous c := by simp only [hcdef]; fun_prop
  have hcl : Tendsto c (𝓝[>] 0) (𝓝 (-I)) := by
    have := (hcc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hcdef] using this
  have hσI : (-I : ℂ) ∈ slitPlane := Or.inr (by simp)
  have L : Tendsto (fun η => ∫ k in Ioi (0 : ℝ), ‖lap κ F (c η) k‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ k in Ioi (0 : ℝ), ‖lap κ F (-I) k‖ ^ 2)) := by
    have hlapc : ∀ k : ℝ, 0 < k → Tendsto (fun η => lap κ F (c η) k) (𝓝[>] 0) (𝓝 (lap κ F (-I) k)) := by
      intro k hk
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (bnd_integrable κ hF.continuous hcF) ?_
      · exact Eventually.of_forall fun η => Continuous.aestronglyMeasurable (hF.continuous.mul (by fun_prop))
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact Eventually.of_forall fun u => norm_kernel_le hκ (by rw [hcre]; exact le_of_lt hη) hk.le _ u
      · refine Eventually.of_forall fun u => ?_
        have : Continuous (fun z : ℂ => F u * (((κ * Real.exp (-(κ * u)) : ℝ) : ℂ) * cexp (-(z * k * (Real.exp (-(κ * u)) : ℝ))))) := by fun_prop
        exact (this.tendsto _).comp hcl
    refine tendsto_integral_filter_of_dominated_convergence (fun k => (bnd κ F ^ 2 + bnd κ (byParts κ F) ^ 2) / (1 + k ^ 2)) ?_ ?_ (integrable_inv_one_add_sq' _).integrableOn ?_
    · refine Eventually.of_forall fun η => ?_
      have hj : Continuous (fun p : ℝ × ℝ => F p.2 * (((κ * Real.exp (-(κ * p.2)) : ℝ) : ℂ) * cexp (-(c η * p.1 * (Real.exp (-(κ * p.2)) : ℝ))))) :=
        (hF.continuous.comp continuous_snd).mul (by fun_prop)
      have hm : StronglyMeasurable (lap κ F (c η)) := hj.stronglyMeasurable.integral_prod_right'
      exact (hm.norm.measurable.pow_const 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with k hk
      have hk' : (0 : ℝ) < k := hk
      have re0 : 0 ≤ (c η).re := by rw [hcre]; exact le_of_lt hη
      have b0 := norm_lap_le hκ hF.continuous hcF re0 hk'.le
      have b1 := norm_lap_le hκ hF1.continuous hcF1 re0 hk'.le
      have p1 := congrArg norm (lap_byParts hκ hF hcF (c η) k)
      rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hk'.le] at p1
      have n0 := norm_nonneg (lap κ F (c η) k)
      have q1 : k * ‖lap κ F (c η) k‖ ≤ bnd κ (byParts κ F) := by
        refine le_trans ?_ b1
        rw [← p1]; nlinarith [mul_nonneg hk'.le n0, hcn η]
      rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have s0 := pow_le_pow_left₀ n0 b0 2
      have s1 := pow_le_pow_left₀ (mul_nonneg hk'.le n0) q1 2
      nlinarith
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with k hk
      exact (hlapc k hk).norm.pow 2
  have R : Tendsto (fun η => ∫ w, ‖ft f w‖ ^ 2 * (‖c η ^ (-(1 / 2 + ((w / κ : ℝ) : ℂ) * I))‖ ^ 2 * ‖Gamma (1 / 2 + ((w / κ : ℝ) : ℂ) * I)‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ w, ‖ft f w‖ ^ 2 * (2 * Real.pi * fermi (2 * Real.pi * (w / κ))))) := by
    have hw : Integrable (fun w => ‖ft f w‖ ^ 2 * (2 * Real.pi)) := integrable_weight hf hcf continuous_const (A := 2 * Real.pi) fun w => by
      rw [abs_of_pos (by positivity)]; nlinarith [abs_nonneg w, Real.pi_pos]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hw ?_
    · refine Eventually.of_forall fun η => Continuous.aestronglyMeasurable ?_
      have h1 := (ft_decay hf hcf).1
      simp only [norm_cpow_half (hc0 η), gamma_half]
      exact (h1.norm.pow 2).mul ((by fun_prop : Continuous fun w : ℝ => ‖c η‖⁻¹ * Real.exp (2 * (arg (c η) * (w / κ)))).mul
        (continuous_const.div (Real.continuous_cosh.comp (by fun_prop)) fun w => (Real.cosh_pos _).ne'))
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_cpow_half (hc0 η), gamma_half]
      have h1 : |arg (c η)| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 (by rw [hcre]; exact le_of_lt hη)
      have h2 : 2 * (arg (c η) * (w / κ)) ≤ |Real.pi * (w / κ)| := by
        have : arg (c η) * (w / κ) ≤ |arg (c η)| * |w / κ| := by rw [← abs_mul]; exact le_abs_self _
        rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [abs_nonneg (w / κ)]
      have h3 : Real.exp |Real.pi * (w / κ)| ≤ 2 * Real.cosh (Real.pi * (w / κ)) := by
        rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|Real.pi * (w / κ)|)]
      have h4 : ‖c η‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hcn η)
      have hch := Real.cosh_pos (Real.pi * (w / κ))
      rw [mul_div_assoc', div_le_iff₀ hch]
      calc ‖c η‖⁻¹ * Real.exp (2 * (arg (c η) * (w / κ))) * Real.pi ≤ 1 * (2 * Real.cosh (Real.pi * (w / κ))) * Real.pi := by
            gcongr; exact (Real.exp_le_exp.2 h2).trans h3
        _ = _ := by ring
    · refine Eventually.of_forall fun w => ?_
      have h1 : Tendsto (fun η => c η ^ (-(1 / 2 + ((w / κ : ℝ) : ℂ) * I))) (𝓝[>] 0) (𝓝 ((-I : ℂ) ^ (-(1 / 2 + ((w / κ : ℝ) : ℂ) * I)))) :=
        ((continuousAt_id.cpow continuousAt_const hσI).tendsto).comp hcl
      have h2 := ((h1.norm.pow 2).mul_const (‖Gamma (1 / 2 + ((w / κ : ℝ) : ℂ) * I)‖ ^ 2)).const_mul (‖ft f w‖ ^ 2)
      have h3 : ‖(-I : ℂ) ^ (-(1 / 2 + ((w / κ : ℝ) : ℂ) * I))‖ ^ 2 * ‖Gamma (1 / 2 + ((w / κ : ℝ) : ℂ) * I)‖ ^ 2 = 2 * Real.pi * fermi (2 * Real.pi * (w / κ)) := by
        rw [norm_cpow_half (slitPlane_ne_zero hσI), gamma_half, ← exp_cosh]
        congr 1
        rw [norm_neg, norm_I, inv_one, one_mul, arg_neg_I]; congr 1; ring
      rw [h3] at h2; exact h2
  refine tendsto_nhds_unique L ?_
  have e : 1 / (2 * Real.pi) * ∫ w, ‖ft f w‖ ^ 2 * (2 * Real.pi * fermi (2 * Real.pi * (w / κ))) = ∫ w, ‖ft f w‖ ^ 2 * fermi (2 * Real.pi * (w / κ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have := Real.pi_pos
    simp only; field_simp
  rw [← e]
  refine (R.const_mul (1 / (2 * Real.pi))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [half_weight hκ hf hcf (by rw [hcre]; exact hη)]

/-! ## The number of quanta -/

/-- The share of the negative frequencies of `g`: what the filled sea has of it. -/
def below (g : ℝ → ℂ) : ℝ := 1 / (2 * Real.pi) * ∫ k in Ioi (0 : ℝ), ‖ft g (-k)‖ ^ 2

/-- **For every packet**: what the sea of the horizon has of it is Fermi's law, averaged over its frequencies. -/
theorem below_spinorU (hκ : 0 < κ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    below (spinorU κ f) = 1 / (2 * Real.pi) * ∫ w, ‖ft f w‖ ^ 2 * fermi (2 * Real.pi * (w / κ)) := by
  rw [below, ← half_boundary hκ hf hcf]
  simp only [spinorU, (ft_toU hκ _ _).2]

/-- Plancherel's formula: the total in frequencies. -/
theorem mass_ft (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) : ∫ u, ‖f u‖ ^ 2 = 1 / (2 * Real.pi) * ∫ w, ‖ft f w‖ ^ 2 := by
  have hP := SchwartzMap.integral_norm_sq_fourier (hcf.toSchwartzMap hf)
  have := Measure.integral_comp_mul_left (fun s : ℝ => ‖ft f s‖ ^ 2) (-(2 * Real.pi))
  have hp : |(-(2 * Real.pi))⁻¹| = 1 / (2 * Real.pi) := by rw [inv_neg, abs_neg, abs_of_pos (by positivity), one_div]
  rw [hp, smul_eq_mul] at this
  rw [← this]
  refine Eq.trans (show _ = ∫ x, ‖(hcf.toSchwartzMap hf) x‖ ^ 2 from rfl) (hP.symm.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have a1 : (FourierTransform.fourier (hcf.toSchwartzMap hf) : SchwartzMap ℝ ℂ) w = FourierTransform.fourier f w := by rw [SchwartzMap.fourier_coe]; rfl
  simp only [a1, fourier_eq_ft, neg_mul]

/-- **The mean number of quanta** found in the packet `f(u)` when the horizon's sea is filled: the share of its negative frequencies over its total. -/
def spinHalfNumber (κ : ℝ) (f : ℝ → ℂ) : ℝ := below (spinorU κ f) / ∫ U, ‖spinorU κ f U‖ ^ 2

theorem fermi_cont : Continuous fermi := by
  unfold fermi; exact continuous_const.div (by fun_prop) fun x => by positivity

theorem fermi_mem (x : ℝ) : 0 < fermi x ∧ fermi x < 1 := by
  have := Real.exp_pos x
  exact ⟨by unfold fermi; positivity, by rw [fermi, div_lt_one (by positivity)]; linarith⟩

theorem number_eq (hκ : 0 < κ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    spinHalfNumber κ f = (∫ w, ‖ft f w‖ ^ 2 * fermi (2 * Real.pi * (w / κ))) / ∫ w, ‖ft f w‖ ^ 2 := by
  rw [spinHalfNumber, below_spinorU hκ hf hcf, spinor_mass hκ, mass_ft hf hcf, mul_div_mul_left _ _ (by positivity)]

/-- **Exclusion holds at the horizon**: never more than one quantum in one state. -/
theorem spin_half_le_one (hκ : 0 < κ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) : 0 ≤ spinHalfNumber κ f ∧ spinHalfNumber κ f ≤ 1 := by
  have i1 : Integrable fun w => ‖ft f w‖ ^ 2 := by simpa using integrable_weight hf hcf (continuous_const (y := (1 : ℝ))) (A := 1) fun w => by rw [abs_one]; linarith [abs_nonneg w]
  have i2 : Integrable fun w => ‖ft f w‖ ^ 2 * fermi (2 * Real.pi * (w / κ)) := integrable_weight hf hcf (fermi_cont.comp (by fun_prop)) (A := 1) fun w => by
    have := fermi_mem (2 * Real.pi * (w / κ))
    show |fermi (2 * Real.pi * (w / κ))| ≤ _
    rw [abs_of_pos this.1]; linarith [abs_nonneg w, this.2]
  rw [number_eq hκ hf hcf]
  refine ⟨div_nonneg (integral_nonneg fun w => mul_nonneg (sq_nonneg _) (fermi_mem _).1.le) (integral_nonneg fun w => sq_nonneg _), div_le_one_of_le₀ ?_ (integral_nonneg fun w => sq_nonneg _)⟩
  exact integral_mono i2 i1 fun w => mul_le_of_le_one_right (sq_nonneg _) (fermi_mem _).2.le

/-- **Hawking's number for massless spin one half**: a sharp packet of the frequency `om`, of either sign, is filled to `1/(e^{2π om/κ} + 1)`. -/
theorem spin_half_number (hκ : 0 < κ) (om : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => spinHalfNumber κ (packet φ om δ)) (𝓝[>] 0) (𝓝 (fermi (2 * Real.pi * (om / κ)))) := by
  have hm := ft_mass_pos hφ hc h0
  have L1 := packet_limit hφ hc om (h := fun w => fermi (2 * Real.pi * (w / κ))) (fermi_cont.comp (by fun_prop)) (A := 1) fun w => by
    have := fermi_mem (2 * Real.pi * (w / κ))
    rw [abs_of_pos this.1]; linarith [abs_nonneg w, this.2]
  have L2 := packet_limit hφ hc om (h := fun _ => 1) continuous_const (A := 1) fun w => by rw [abs_one]; linarith [abs_nonneg w]
  simp only [integral_mul_const, mul_one] at L1 L2
  have L := L1.div L2 hm.ne'
  rw [mul_div_cancel_left₀ _ hm.ne'] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : (0 : ℝ) < δ := hδ
  obtain ⟨h1, h2⟩ := packet_smooth hφ hc om hδ'
  rw [number_eq hκ h1 h2]
  exact mul_div_mul_left _ _ hδ'.ne'

/-- **The hole of Kerr radiates massless quanta of spin one half**, as a body at the temperature `κ/2π` whose quanta exclude each other: for `Ω`, `κ` read off the metric and every frequency and angular momentum. -/
theorem hole_spin_half {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {Ω κ : ℝ} {p : Coord 4} (hr : p 1 = rp M a) (hs : Real.sin (p 2) ≠ 0)
    (hd : RH.GravityLaw.Horizon.IsHorizonData M a Ω κ p) (om m : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => spinHalfNumber κ (packet φ (om - m * Ω) δ)) (𝓝[>] 0) (𝓝 (1 / (Real.exp ((om - m * Ω) / (κ / (2 * Real.pi))) + 1))) := by
  obtain ⟨rfl, rfl⟩ := (RH.GravityLaw.Horizon.horizon_data_iff (ha.trans_lt h) (by nlinarith) hr hs _ _).1 hd
  have h1 := spin_half_number (kp_pos ha h) (om - m * omp M a) hφ hc h0
  have e : 2 * Real.pi * ((om - m * omp M a) / kp M a) = (om - m * omp M a) / (kp M a / (2 * Real.pi)) := by field_simp
  rwa [e] at h1

/-- **For massless spin one half the hole is the warm world of quanta that exclude each other**: a packet of the energy of the place `i` is filled as far as that place, at the temperature `κ/2π`. -/
theorem hole_is_shy (hκ : 0 < κ) {ι : Type} {ε : ι → ℝ} (hb : (shy ε).Bounded (2 * Real.pi / κ)) (i : ι) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => spinHalfNumber κ (packet φ (ε i) δ)) (𝓝[>] 0) (𝓝 (filled (2 * Real.pi / κ) hb i)) := by
  rw [shy_filled, show 2 * Real.pi / κ * ε i = 2 * Real.pi * (ε i / κ) by ring]
  exact spin_half_number hκ (ε i) hφ hc h0

/-- Where the hole turns faster than the wave, `ω < mΩ`, more than half is filled, and never all. -/
theorem more_than_half {x : ℝ} (hx : x < 0) : 1 / 2 < fermi x ∧ fermi x < 1 := by
  refine ⟨?_, (fermi_mem x).2⟩
  have := Real.exp_pos x
  have := Real.exp_lt_one_iff.2 hx
  rw [fermi, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

end RH.Pauli

#print axioms RH.Pauli.spinor_mass
#print axioms RH.Pauli.spin_half_le_one
#print axioms RH.Pauli.hole_spin_half
#print axioms RH.Pauli.hole_is_shy
