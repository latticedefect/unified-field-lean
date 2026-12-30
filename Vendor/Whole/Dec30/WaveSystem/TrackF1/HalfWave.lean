import Vendor.Whole.Dec30.WaveSystem.TrackF1.Dominated

/-!
# Layer L3, Track F1, module 4: the half-wave group on the continuous subspace, and d'Alembert

**Tree hits used by name.**
* `TrackE1/HalfLine.lean`: **`eisHalf : Hc ≃ₗᵢ[ℂ] L2p`** and **`eisHalf_pseis_ae`** (`Ψ_P − c_P·1 ↦ (4π)^{−½} eisT P` on `t > 0`).
* `TrackE1/Transform.lean`, `TrackE1/Constants.lean`: `Hc`, `QcL`, `coe_QcL`, `Qv`, `cconst`. `TrackD1`: `pseisH`, `oneH`.
* `WaveSystem/ContinuousSpectrum.lean`: `QcL_eq`.
* `Vendor/Whole/Dec24/GravityLaw/Evolution/Diagonal.lean`: `flow`, `flow_add`, `flow_zero`, `continuous_flow` (the shape of
  `halfWave`, `halfWave_add`, `halfWave_zero`, `continuous_halfWave`).
* Module 1: `Profile.shift`, **`cos_mul_eisT`**, `cconst_shift`. Module 2: `mulL`, `mulL_ae`, `norm_mulL_apply_le`, `mulIso`,
  `mulIso_ae`. Module 3: **`continuousAt_of_ae`**.
* Mathlib: `Complex.norm_exp_ofReal_mul_I`, `Complex.exp_ofReal_mul_I_im`, `Real.abs_sin_le_abs`, `Real.cosh_eq`,
  `indicatorConstLp`, `measure_eq_zero_iff_ae_notMem`.

**Here.** On `L2p = L²((0, ∞), dt)`, with `μp = dt` on `(0, ∞)`:
* the symbols `phase τ t = e^{iτt}`, `cosS τ t = cos τt`, `sinS τ t = sin(τt)/t` (`|sinS τ t| ≤ |τ|`), and the operators
  `phaseIso τ` (unitary), `cosL τ`, `sinL τ`.
* **`halfWave τ : Hc ≃ₗᵢ[ℂ] Hc`** `= eisHalf⁻¹ ∘ e^{iτt} ∘ eisHalf`, the half-wave group `e^{iτ√(Δ − ¼)}`: **`halfWave_add`**,
  `halfWave_mul`, **`halfWave_zero`**, **`continuous_halfWave`** (strong continuity, by dominated convergence), and
  **`halfWave_pi_ne`**: `halfWave π ≠ 1`.
* **`cosWave τ`** `= cos(τ√(Δ − ¼))` with **`cosWave_eq`**: `cosWave τ = ½(halfWave τ + halfWave (−τ))`, `norm_cosWave_le`.
* **`sinWave τ`** `= sin(τ√(Δ − ¼))/√(Δ − ¼)`, **`norm_sinWave_le`**: `‖sinWave τ‖ ≤ |τ|`.
* **`dAlembert`**: `cosWave τ (Ψ_P − c_P·1) = ½((Ψ_{S_τ P} − c·1) + (Ψ_{S_{−τ} P} − c·1))`, and **`dAlembert_pseis`**: on the
  pseudo-Eisenstein series themselves, `½(Ψ_{S_τ P} + Ψ_{S_{−τ} P}) = cosWave τ (Ψ_P − c_P·1) + cosh(τ/2) c_P · 1`.

**What it teaches.** On the continuous subspace the wave group of `Δ − ¼` is a multiplication in the spectral variable, and
its even part is a profile shift: `cos(τ√(Δ − ¼))` averages the profile pushed up and down the cusp by `τ` in `log y`. On the
pseudo-Eisenstein series the same average carries a constant part `cosh(τ/2) c_P`: the constants are the mode `Δ = 0`, i.e.
`t = ±i/2`, where `cos(τt) = cosh(τ/2)` grows. So d'Alembert holds on the whole span of the `Ψ_P` once the residual spectrum
at `s = 1` is counted as the exponentially growing mode of the same wave equation, and the continuous subspace is exactly
where the evolution is unitary.

**What is not here.** Derivatives, the wave equation, and the energy (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF1

open Complex MeasureTheory Set Filter
open RH.BilliardBound (H)
open RH.WaveSystem (Profile hhat eisT)
open RH.WaveSystem.TrackD1 (pseisH oneH)
open RH.WaveSystem.TrackE1 (Hc QcL L2p eisHalf)
open _root_.RH.WaveSystem.TrackF1.Profile
open scoped Real Topology

/-- `dt` on `(0, ∞)`. -/
abbrev μp : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)

/-! ## 1. The symbols -/

/-- `e^{iτt}`. -/
def phase (τ t : ℝ) : ℂ := cexp (((τ * t : ℝ) : ℂ) * I)

theorem norm_phase (τ t : ℝ) : ‖phase τ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_phase (τ : ℝ) : Continuous (phase τ) := by
  unfold phase
  fun_prop

theorem continuous_phase_left (t : ℝ) : Continuous fun τ => phase τ t := by
  unfold phase
  fun_prop

theorem phase_add (σ τ t : ℝ) : phase (σ + τ) t = phase σ t * phase τ t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

/-- `cos τt`. -/
def cosS (τ t : ℝ) : ℂ := (Real.cos (τ * t) : ℂ)

theorem norm_cosS_le (τ t : ℝ) : ‖cosS τ t‖ ≤ 1 := by
  rw [cosS, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem continuous_cosS (τ : ℝ) : Continuous (cosS τ) := by
  unfold cosS
  fun_prop

theorem cosS_eq (τ t : ℝ) : cosS τ t = (1 / 2 : ℂ) * (phase τ t + phase (-τ) t) := by
  rw [cosS, phase, phase, Complex.ofReal_cos, Complex.cos]
  have e : (((-τ) * t : ℝ) : ℂ) * I = -((τ * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  ring

/-- `sin(τt)/t`. -/
def sinS (τ t : ℝ) : ℂ := ((Real.sin (τ * t) / t : ℝ) : ℂ)

theorem norm_sinS_le (τ t : ℝ) : ‖sinS τ t‖ ≤ |τ| := by
  rw [sinS, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht]
  · rw [abs_div, div_le_iff₀ (abs_pos.2 ht), ← abs_mul]
    exact Real.abs_sin_le_abs

theorem measurable_sinS (τ : ℝ) : Measurable (sinS τ) := by
  unfold sinS
  exact Complex.measurable_ofReal.comp
    ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div measurable_id)

/-! ## 2. The operators on `L2p` -/

/-- Multiplication by `e^{iτt}` on `L2p`, a unitary. -/
def phaseIso (τ : ℝ) : L2p ≃ₗᵢ[ℂ] L2p :=
  mulIso (μ := μp) (continuous_phase τ).aestronglyMeasurable (norm_phase τ)

theorem phaseIso_ae (τ : ℝ) (F : L2p) : (phaseIso τ F : ℝ → ℂ) =ᵐ[μp] fun t => phase τ t * F t :=
  mulIso_ae _ _ F

/-- Multiplication by `cos τt` on `L2p`. -/
def cosL (τ : ℝ) : L2p →L[ℂ] L2p :=
  mulL (μ := μp) (cosS τ) (continuous_cosS τ).aestronglyMeasurable ⟨1, norm_cosS_le τ⟩

theorem cosL_ae (τ : ℝ) (F : L2p) : (cosL τ F : ℝ → ℂ) =ᵐ[μp] fun t => cosS τ t * F t :=
  mulL_ae _ _ F

/-- Multiplication by `sin(τt)/t` on `L2p`. -/
def sinL (τ : ℝ) : L2p →L[ℂ] L2p :=
  mulL (μ := μp) (sinS τ) (measurable_sinS τ).aestronglyMeasurable ⟨|τ|, norm_sinS_le τ⟩

theorem sinL_ae (τ : ℝ) (F : L2p) : (sinL τ F : ℝ → ℂ) =ᵐ[μp] fun t => sinS τ t * F t :=
  mulL_ae _ _ F

/-! ## 3. The half-wave group on `Hc` -/

/-- **The half-wave group** `e^{iτ√(Δ − ¼)}` on the continuous subspace: `eisHalf⁻¹ ∘ e^{iτt} ∘ eisHalf`. -/
def halfWave (τ : ℝ) : Hc ≃ₗᵢ[ℂ] Hc := (eisHalf.trans (phaseIso τ)).trans eisHalf.symm

theorem halfWave_apply (τ : ℝ) (x : Hc) : halfWave τ x = eisHalf.symm (phaseIso τ (eisHalf x)) := rfl

theorem eisHalf_halfWave (τ : ℝ) (x : Hc) : eisHalf (halfWave τ x) = phaseIso τ (eisHalf x) := by
  rw [halfWave_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **The group law**: `e^{i(σ+τ)A} = e^{iσA} e^{iτA}`. -/
theorem halfWave_add (σ τ : ℝ) (x : Hc) : halfWave (σ + τ) x = halfWave σ (halfWave τ x) := by
  apply eisHalf.injective
  rw [eisHalf_halfWave, eisHalf_halfWave, eisHalf_halfWave]
  refine Lp.ext ?_
  filter_upwards [phaseIso_ae (σ + τ) (eisHalf x), phaseIso_ae σ (phaseIso τ (eisHalf x)),
    phaseIso_ae τ (eisHalf x)] with t h1 h2 h3
  rw [h1, h2, h3, phase_add, mul_assoc]

theorem halfWave_mul (σ τ : ℝ) : halfWave (σ + τ) = halfWave σ * halfWave τ :=
  LinearIsometryEquiv.ext fun x => halfWave_add σ τ x

theorem halfWave_zero : halfWave 0 = 1 := by
  refine LinearIsometryEquiv.ext fun x => ?_
  apply eisHalf.injective
  rw [eisHalf_halfWave]
  refine Lp.ext ?_
  filter_upwards [phaseIso_ae 0 (eisHalf x)] with t h1
  rw [h1, phase_zero, one_mul]
  rfl

/-- **Strong continuity**: `τ ↦ halfWave τ x` is continuous, by dominated convergence in the spectral variable. -/
theorem continuous_halfWave (x : Hc) : Continuous fun τ => halfWave τ x := by
  have h : Continuous fun τ => phaseIso τ (eisHalf x) := by
    refine continuous_iff_continuousAt.2 fun τ => ?_
    refine continuousAt_of_ae (g := fun s t => phase s t * eisHalf x t) (fun s => phaseIso_ae s (eisHalf x))
      (Lp.memLp (eisHalf x)).norm (fun s => Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ((continuous_phase_left t).mul continuous_const).continuousAt)
    rw [norm_mul, norm_phase, one_mul]
  exact eisHalf.symm.continuous.comp h

/-- **The group is not the identity**: `halfWave π ≠ 1`. -/
theorem halfWave_pi_ne : halfWave π ≠ 1 := by
  intro h
  have hs : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hfin : μp (Ioo (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (Measure.restrict_apply_le _ _)
  have hx := congrArg (fun U : Hc ≃ₗᵢ[ℂ] Hc => eisHalf (U (eisHalf.symm (indicatorConstLp 2 hs hfin (1 : ℂ))))) h
  simp only [eisHalf_halfWave, LinearIsometryEquiv.coe_one, id_eq, LinearIsometryEquiv.apply_symm_apply] at hx
  have h2 := phaseIso_ae π (indicatorConstLp 2 hs hfin (1 : ℂ))
  rw [hx] at h2
  have hae : ∀ᵐ t ∂μp, t ∉ Ioo (0 : ℝ) 1 := by
    filter_upwards [h2, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin) (c := (1 : ℂ))] with t h3 h4 ht
    rw [h4, indicator_of_mem ht, mul_one] at h3
    have him := congrArg Complex.im h3
    rw [phase, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (π * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
    linarith
  have hzero := measure_eq_zero_iff_ae_notMem.2 hae
  rw [Measure.restrict_apply hs, inter_eq_left.2 Ioo_subset_Ioi_self, Real.volume_Ioo] at hzero
  norm_num at hzero

/-! ## 4. The cosine and sine families -/

/-- **`cos(τ√(Δ − ¼))`** on the continuous subspace. -/
def cosWave (τ : ℝ) : Hc →L[ℂ] Hc :=
  (eisHalf.symm.toContinuousLinearEquiv : L2p →L[ℂ] Hc) ∘L cosL τ ∘L (eisHalf.toContinuousLinearEquiv : Hc →L[ℂ] L2p)

theorem cosWave_apply (τ : ℝ) (x : Hc) : cosWave τ x = eisHalf.symm (cosL τ (eisHalf x)) := rfl

theorem eisHalf_cosWave (τ : ℝ) (x : Hc) : eisHalf (cosWave τ x) = cosL τ (eisHalf x) := by
  rw [cosWave_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **`sin(τ√(Δ − ¼))/√(Δ − ¼)`** on the continuous subspace. -/
def sinWave (τ : ℝ) : Hc →L[ℂ] Hc :=
  (eisHalf.symm.toContinuousLinearEquiv : L2p →L[ℂ] Hc) ∘L sinL τ ∘L (eisHalf.toContinuousLinearEquiv : Hc →L[ℂ] L2p)

theorem sinWave_apply (τ : ℝ) (x : Hc) : sinWave τ x = eisHalf.symm (sinL τ (eisHalf x)) := rfl

theorem eisHalf_sinWave (τ : ℝ) (x : Hc) : eisHalf (sinWave τ x) = sinL τ (eisHalf x) := by
  rw [sinWave_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **`cos(τ√(Δ − ¼)) = ½(e^{iτ√(Δ−¼)} + e^{−iτ√(Δ−¼)})`.** -/
theorem cosWave_eq (τ : ℝ) (x : Hc) : cosWave τ x = (1 / 2 : ℂ) • (halfWave τ x + halfWave (-τ) x) := by
  apply eisHalf.injective
  rw [eisHalf_cosWave, map_smul, map_add, eisHalf_halfWave, eisHalf_halfWave]
  refine Lp.ext ?_
  filter_upwards [cosL_ae τ (eisHalf x), Lp.coeFn_smul (1 / 2 : ℂ) (phaseIso τ (eisHalf x) + phaseIso (-τ) (eisHalf x)),
    Lp.coeFn_add (phaseIso τ (eisHalf x)) (phaseIso (-τ) (eisHalf x)), phaseIso_ae τ (eisHalf x),
    phaseIso_ae (-τ) (eisHalf x)] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, cosS_eq, smul_eq_mul]
  ring

theorem norm_cosWave_le (τ : ℝ) : ‖cosWave τ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [cosWave_apply, LinearIsometryEquiv.norm_map, ← eisHalf.norm_map x]
  exact norm_mulL_apply_le _ _ (norm_cosS_le τ) _

/-- **`‖sin(τ√(Δ − ¼))/√(Δ − ¼)‖ ≤ |τ|`.** -/
theorem norm_sinWave_le (τ : ℝ) : ‖sinWave τ‖ ≤ |τ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg τ) fun x => ?_
  rw [sinWave_apply, LinearIsometryEquiv.norm_map, ← eisHalf.norm_map x]
  exact norm_mulL_apply_le _ _ (norm_sinS_le τ) _

/-! ## 5. d'Alembert -/

theorem eisHalf_QcL (P : Profile) :
    (eisHalf (QcL P) : ℝ → ℂ) =ᵐ[μp] fun t => ((Real.sqrt (4 * π))⁻¹ : ℂ) * eisT P t := by
  rw [RH.WaveSystem.QcL_eq]
  exact TrackE1.eisHalf_pseis_ae P

/-- **d'Alembert on the continuous subspace**: `cos(τ√(Δ − ¼))` applied to `Ψ_P − c_P·1` is the average of the same vectors for
the profile pushed up and down the cusp by `τ` in `log y`. -/
theorem dAlembert (τ : ℝ) (P : Profile) :
    cosWave τ (QcL P) = (1 / 2 : ℂ) • (QcL (shift τ P) + QcL (shift (-τ) P)) := by
  apply eisHalf.injective
  rw [eisHalf_cosWave, map_smul, map_add]
  refine Lp.ext ?_
  filter_upwards [cosL_ae τ (eisHalf (QcL P)), eisHalf_QcL P,
    Lp.coeFn_smul (1 / 2 : ℂ) (eisHalf (QcL (shift τ P)) + eisHalf (QcL (shift (-τ) P))),
    Lp.coeFn_add (eisHalf (QcL (shift τ P))) (eisHalf (QcL (shift (-τ) P))), eisHalf_QcL (shift τ P),
    eisHalf_QcL (shift (-τ) P)] with t h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.add_apply, h5, h6, smul_eq_mul, cosS]
  linear_combination ((Real.sqrt (4 * π))⁻¹ : ℂ) * cos_mul_eisT τ P t

/-- **d'Alembert on the pseudo-Eisenstein series**: `½(Ψ_{S_τ P} + Ψ_{S_{−τ} P}) = cos(τ√(Δ − ¼))(Ψ_P − c_P·1) + cosh(τ/2) c_P·1`.
The constants are the mode `t = ±i/2` (`Δ = 0`), where `cos τt = cosh(τ/2)`. -/
theorem dAlembert_pseis (τ : ℝ) (P : Profile) :
    (1 / 2 : ℂ) • (pseisH (shift τ P) + pseisH (shift (-τ) P)) =
      (cosWave τ (QcL P) : H) + ((Real.cosh (τ / 2) : ℂ) * TrackE1.cconst P) • oneH := by
  have h := congrArg (fun x : Hc => (x : H)) (dAlembert τ P)
  simp only [Submodule.coe_smul, Submodule.coe_add, TrackE1.coe_QcL] at h
  rw [h, TrackE1.Qv, TrackE1.Qv, cconst_shift, cconst_shift, Real.cosh_eq]
  have e : (-τ) / 2 = -(τ / 2) := by ring
  rw [e]
  push_cast
  module

end RH.WaveSystem.TrackF1
