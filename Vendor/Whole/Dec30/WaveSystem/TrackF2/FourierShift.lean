import Vendor.Whole.Dec30.WaveSystem.TrackF2.Modulation

/-!
# Wave system, layer L3, Track F2, module 2: the `L²` Fourier transform turns translation into modulation

**Tree hits used by name** (found-table in module 1, `TrackF2/Modulation.lean`).
* Track B (`TrackB/Translation.lean`): `L2R`, **`transl`**, `coeFn_transl`, `ae_eq_comp_sub`.
* Track E1 (`TrackE1/LineDense.lean`): `FT = Lp.fourierTransformₗᵢ ℝ ℂ`.
* Module 1: `chr`, **`modL2`**, `coeFn_modL2`.
* Mathlib: `VectorFourier.fourierIntegral_comp_add_right` (the Fourier integral of a translate, for any function),
  `Real.fourierInv_eq_fourier_neg`, `SchwartzMap.compSubConstCLM` (translation of Schwartz functions),
  `SchwartzMap.toLp_fourier_eq`, `SchwartzMap.toLp_fourierInv_eq` (the `L²` transform agrees with the integral on Schwartz
  functions), `SchwartzMap.denseRange_toLpCLM`, `DenseRange.equalizer`.

**Here.** Mathlib normalisation `𝓕 f(ξ) = ∫ e^{−2πixξ} f(x) dx`.
* `fourier_comp_sub`: `𝓕(f(· − τ))(ξ) = e^{−2πiτξ} 𝓕 f(ξ)` for every `f : ℝ → ℂ`; `fourierInv_comp_sub`: `𝓕⁻(f(· − τ)) =
  e^{2πiτξ} 𝓕⁻ f`.
* `transl_toLp`: on a Schwartz function `transl` is `compSubConstCLM`.
* **`fourier_transl`**: `FT (transl τ f) = modL2 (−2πτ) (FT f)` for every `f ∈ L²(ℝ)`; **`fourierInv_transl`**:
  `FT⁻¹ (transl τ f) = modL2 (2πτ) (FT⁻¹ f)` (both: on the dense Schwartz class from the integral formula, then by
  continuity).
* **`fourier_modL2`**: `FT (modL2 τ G) = transl (τ/2π) (FT G)`; **`transl_eq_conj`**, **`modL2_eq_conj`**: the translation
  group and the modulation group are unitarily equivalent through the Fourier transform.

**What it teaches.** Plancherel says the Fourier transform is unitary; this module says it is the unitary that diagonalises
the translations: a shift in position is a phase in frequency. That is the whole content of a "translation representation":
once the wave group is a phase `e^{iτt}` in the spectral variable (module 4), one Fourier transform makes it a shift.

**What is not here.** The `2π` rescaling (module 3, `dil`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform Real

open RH.WaveSystem.TrackB (L2R transl coeFn_transl)
open RH.WaveSystem.TrackE1 (FT)

/-! ## 1. The integral formula -/

/-- **The Fourier integral of a translate**: `𝓕(f(· − τ))(ξ) = e^{−2πiτξ} 𝓕 f(ξ)`. -/
theorem fourier_comp_sub (f : ℝ → ℂ) (τ ξ : ℝ) :
    𝓕 (fun x => f (x - τ)) ξ = chr (-2 * π * τ) ξ * 𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 (volume : Measure ℝ) (innerₗ ℝ) f (-τ)) ξ
  have e : (fun x => f (x - τ)) = f ∘ fun v => v + -τ := by
    funext x
    simp only [Function.comp_apply, sub_eq_add_neg]
  rw [e]
  refine h.trans ?_
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, innerₗ_apply_apply, Real.inner_apply]
  congr 1
  unfold chr
  congr 1
  push_cast
  ring

/-- **The inverse Fourier integral of a translate**: `𝓕⁻(f(· − τ))(w) = e^{2πiτw} 𝓕⁻ f(w)`. -/
theorem fourierInv_comp_sub (f : ℝ → ℂ) (τ w : ℝ) :
    𝓕⁻ (fun x => f (x - τ)) w = chr (2 * π * τ) w * 𝓕⁻ f w := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, fourier_comp_sub]
  congr 1
  unfold chr
  congr 2
  push_cast
  ring

/-! ## 2. On Schwartz functions -/

theorem transl_toLp (τ : ℝ) (φ : SchwartzMap ℝ ℂ) :
    transl τ (φ.toLp 2) = (SchwartzMap.compSubConstCLM ℂ τ φ).toLp 2 := by
  apply Lp.ext
  filter_upwards [coeFn_transl τ (φ.toLp 2), TrackB.ae_eq_comp_sub τ (φ.coeFn_toLp 2),
    (SchwartzMap.compSubConstCLM ℂ τ φ).coeFn_toLp 2] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply]

theorem coe_compSubConst (τ : ℝ) (φ : SchwartzMap ℝ ℂ) :
    ((SchwartzMap.compSubConstCLM ℂ τ φ : SchwartzMap ℝ ℂ) : ℝ → ℂ) = fun x => φ (x - τ) := by
  funext x
  exact SchwartzMap.compSubConstCLM_apply φ τ x

theorem fourier_transl_toLp (τ : ℝ) (φ : SchwartzMap ℝ ℂ) :
    FT (transl τ (φ.toLp 2)) = modL2 (-2 * π * τ) (FT (φ.toLp 2)) := by
  rw [transl_toLp]
  have e1 : FT ((SchwartzMap.compSubConstCLM ℂ τ φ).toLp 2) =
      (𝓕 (SchwartzMap.compSubConstCLM ℂ τ φ)).toLp 2 := SchwartzMap.toLp_fourier_eq _
  have e2 : FT (φ.toLp 2) = (𝓕 φ).toLp 2 := SchwartzMap.toLp_fourier_eq φ
  rw [e1, e2]
  apply Lp.ext
  filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ τ φ)).coeFn_toLp 2,
    coeFn_modL2 (-2 * π * τ) ((𝓕 φ).toLp 2), (𝓕 φ).coeFn_toLp 2] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, coe_compSubConst, fourier_comp_sub]

theorem fourierInv_transl_toLp (τ : ℝ) (φ : SchwartzMap ℝ ℂ) :
    FT.symm (transl τ (φ.toLp 2)) = modL2 (2 * π * τ) (FT.symm (φ.toLp 2)) := by
  rw [transl_toLp]
  have e1 : FT.symm ((SchwartzMap.compSubConstCLM ℂ τ φ).toLp 2) =
      (𝓕⁻ (SchwartzMap.compSubConstCLM ℂ τ φ)).toLp 2 := SchwartzMap.toLp_fourierInv_eq _
  have e2 : FT.symm (φ.toLp 2) = (𝓕⁻ φ).toLp 2 := SchwartzMap.toLp_fourierInv_eq φ
  rw [e1, e2]
  apply Lp.ext
  filter_upwards [(𝓕⁻ (SchwartzMap.compSubConstCLM ℂ τ φ)).coeFn_toLp 2,
    coeFn_modL2 (2 * π * τ) ((𝓕⁻ φ).toLp 2), (𝓕⁻ φ).coeFn_toLp 2] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, coe_compSubConst, fourierInv_comp_sub]

/-! ## 3. On all of `L²(ℝ)` -/

theorem denseRange_schwartz : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
  SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- **The `L²` Fourier transform turns translation into modulation**: `FT (f(· − τ)) = e^{−2πiτξ} FT f`. -/
theorem fourier_transl (τ : ℝ) (f : L2R) : FT (transl τ f) = modL2 (-2 * π * τ) (FT f) := by
  have h := denseRange_schwartz.equalizer (g := fun f : L2R => FT (transl τ f))
    (h := fun f : L2R => modL2 (-2 * π * τ) (FT f))
    (FT.continuous.comp (transl τ).continuous) ((modL2 (-2 * π * τ)).continuous.comp FT.continuous)
    (funext fun φ => fourier_transl_toLp τ φ)
  exact congrFun h f

/-- **The inverse `L²` Fourier transform turns translation into modulation**: `FT⁻¹ (f(· − τ)) = e^{2πiτw} FT⁻¹ f`. -/
theorem fourierInv_transl (τ : ℝ) (f : L2R) : FT.symm (transl τ f) = modL2 (2 * π * τ) (FT.symm f) := by
  have h := denseRange_schwartz.equalizer (g := fun f : L2R => FT.symm (transl τ f))
    (h := fun f : L2R => modL2 (2 * π * τ) (FT.symm f))
    (FT.symm.continuous.comp (transl τ).continuous) ((modL2 (2 * π * τ)).continuous.comp FT.symm.continuous)
    (funext fun φ => fourierInv_transl_toLp τ φ)
  exact congrFun h f

/-- **The `L²` Fourier transform turns modulation into translation**: `FT (e^{iτ·} G) = (FT G)(· − τ/2π)`. -/
theorem fourier_modL2 (τ : ℝ) (G : L2R) : FT (modL2 τ G) = transl (τ / (2 * π)) (FT G) := by
  have h := fourierInv_transl (τ / (2 * π)) (FT G)
  rw [LinearIsometryEquiv.symm_apply_apply, show 2 * π * (τ / (2 * π)) = τ by field_simp] at h
  rw [← h, LinearIsometryEquiv.apply_symm_apply]

/-- **Translation is modulation conjugated by the Fourier transform**: `transl τ = FT⁻¹ ∘ modL2 (−2πτ) ∘ FT`. -/
theorem transl_eq_conj (τ : ℝ) (f : L2R) : transl τ f = FT.symm (modL2 (-2 * π * τ) (FT f)) := by
  rw [← fourier_transl, LinearIsometryEquiv.symm_apply_apply]

/-- **Modulation is translation conjugated by the Fourier transform**: `modL2 τ = FT⁻¹ ∘ transl (τ/2π) ∘ FT`. -/
theorem modL2_eq_conj (τ : ℝ) (G : L2R) : modL2 τ G = FT.symm (transl (τ / (2 * π)) (FT G)) := by
  rw [← fourier_modL2, LinearIsometryEquiv.symm_apply_apply]

end RH.WaveSystem.TrackF2
