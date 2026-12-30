import Vendor.Whole.Dec30.WaveSystem.TrackE1.Transform

/-!
# Layer 2c, Track E1, module 5: the transforms `t ↦ ĥ(½ + it)` are dense in `L²(ℝ)`

**Tree hits used by name.**
* `RH.WaveSystem.TrackD2.fourier_tilt` (`TrackD2/Parseval.lean`): `𝓕(k e^{−σ·})(ξ) = ĥ(σ + 2πξ i)`;
  `TrackD2.tilt`, `tilt_smooth`, `tilt_compact` (`TrackD2/Transform.lean`).
* Module 4: `hL`, `memLp_hL`, `hL_add`, `hL_smul`, `L2`. Module 1: the vector space of profiles.
* Mathlib: **`Lp.fourierTransformₗᵢ`** (the unitary Fourier transform of `L²(ℝ)`), **`SchwartzMap.toLp_fourier_eq`**
  (it agrees with the Fourier integral on Schwartz functions), `SchwartzMap.fourier_coe`, `SchwartzMap.coeFn_toLp`,
  `HasCompactSupport.toSchwartzMap`, **`ae_eq_zero_of_integral_contDiff_smul_eq_zero`** (the fundamental lemma, as in
  `TrackD1/Orthogonal.lean`), `Measure.integral_comp_inv_mul_left`, `Submodule.topologicalClosure_eq_top_iff`.

**Here.**
* **`AL : Profile →ₗ[ℂ] L2`**, `P ↦` the class of `t ↦ ĥ_P(½ + it)`.
* `dilate Q` (`k(v) ↦ k(v/2π)`) and **`hhat_dilate`**: `ĥ_{dilate Q}(s) = 2π ĥ_Q(2πs)`; so **`hL_dilate`**:
  `ĥ_{dilate Q}(½ + iξ) = 2π 𝓕(k_Q e^{−π·})(ξ)`.
* `testQ ψ`: the profile `ψ(u) e^{πu}` of a real test function `ψ`, with `tilt (testQ ψ) π = ψ`.
* **`AL_dilate_testQ`**: `AL (dilate (testQ ψ)) = 2π · 𝓕(ψ)` in `L²(ℝ)`.
* **`orth_range_AL`**: `(range AL)ᗮ = ⊥` (if `G ⊥ ĥ(½ + i·)` for every profile, then `𝓕⁻¹G` integrates to zero against
  every test function, so it vanishes); **`closure_range_AL`**, **`denseRange_AL`**.

**What it teaches.** On the critical line the Mellin transforms of the profiles are, after the substitution `t = 2πξ`, the
Fourier transforms of the smooth compactly supported functions; Plancherel makes the Fourier transform unitary, and the test
functions are dense, so nothing in `L²(ℝ)` is orthogonal to all of them. This is the reason the Eisenstein transform will
fill out the whole space allowed by the functional equation (module 6).

**What is not here.** The reflection `J`, the symmetric subspace and the range of the transform (module 6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set Filter
open RH.WaveSystem (Profile hhat eisT)
open scoped ComplexConjugate Topology Real ContDiff FourierTransform

/-! ## 1. The line transform as a linear map into `L²(ℝ)` -/

theorem AL_add_aux (P Q : Profile) :
    (memLp_hL (P + Q)).toLp (hL (P + Q)) = (memLp_hL P).toLp (hL P) + (memLp_hL Q).toLp (hL Q) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_hL (P + Q)).coeFn_toLp, (memLp_hL P).coeFn_toLp, (memLp_hL Q).coeFn_toLp,
    Lp.coeFn_add ((memLp_hL P).toLp (hL P)) ((memLp_hL Q).toLp (hL Q))] with t h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, hL_add]

theorem AL_smul_aux (c : ℂ) (P : Profile) :
    (memLp_hL (c • P)).toLp (hL (c • P)) = c • (memLp_hL P).toLp (hL P) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_hL (c • P)).coeFn_toLp, (memLp_hL P).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_hL P).toLp (hL P))] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, hL_smul, smul_eq_mul]

/-- **The line transform**: `P ↦` the class of `t ↦ ĥ_P(½ + it)` in `L²(ℝ, dt)`. -/
def AL : Profile →ₗ[ℂ] L2 where
  toFun P := (memLp_hL P).toLp (hL P)
  map_add' := AL_add_aux
  map_smul' := AL_smul_aux

theorem AL_ae (P : Profile) : (AL P : ℝ → ℂ) =ᵐ[volume] hL P := (memLp_hL P).coeFn_toLp

/-! ## 2. Dilation, and the line transform as a Fourier transform -/

/-- `k(v) ↦ k(v/2π)`. -/
def dilate (Q : Profile) : Profile where
  k v := Q.k ((2 * π)⁻¹ * v)
  smooth := Q.smooth.comp (contDiff_const.mul contDiff_id)
  compact := Q.compact.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π)⁻¹ (by positivity))

/-- **`ĥ_{dilate Q}(s) = 2π ĥ_Q(2πs)`.** -/
theorem hhat_dilate (Q : Profile) (s : ℂ) : hhat (dilate Q) s = (2 * π : ℂ) * hhat Q (2 * π * s) := by
  have hc := Measure.integral_comp_inv_mul_left (fun y : ℝ => Q.k y * cexp (-((2 * π * s) * (y : ℂ)))) (2 * π)
  have hpos : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos hpos] at hc
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold hhat
  have e : ∀ x : ℝ, (dilate Q).k x * cexp (-(s * x)) =
      Q.k ((2 * π)⁻¹ * x) * cexp (-((2 * π * s) * (((2 * π)⁻¹ * x : ℝ) : ℂ))) := by
    intro x
    simp only [dilate]
    rw [show (2 * π * s) * (((2 * π)⁻¹ * x : ℝ) : ℂ) = s * x by push_cast; field_simp]
  simp_rw [e]
  rw [hc, Complex.real_smul]
  push_cast
  ring

/-- **On the critical line, the transform of a dilated profile is a Fourier transform**:
`ĥ_{dilate Q}(½ + iξ) = 2π 𝓕(k_Q e^{−π·})(ξ)`. -/
theorem hL_dilate (Q : Profile) (ξ : ℝ) : hL (dilate Q) ξ = (2 * π : ℂ) * 𝓕 (TrackD2.tilt Q π) ξ := by
  rw [TrackD2.fourier_tilt, hL, hhat_dilate]
  congr 2
  push_cast
  ring

/-- **The profile of a real test function**: `ψ(u) e^{πu}`. -/
def testQ (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : Profile where
  k u := (ψ u : ℂ) * cexp ((π : ℂ) * u)
  smooth := (Complex.ofRealCLM.contDiff.comp hψ).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  compact := (hc.comp_left Complex.ofReal_zero).mul_right

theorem tilt_testQ (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    TrackD2.tilt (testQ ψ hψ hc) π = fun u => (ψ u : ℂ) := by
  funext u
  simp only [TrackD2.tilt, testQ]
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- The Schwartz map of `k_Q e^{−π·}`. -/
def tiltS (Q : Profile) : SchwartzMap ℝ ℂ := (TrackD2.tilt_compact Q π).toSchwartzMap (TrackD2.tilt_smooth Q π)

theorem coe_tiltS (Q : Profile) : (tiltS Q : ℝ → ℂ) = TrackD2.tilt Q π := rfl

/-- The unitary Fourier transform of `L²(ℝ)`. -/
abbrev FT : L2 ≃ₗᵢ[ℂ] L2 := Lp.fourierTransformₗᵢ ℝ ℂ

/-- **`AL (dilate Q) = 2π · 𝓕(k_Q e^{−π·})` in `L²(ℝ)`.** -/
theorem AL_dilate (Q : Profile) : AL (dilate Q) = (2 * π : ℂ) • FT ((tiltS Q).toLp 2) := by
  have e : FT ((tiltS Q).toLp 2) = (𝓕 (tiltS Q)).toLp 2 := SchwartzMap.toLp_fourier_eq (tiltS Q)
  rw [e]
  refine Lp.ext ?_
  filter_upwards [AL_ae (dilate Q), Lp.coeFn_smul (2 * π : ℂ) ((𝓕 (tiltS Q)).toLp 2),
    (𝓕 (tiltS Q)).coeFn_toLp 2] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, SchwartzMap.fourier_coe, coe_tiltS, hL_dilate, smul_eq_mul]

/-! ## 3. Density -/

/-- **Nothing in `L²(ℝ)` is orthogonal to every `t ↦ ĥ_P(½ + it)`.** -/
theorem orth_range_AL : (LinearMap.range AL)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro G hG
  have h1 : ∀ P : Profile, inner ℂ (AL P) G = 0 := fun P =>
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self AL P) hG
  set Hf : L2 := FT.symm G with hHf
  have h2 : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ u, ψ u • (Hf : ℝ → ℂ) u = 0 := by
    intro ψ hψ hc
    set Q := testQ ψ hψ hc with hQ
    have h3 := h1 (dilate Q)
    rw [AL_dilate, inner_smul_left] at h3
    have h4 : inner ℂ (FT ((tiltS Q).toLp 2)) G = inner ℂ ((tiltS Q).toLp 2) Hf := by
      have h := FT.inner_map_map ((tiltS Q).toLp 2) Hf
      rw [hHf, LinearIsometryEquiv.apply_symm_apply] at h
      exact h
    have hne : (starRingEnd ℂ) (2 * π : ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    have h5 : inner ℂ ((tiltS Q).toLp 2) Hf = 0 := by
      rw [← h4]
      exact (mul_eq_zero.1 h3).resolve_left hne
    rw [L2.inner_def] at h5
    rw [← h5]
    refine integral_congr_ae ?_
    filter_upwards [(tiltS Q).coeFn_toLp 2] with u hu
    rw [hu, coe_tiltS, hQ, tilt_testQ, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have h6 : ∀ᵐ u ∂(volume : Measure ℝ), (Hf : ℝ → ℂ) u = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp Hf).locallyIntegrable (by norm_num)) h2
  have h7 : Hf = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 h6
  calc G = FT Hf := by rw [hHf, LinearIsometryEquiv.apply_symm_apply]
    _ = 0 := by rw [h7, map_zero]

theorem closure_range_AL : (LinearMap.range AL).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.2 orth_range_AL

/-- **The transforms `t ↦ ĥ_P(½ + it)` are dense in `L²(ℝ, dt)`.** -/
theorem denseRange_AL : DenseRange AL := by
  have h := Submodule.dense_iff_topologicalClosure_eq_top.2 closure_range_AL
  rwa [LinearMap.coe_range] at h

end RH.WaveSystem.TrackE1
