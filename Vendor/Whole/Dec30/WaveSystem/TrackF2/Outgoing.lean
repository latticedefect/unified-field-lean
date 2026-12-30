import Vendor.Whole.Dec30.WaveSystem.TrackF2.Automorphic
import Vendor.Whole.Dec30.WaveSystem.TrackB.HalfLine

/-!
# Wave system, layer L3, Track F2, module 7: the outgoing representation of cusp data is the profile

**Tree hits used by name** (found-table in module 1).
* `Vendor/Nov02/LPMargin.lean` (docstring): in the cusp `u = y^{½} v(log y, τ)` turns `u'' = −(Δ − ¼)u` into `v_ττ = v_rr`; the
  wave group is translation in `r = log y`; `D₊` is data supported high in the cusp, outgoing. Here: the outgoing wave
  `v(r, τ) = κ(r − τ)` with `κ = k e^{−r/2}`, whose data is `u₀ = Ψ_P`, `u₁ = Ψ_{P₁}`, `k₁ = ½k − k′` (`velP`).
* Track D2: `tilt` (`tilt Q σ = k_Q e^{−σu}`), `tilt_smooth`, `tilt_compact`, **`fourier_tilt`** (`𝓕(tilt Q σ)(ξ) =
  ĥ_Q(σ + 2πξi)`), **`hhat_deriv`** (`∫ f′ e^{−su} = s ∫ f e^{−su}`), `continuous_k`.
* Track E1: **`eisHalf_pseis_ae`** (`eisHalf (Ψ_P − c_P·1) = (4π)^{−½} eisT P` on `t > 0`), **`phi_mul_line`**
  (`φ(½ − it) φ(½ + it) = 1`), `ae_ne_zero`; `ContinuousSpectrum.lean`: `QcL_eq`. Track B: `transl`, `coeFn_transl`,
  `DmL2`, **`mem_DmL2_orth_iff`** (the outgoing side of Track B's Lax–Phillips model on `L²(ℝ)`).
* Modules 1–6: `chr`, `sqc`, `dil`, `coeFn_dil`, `ae_comp_mul`, `gluFun_pos`, `gluFun_neg`, `coeFn_gluE`, `ae_pos`, `ae_neg`,
  `mOut_pos`, `mOut_nonpos`, `coeFn_mulU`, **`outRep`**, `outRep_wave`, `Rf_apply`, `specA_ae`, `energyData`.
* Mathlib: `SchwartzMap.toLp_fourierInv_eq`, `SchwartzMap.fourierInv_coe`, `Real.fourierInv_eq_fourier_neg`,
  `Filter.EventuallyEq.deriv_eq`.

**Here.**
* `velP P`: the profile `k₁ = ½k − k′`; **`hhat_velP`**: `ĥ_{P₁}(s) = (½ − s) ĥ_P(s)`; `tilt (velP P) ½ = −κ_P′`
  (`tilt_velP`), with `κ_P = tilt P ½ = k e^{−u/2}`.
* `outData P = energyData P (velP P)`: the spectral energy data of the outgoing cusp wave (`u₀ = Ψ_P − c_P·1`,
  `u₁ = Ψ_{P₁} − c_{P₁}·1`).
* **`outRep_outData`**: `outRep (outData P) = −i · κ_{P₁} = i · κ_P′` in `L²(ℝ)`. The constants `(4π)^{−½}` (E1), `1/√2`
  (gluing) and `√(2π)` (dilation) multiply to `1/2` against the `2` of `|a − ib| + |a + ib|`: nothing is left over.
* **`outRep_outData_support`**: if `k_P = 0` on `(−∞, r)` then `outRep (outData P) = 0` a.e. on `(−∞, r)`;
  **`outRep_wave_outData_support`**: after time `τ` it vanishes on `(−∞, r + τ)`: outgoing data moves out.
* **`outRep_mem_Dp`**: for `k_P = 0` on `(−∞, 0)` (data in `y ≥ 1`) and `τ ≥ 0`, `outRep (wave τ (outData P)) ∈ DmL2ᗮ`, the
  outgoing subspace of Track B's model `L²(ℝ)` with translations.
* **`norm_sq_outData`**: `‖outData P‖² = ∫ |k₁(u)|² e^{−u} du`, so with module 6 the automorphic energy
  `⟪u₀, (Δ − ¼)u₀⟫ + ‖u₁‖²` of outgoing cusp data equals the one-dimensional energy of its profile.

**What it teaches.** In the glued spectral coordinate `G` the outgoing cusp wave is not supported on a half line: `G(s)` for
`s > 0` carries the scattering phase `φ(½ − is)`. Multiplying it away on `s > 0` (that is `mOut`) leaves `2βs ĥ_P(½ − is)` on
the whole line, the Fourier transform of `κ_P′`; so the outgoing translation representation of cusp data is the profile itself
(differentiated once, as energy requires), and its support is where the data sits in `log y`. The phase that had to be removed
is `φ`, the ratio of the cusp exponents `y^s` and `y^{1−s}`: in the translation picture `ζ` enters only through the scattering
operator `outRep ∘ inRep⁻¹` (module 5).

**What is not here.** `D₊` as the closed span of all outgoing data in `En` and its orthogonality to `D₋` (L5). The incoming
cusp data is module 8 (`Incoming.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology Real FourierTransform

open RH.WaveSystem.TrackB (L2R transl coeFn_transl)
open RH.WaveSystem.TrackE1 (L2p Hc QcL eisHalf FT irt2)
open RH.WaveSystem (Profile hhat eisT)

/-! ## 1. The velocity profile of an outgoing cusp wave -/

/-- **The velocity profile** `k₁ = ½k − k′`: for `u₀ = y^{½} κ(log y)` the outgoing wave `y^{½} κ(log y − τ)` has
`u₁ = −y^{½} κ′(log y) = k₁(log y)`. -/
def velP (P : Profile) : Profile where
  k u := (1 / 2 : ℂ) * P.k u - deriv P.k u
  smooth := (contDiff_const.mul P.smooth).sub (contDiff_infty_iff_deriv.mp P.smooth).2
  compact := (P.compact.mul_left).sub P.compact.deriv

theorem velP_k (P : Profile) (u : ℝ) : (velP P).k u = (1 / 2 : ℂ) * P.k u - deriv P.k u := rfl

/-- **`ĥ_{P₁}(s) = (½ − s) ĥ_P(s)`.** -/
theorem hhat_velP (P : Profile) (s : ℂ) : hhat (velP P) s = (1 / 2 - s) * hhat P s := by
  have one_le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have d := TrackD2.hhat_deriv (P.smooth.of_le one_le) P.compact s
  have hce : Continuous fun u : ℝ => cexp (-(s * u)) := by fun_prop
  have i0 : Integrable fun u : ℝ => P.k u * cexp (-(s * u)) :=
    ((TrackD2.continuous_k P).mul hce).integrable_of_hasCompactSupport P.compact.mul_right
  have i1 : Integrable fun u : ℝ => deriv P.k u * cexp (-(s * u)) :=
    ((contDiff_infty_iff_deriv.mp P.smooth).2.continuous.mul hce).integrable_of_hasCompactSupport
      P.compact.deriv.mul_right
  have e : hhat (velP P) s = (1 / 2 : ℂ) * (∫ u : ℝ, P.k u * cexp (-(s * u))) -
      ∫ u : ℝ, deriv P.k u * cexp (-(s * u)) := by
    rw [← integral_const_mul, ← integral_sub (i0.const_mul _) i1]
    unfold hhat
    congr 1
    ext u
    rw [velP_k]
    ring
  rw [e, d]
  unfold hhat
  ring

theorem velP_k_eq_zero {P : Profile} {r : ℝ} (h : ∀ u < r, P.k u = 0) {u : ℝ} (hu : u < r) : (velP P).k u = 0 := by
  have hd : deriv P.k u = 0 := by
    have hev : P.k =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hu] with v hv using h v hv
    rw [hev.deriv_eq, deriv_const]
  rw [velP_k, h u hu, hd]
  ring

/-- **`κ_{P₁} = −κ_P′`**: `(d/du)(k(u) e^{−u/2}) = −(½k − k′)(u) e^{−u/2}`. -/
theorem hasDerivAt_tilt_half (P : Profile) (u : ℝ) :
    HasDerivAt (TrackD2.tilt P (1 / 2)) (-(TrackD2.tilt (velP P) (1 / 2) u)) u := by
  have hk : HasDerivAt P.k (deriv P.k u) u := ((P.smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have h1 : HasDerivAt (fun w : ℂ => -(((1 / 2 : ℝ) : ℂ) * w)) (-(((1 / 2 : ℝ) : ℂ) * 1)) (u : ℂ) :=
    ((hasDerivAt_id' (u : ℂ)).const_mul ((1 / 2 : ℝ) : ℂ)).neg
  have he : HasDerivAt (fun y : ℝ => cexp (-(((1 / 2 : ℝ) : ℂ) * (y : ℂ))))
      (cexp (-(((1 / 2 : ℝ) : ℂ) * (u : ℂ))) * (-(((1 / 2 : ℝ) : ℂ) * 1))) u :=
    h1.cexp.comp_ofReal
  have h := hk.mul he
  have e : -(TrackD2.tilt (velP P) (1 / 2) u) = deriv P.k u * cexp (-(((1 / 2 : ℝ) : ℂ) * (u : ℂ))) +
      P.k u * (cexp (-(((1 / 2 : ℝ) : ℂ) * (u : ℂ))) * (-(((1 / 2 : ℝ) : ℂ) * 1))) := by
    simp only [TrackD2.tilt, velP_k]
    push_cast
    ring
  rw [e]
  exact h

theorem tilt_velP (P : Profile) : TrackD2.tilt (velP P) (1 / 2) = fun u => -deriv (TrackD2.tilt P (1 / 2)) u := by
  funext u
  rw [(hasDerivAt_tilt_half P u).deriv, neg_neg]

/-! ## 2. The profile as a Schwartz function and its inverse Fourier transform -/

/-- `κ_Q = k_Q e^{−u/2}` as a Schwartz function. -/
def kapS (Q : Profile) : SchwartzMap ℝ ℂ := (TrackD2.tilt_compact Q (1 / 2)).toSchwartzMap (TrackD2.tilt_smooth Q (1 / 2))

theorem coe_kapS (Q : Profile) : (kapS Q : ℝ → ℂ) = TrackD2.tilt Q (1 / 2) := rfl

/-- `𝓕⁻ κ_Q (x) = ĥ_Q(½ − 2πx i)`. -/
theorem fourierInv_kapS (Q : Profile) (x : ℝ) : 𝓕⁻ (kapS Q) x = hhat Q (1 / 2 - ((2 * π * x : ℝ) : ℂ) * I) := by
  rw [SchwartzMap.fourierInv_coe, coe_kapS, Real.fourierInv_eq_fourier_neg, TrackD2.fourier_tilt]
  congr 1
  push_cast
  ring

/-! ## 3. The outgoing representation of the cusp data -/

/-- **The outgoing cusp data** in spectral coordinates: `u₀ = Ψ_P − c_P·1`, `u₁ = Ψ_{P₁} − c_{P₁}·1`. -/
def outData (P : Profile) : En := energyData P (velP P)

theorem eisHalf_QcL_ae (P : Profile) :
    (eisHalf (QcL P) : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun t => ((Real.sqrt (4 * π))⁻¹ : ℂ) * eisT P t := by
  rw [RH.WaveSystem.QcL_eq]
  exact TrackE1.eisHalf_pseis_ae P

/-- `√(2π) · (1/√2) · (4π)^{−½} · 2 = 1`. -/
theorem const_one : sqc (2 * π) * irt2 * ((Real.sqrt (4 * π))⁻¹ : ℂ) * 2 = 1 := by
  have h4 : Real.sqrt (4 * π) = Real.sqrt 2 * Real.sqrt (2 * π) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : Real.sqrt (2 * π) * (Real.sqrt 2)⁻¹ * (Real.sqrt (4 * π))⁻¹ * 2 = 1 := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsp : Real.sqrt (2 * π) ≠ 0 := by positivity
    rw [h4]
    field_simp
    linarith
  rw [sqc, irt2]
  have hc : (((Real.sqrt (2 * π) * (Real.sqrt 2)⁻¹ * (Real.sqrt (4 * π))⁻¹ * 2 : ℝ)) : ℂ) = 1 := by
    rw [hr, Complex.ofReal_one]
  rw [← hc]
  push_cast
  ring

theorem coeFn_MOut (G : L2R) : (MOut G : ℝ → ℂ) =ᵐ[volume] fun s => mOut s * G s :=
  coeFn_mulU mOut measurable_mOut norm_mOut G

/-- **In the outgoing coordinate, dilated, the cusp data is `−i 𝓕⁻ κ_{P₁}`.** -/
theorem dil_MOut_outData (P : Profile) :
    dil (2 * π) Real.two_pi_pos (MOut (gluE (outData P))) = (-I) • FT.symm ((kapS (velP P)).toLp 2) := by
  have eS : FT.symm ((kapS (velP P)).toLp 2) = (𝓕⁻ (kapS (velP P))).toLp 2 := SchwartzMap.toLp_fourierInv_eq _
  rw [eS]
  have hC := const_one
  apply Lp.ext
  filter_upwards [coeFn_dil Real.two_pi_pos (MOut (gluE (outData P))),
    ae_comp_mul Real.two_pi_pos (coeFn_MOut (gluE (outData P))),
    ae_comp_mul Real.two_pi_pos (coeFn_gluE (outData P)),
    ae_comp_mul Real.two_pi_pos (ae_pos (specA_ae P)), ae_comp_mul Real.two_pi_pos (ae_pos (eisHalf_QcL_ae P)),
    ae_comp_mul Real.two_pi_pos (ae_pos (eisHalf_QcL_ae (velP P))),
    ae_comp_mul Real.two_pi_pos (ae_neg (specA_ae P)), ae_comp_mul Real.two_pi_pos (ae_neg (eisHalf_QcL_ae P)),
    ae_comp_mul Real.two_pi_pos (ae_neg (eisHalf_QcL_ae (velP P))), ae_comp_mul Real.two_pi_pos TrackE1.ae_ne_zero,
    Lp.coeFn_smul (-I) ((𝓕⁻ (kapS (velP P))).toLp 2), (𝓕⁻ (kapS (velP P))).coeFn_toLp 2]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h1, h2, h3, h11, Pi.smul_apply, h12, fourierInv_kapS, smul_eq_mul]
  change sqc (2 * π) * (mOut (2 * π * x) * (irt2 * gluFun (specA P) (eisHalf (QcL (velP P))) (2 * π * x))) = _
  set s : ℝ := 2 * π * x with hs
  set β : ℂ := ((Real.sqrt (4 * π))⁻¹ : ℂ) with hβ
  rcases lt_or_gt_of_ne h10 with hneg | hpos
  · rw [gluFun_neg _ _ hneg, h7 hneg, h8 hneg, h9 hneg, mOut_nonpos hneg.le]
    simp only [eisT, hhat_velP, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    set hp := hhat P (1 / 2 + (s : ℂ) * I)
    set hm := hhat P (1 / 2 - (s : ℂ) * I)
    set φp := RH.Paths.Scattering.phi (1 / 2 + (s : ℂ) * I)
    linear_combination (sqc (2 * π) * irt2 * β * s * φp * hp - sqc (2 * π) * irt2 * β * s * hm + s * hm) * I_sq +
      (s * hm) * hC
  · rw [gluFun_pos _ _ hpos, h4 hpos, h5 hpos, h6 hpos, mOut_pos hpos]
    simp only [eisT, hhat_velP]
    set hp := hhat P (1 / 2 + (s : ℂ) * I)
    set hm := hhat P (1 / 2 - (s : ℂ) * I)
    set φm := RH.Paths.Scattering.phi (1 / 2 - (s : ℂ) * I)
    set φp := RH.Paths.Scattering.phi (1 / 2 + (s : ℂ) * I)
    have hφ : φm * φp = 1 := TrackE1.phi_mul_line s
    linear_combination (sqc (2 * π) * irt2 * β * φp * s * hp - sqc (2 * π) * irt2 * β * s * hm * φp * φm + s * hm) *
      I_sq + (s * hm * φp * φm) * hC + (s * hm) * hφ

/-- **The outgoing translation representation of cusp data is the profile**: `outRep (outData P) = −i κ_{P₁}`, with
`κ_{P₁} = (½k − k′) e^{−u/2} = −κ_P′`. -/
theorem outRep_outData (P : Profile) : outRep (outData P) = (-I) • (kapS (velP P)).toLp 2 volume := by
  rw [outRep_apply, Rf_apply, dil_MOut_outData, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply]

/-! ## 4. Support: outgoing data moves out -/

/-- **Data whose profile vanishes below `r` has outgoing representation vanishing below `r`.** -/
theorem outRep_outData_support {P : Profile} {r : ℝ} (h : ∀ u < r, P.k u = 0) :
    ∀ᵐ u ∂(volume : Measure ℝ), u < r → outRep (outData P) u = 0 := by
  rw [outRep_outData]
  filter_upwards [Lp.coeFn_smul (-I) ((kapS (velP P)).toLp 2 volume), (kapS (velP P)).coeFn_toLp 2 volume] with u h1 h2 hu
  rw [h1, Pi.smul_apply, h2, coe_kapS]
  simp only [TrackD2.tilt, velP_k_eq_zero h hu, zero_mul, smul_zero]

theorem transl_support {f : L2R} {r : ℝ} (hf : ∀ᵐ u ∂(volume : Measure ℝ), u < r → f u = 0) (τ : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), u < r + τ → transl τ f u = 0 := by
  filter_upwards [coeFn_transl τ f, TrackB.ae_comp_sub τ hf] with u h1 h2 hu
  rw [h1]
  exact h2 (by linarith)

/-- **After time `τ` the outgoing cusp data vanishes below `r + τ`.** -/
theorem outRep_wave_outData_support {P : Profile} {r : ℝ} (h : ∀ u < r, P.k u = 0) (τ : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), u < r + τ → outRep (wave τ (outData P)) u = 0 := by
  rw [outRep_wave]
  exact transl_support (outRep_outData_support h) τ

/-- **Outgoing cusp data lies in the outgoing subspace of Track B's model**: for `k_P = 0` on `(−∞, 0)` and `τ ≥ 0`,
`outRep (wave τ (outData P)) ∈ DmL2ᗮ`. -/
theorem outRep_mem_Dp {P : Profile} (h : ∀ u < 0, P.k u = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    outRep (wave τ (outData P)) ∈ TrackB.DmL2ᗮ := by
  rw [TrackB.mem_DmL2_orth_iff]
  filter_upwards [outRep_wave_outData_support h τ] with u hu hu0
  exact hu (by linarith)

/-! ## 5. The energy of outgoing cusp data -/

/-- **`‖outData P‖² = ∫ |k₁(u)|² e^{−u} du`**: the energy of the outgoing data is the `L²` norm of its profile. -/
theorem norm_sq_outData (P : Profile) : ‖outData P‖ ^ 2 = ∫ u, ‖TrackD2.tilt (velP P) (1 / 2) u‖ ^ 2 := by
  rw [← LinearIsometryEquiv.norm_map outRep, outRep_outData, norm_smul, norm_neg, Complex.norm_I, one_mul,
    TrackE1.norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [(kapS (velP P)).coeFn_toLp 2 volume] with u hu
  rw [hu, coe_kapS]

/-- **The automorphic energy of outgoing cusp data is the energy of its profile**:
`Re⟪u₀, Δu₀⟫ − ¼‖u₀‖² + ‖u₁‖² = ∫ |k₁(u)|² e^{−u} du`. -/
theorem energy_outData (P : Profile) :
    (inner ℂ (QcL P) (QcL P.lap)).re - 1 / 4 * ‖QcL P‖ ^ 2 + ‖QcL (velP P)‖ ^ 2 =
      ∫ u, ‖TrackD2.tilt (velP P) (1 / 2) u‖ ^ 2 := by
  rw [← norm_sq_energyData, ← norm_sq_outData]
  rfl

end RH.WaveSystem.TrackF2
