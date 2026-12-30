import Vendor.Whole.Dec30.WaveSystem.TrackF2.Outgoing

/-!
# Wave system, layer L3, Track F2, module 8: incoming cusp data, and the scattering operator acting on profiles

**Tree hits used by name** (found-table in module 1).
* Track D2: `tilt`, `tilt_smooth`, `tilt_compact`, **`fourier_tilt`**. Track E1: `phi_mul_line`, `ae_ne_zero`. Track B:
  `transl`, `coeFn_transl`, `ae_comp_sub`, `DmL2`, **`mem_DmL2`** (the incoming subspace of Track B's model).
* Modules 1–7: `sqc`, `dil`, `coeFn_dil`, `ae_comp_mul`, `gluFun_pos`, `gluFun_neg`, `coeFn_gluE`, `ae_pos`, `ae_neg`,
  `mIn`, `mIn_nonpos`, `MIn`, `coeFn_mulU`, **`inRep`**, `inRep_wave`, **`outRep_eq_scat`**, `Rf_apply`, `specA_ae`,
  `velP`, `hhat_velP`, `velP_k_eq_zero`, `eisHalf_QcL_ae`, `const_one`.
* Mathlib: `SchwartzMap.toLp_fourierInv_eq`, `SchwartzMap.fourierInv_coe`, `Real.fourierInv_eq_fourier_comp_neg`.

**Here.** The incoming cusp wave `v(r, τ) = κ(r + τ)` has data `u₀ = Ψ_P`, `u₁ = −Ψ_{P₁}`.
* `inData P = (t û₀, −v̂_{P₁})`; `kapRS Q`: the Schwartz function `u ↦ κ_Q(−u)`, with `𝓕⁻(κ_Q(−·)) = 𝓕 κ_Q`.
* **`inRep_inData`**: `inRep (inData P) = i · κ_{P₁}(−u)`: the incoming representation of incoming cusp data is the reflected
  profile, phase-free (on `s < 0` the factor `−φ(½ − is)` of `mIn` cancels the phase of `G`).
* **`inRep_inData_support`**, **`inRep_wave_inData_support`**: for `k_P = 0` on `(−∞, r)`, `inRep (wave τ (inData P))`
  vanishes on `(τ − r, ∞)`; **`inRep_mem_Dm`**: for `r = 0` and `τ ≤ 0` it lies in `DmL2`, Track B's incoming subspace.
* **`outRep_inData`**: `outRep (inData P) = scat (i · κ_{P₁}(−·))`: the outgoing representation of incoming cusp data is
  the scattering operator `Rf ∘ φ(½ + i·) ∘ Rf⁻¹` applied to its profile. This is the input of L5: what comes in along the
  cusp as `κ` goes out as `scat κ`, and `scat` is multiplication by `φ(½ + it)` in the spectral variable.

**What it teaches.** Incoming and outgoing cusp data each have a phase-free translation representation, the profile itself
(reflected for incoming), and the two representations of one and the same datum differ by exactly `φ(½ + it)`. So the whole
arithmetic content of the continuous spectrum, `φ = ξ(2s − 1)/ξ(2s)` on the critical line, sits in one unitary
multiplication operator between two copies of `L²(ℝ)`, while the dynamics on both sides is free translation.

**What is not here.** `D±` as closed subspaces of `En` and `D₊ ⊥ D₋` (L5); Paley–Wiener (that `scat` is an inner function in
the upper half-plane).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology Real FourierTransform

open RH.WaveSystem.TrackB (L2R transl coeFn_transl)
open RH.WaveSystem.TrackE1 (L2p Hc QcL eisHalf FT irt2)
open RH.WaveSystem (Profile hhat eisT)

/-- `u ↦ κ_Q(−u)`. -/
def kapR (Q : Profile) (u : ℝ) : ℂ := TrackD2.tilt Q (1 / 2) (-u)

/-- `κ_Q(−·)` as a Schwartz function. -/
def kapRS (Q : Profile) : SchwartzMap ℝ ℂ :=
  HasCompactSupport.toSchwartzMap (f := kapR Q) ((TrackD2.tilt_compact Q (1 / 2)).comp_homeomorph (Homeomorph.neg ℝ))
    ((TrackD2.tilt_smooth Q (1 / 2)).comp contDiff_neg)

theorem coe_kapRS (Q : Profile) : (kapRS Q : ℝ → ℂ) = kapR Q := rfl

/-- `𝓕⁻(κ_Q(−·))(x) = 𝓕 κ_Q(x) = ĥ_Q(½ + 2πx i)`. -/
theorem fourierInv_kapRS (Q : Profile) (x : ℝ) : 𝓕⁻ (kapRS Q) x = hhat Q (1 / 2 + ((2 * π * x : ℝ) : ℂ) * I) := by
  rw [SchwartzMap.fourierInv_coe, coe_kapRS, Real.fourierInv_eq_fourier_comp_neg]
  have e : (fun y => kapR Q (-y)) = TrackD2.tilt Q (1 / 2) := by
    funext y
    rw [kapR, neg_neg]
  rw [e, TrackD2.fourier_tilt]
  congr 1
  push_cast
  ring

/-- **The incoming cusp data** in spectral coordinates: `u₀ = Ψ_P − c_P·1`, `u₁ = −(Ψ_{P₁} − c_{P₁}·1)`. -/
def inData (P : Profile) : En := WithLp.toLp 2 (specA P, -(eisHalf (QcL (velP P))))

theorem coeFn_MIn (G : L2R) : (MIn G : ℝ → ℂ) =ᵐ[volume] fun s => mIn s * G s :=
  coeFn_mulU mIn measurable_mIn norm_mIn G

theorem negEis_ae (Q : Profile) :
    (-(eisHalf (QcL Q)) : L2p) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun t => -(((Real.sqrt (4 * π))⁻¹ : ℂ) * eisT Q t) := by
  filter_upwards [Lp.coeFn_neg (eisHalf (QcL Q)), eisHalf_QcL_ae Q] with t h1 h2
  rw [h1, Pi.neg_apply, h2]

/-- **In the incoming coordinate, dilated, the incoming cusp data is `i 𝓕⁻(κ_{P₁}(−·))`.** -/
theorem dil_MIn_inData (P : Profile) :
    dil (2 * π) Real.two_pi_pos (MIn (gluE (inData P))) = I • FT.symm ((kapRS (velP P)).toLp 2) := by
  have eS : FT.symm ((kapRS (velP P)).toLp 2) = (𝓕⁻ (kapRS (velP P))).toLp 2 := SchwartzMap.toLp_fourierInv_eq _
  rw [eS]
  have hC := const_one
  apply Lp.ext
  filter_upwards [coeFn_dil Real.two_pi_pos (MIn (gluE (inData P))),
    ae_comp_mul Real.two_pi_pos (coeFn_MIn (gluE (inData P))),
    ae_comp_mul Real.two_pi_pos (coeFn_gluE (inData P)),
    ae_comp_mul Real.two_pi_pos (ae_pos (specA_ae P)), ae_comp_mul Real.two_pi_pos (ae_pos (eisHalf_QcL_ae P)),
    ae_comp_mul Real.two_pi_pos (ae_pos (negEis_ae (velP P))),
    ae_comp_mul Real.two_pi_pos (ae_neg (specA_ae P)), ae_comp_mul Real.two_pi_pos (ae_neg (eisHalf_QcL_ae P)),
    ae_comp_mul Real.two_pi_pos (ae_neg (negEis_ae (velP P))), ae_comp_mul Real.two_pi_pos TrackE1.ae_ne_zero,
    Lp.coeFn_smul I ((𝓕⁻ (kapRS (velP P))).toLp 2), (𝓕⁻ (kapRS (velP P))).coeFn_toLp 2]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h1, h2, h3, h11, Pi.smul_apply, h12, fourierInv_kapRS, smul_eq_mul]
  change sqc (2 * π) * (mIn (2 * π * x) * (irt2 * gluFun (specA P) (-(eisHalf (QcL (velP P)))) (2 * π * x))) = _
  set s : ℝ := 2 * π * x with hs
  set β : ℂ := ((Real.sqrt (4 * π))⁻¹ : ℂ) with hβ
  rcases lt_or_gt_of_ne h10 with hneg | hpos
  · rw [gluFun_neg _ _ hneg, h7 hneg, h8 hneg, h9 hneg, mIn_nonpos hneg]
    simp only [eisT, hhat_velP, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    set hp := hhat P (1 / 2 + (s : ℂ) * I)
    set hm := hhat P (1 / 2 - (s : ℂ) * I)
    set φm := RH.Paths.Scattering.phi (1 / 2 - (s : ℂ) * I)
    set φp := RH.Paths.Scattering.phi (1 / 2 + (s : ℂ) * I)
    have hφ : φm * φp = 1 := TrackE1.phi_mul_line s
    linear_combination (sqc (2 * π) * irt2 * β * φm * s * hm - sqc (2 * π) * irt2 * β * φm * φp * s * hp + s * hp) *
      I_sq + (φm * φp * s * hp) * hC + (s * hp) * hφ
  · rw [gluFun_pos _ _ hpos, h4 hpos, h5 hpos, h6 hpos, mIn, if_pos hpos]
    simp only [eisT, hhat_velP]
    set hp := hhat P (1 / 2 + (s : ℂ) * I)
    set hm := hhat P (1 / 2 - (s : ℂ) * I)
    set φm := RH.Paths.Scattering.phi (1 / 2 - (s : ℂ) * I)
    linear_combination (sqc (2 * π) * irt2 * β * s * φm * hm - sqc (2 * π) * irt2 * β * s * hp + s * hp) * I_sq +
      (s * hp) * hC

/-- **The incoming translation representation of incoming cusp data is the reflected profile**:
`inRep (inData P) = i · κ_{P₁}(−·)`. -/
theorem inRep_inData (P : Profile) : inRep (inData P) = I • (kapRS (velP P)).toLp 2 volume := by
  rw [inRep_apply, Rf_apply, dil_MIn_inData, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply]

/-- **The outgoing representation of incoming cusp data is the scattering operator applied to its profile.** -/
theorem outRep_inData (P : Profile) : outRep (inData P) = scat (I • (kapRS (velP P)).toLp 2 volume) := by
  rw [outRep_eq_scat, inRep_inData]

/-! ## Support: incoming data comes in -/

/-- **Data whose profile vanishes below `r` has incoming representation vanishing above `−r`.** -/
theorem inRep_inData_support {P : Profile} {r : ℝ} (h : ∀ u < r, P.k u = 0) :
    ∀ᵐ u ∂(volume : Measure ℝ), -r < u → inRep (inData P) u = 0 := by
  rw [inRep_inData]
  filter_upwards [Lp.coeFn_smul I ((kapRS (velP P)).toLp 2 volume), (kapRS (velP P)).coeFn_toLp 2 volume]
    with u h1 h2 hu
  rw [h1, Pi.smul_apply, h2, coe_kapRS]
  simp only [kapR, TrackD2.tilt, velP_k_eq_zero h (show -u < r by linarith), zero_mul, smul_zero]

theorem transl_support_above {f : L2R} {r : ℝ} (hf : ∀ᵐ u ∂(volume : Measure ℝ), r < u → f u = 0) (τ : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), r + τ < u → transl τ f u = 0 := by
  filter_upwards [coeFn_transl τ f, TrackB.ae_comp_sub τ hf] with u h1 h2 hu
  rw [h1]
  exact h2 (by linarith)

/-- **At time `τ` the incoming cusp data vanishes above `τ − r`.** -/
theorem inRep_wave_inData_support {P : Profile} {r : ℝ} (h : ∀ u < r, P.k u = 0) (τ : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), -r + τ < u → inRep (wave τ (inData P)) u = 0 := by
  rw [inRep_wave]
  exact transl_support_above (inRep_inData_support h) τ

/-- **Incoming cusp data lies in the incoming subspace of Track B's model**: for `k_P = 0` on `(−∞, 0)` and `τ ≤ 0`,
`inRep (wave τ (inData P)) ∈ DmL2`. -/
theorem inRep_mem_Dm {P : Profile} (h : ∀ u < 0, P.k u = 0) {τ : ℝ} (hτ : τ ≤ 0) :
    inRep (wave τ (inData P)) ∈ TrackB.DmL2 := by
  rw [TrackB.mem_DmL2]
  filter_upwards [inRep_wave_inData_support h τ] with u hu hu0
  exact hu (by linarith)

end RH.WaveSystem.TrackF2
