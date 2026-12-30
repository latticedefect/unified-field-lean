import Vendor.Whole.Dec30.WaveSystem.TrackH2.LineGen

/-!
# Wave system, the `⇒` half, Track H2, module 2: `scat` acts on the resonance exponential by the value of `φ`

**Tree hits used by name** (found-table in module 1).
* `TrackG1/Resonance.lean`: `resF`, `resPhi`, `mSc_eq_phiT`; G1's `inner_resL_scat` is the computation followed here, with
  `φ(s₀)` subtracted inside the integral instead of assumed zero.
* `TrackG1/ExpRes.lean`: `resL`, `resE`, `memLp_resE`, **`Rf_symm_resL`**, `conj_resA`.
* `TrackG1/FourierSide.lean`: `profL`, **`coeFn_Rf_symm_profL`**, `coeFn_MSc`, `sqc_mul_self`.
* `TrackG1/Decay.lean`: `reflT`, `hhat_reflT`, `reflT_supp`. `TrackG1/Orth.lean`: **`inner_scat_eq_zero_of`**,
  `inner_expL_profL`. `TrackF2/TransRep.lean`: `scat`, `scat_apply`, `Rf`, `MSc`.
* Module 1: `resPhi_eq_gen`, **`res_line_eq_zero_gen`**.

**Here.**
* **`inner_resL_sub_profL`**: for every test profile `Q` and `Re s₀ > ½`:
  `⟪resL s₀, scat k_Q⟫ − φ(s₀)⟪resL s₀, k_Q⟫ = (2π)⁻¹ ∫ (φ(½+it) − φ(s₀))/(s₀ − ½ − it) · ĥ_{reflT Q}(½+it) dt`.
  On the Fourier side `scat − φ(s₀)` is multiplication by `φ(½ + it) − φ(s₀)`, and against `Rf⁻¹ resL = (2π)^{−½}/(s̄₀ − ½ + it)`
  this is the difference quotient of `φ` at `s₀`: no pole at `s₀`.
* **`inner_resL_scat_eq`**: for `Re s₀ > ½`, `s₀ ≠ 1`, and every `g ∈ L²(−∞, 0]` with `⟪expL, g⟫ = 0`:
  **`⟪resL s₀, scat g⟫ = φ(s₀) ⟪resL s₀, g⟫`**. The constant is `φ(s₀)` itself, not its conjugate: the inner product is
  conjugate-linear in the first slot and `resL s₀ = 1_{u<0} e^{(s̄₀ − ½)u}`, so `⟪resL s₀, ·⟫` integrates against
  `e^{(s₀ − ½)u}`. Sanity check: for `φ ≡ 1`, `scat = 1` and the constant is `1`.
* `inner_resL_scat_eq_zero_of_phiT`: the case `φ(s₀) = 0` (G1's `res_orth_of`, now for every `Re s₀ > ½`).

**What is not here.** That `⟪resL s₀, g⟫ ≠ 0` for some admissible `g` (module 3); the point `s₀ = 1` (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH2

open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R DmL2)
open RH.WaveSystem.TrackF2 (Rf scat MSc mSc sqc)
open RH.WaveSystem (Profile hhat)
open RH.WaveSystem.TrackG1 (resPhi resF resL resE memLp_resE profL reflT expL)

/-- `⟪resL, scat k⟫ − c⟪resL, k⟫ = ⟪Rf⁻¹ resL, MSc(Rf⁻¹ k) − c Rf⁻¹ k⟫`. -/
theorem inner_sub_fourier (f k : L2R) (c : ℂ) :
    ⟪f, scat k⟫_ℂ - c * ⟪f, k⟫_ℂ = ⟪Rf.symm f, MSc (Rf.symm k) - c • Rf.symm k⟫_ℂ := by
  rw [inner_sub_right, inner_smul_right, LinearIsometryEquiv.inner_map_map, TrackF2.scat_apply]
  congr 1
  calc ⟪f, Rf (MSc (Rf.symm k))⟫_ℂ = ⟪Rf (Rf.symm f), Rf (MSc (Rf.symm k))⟫_ℂ := by
        rw [LinearIsometryEquiv.apply_symm_apply]
    _ = _ := LinearIsometryEquiv.inner_map_map Rf _ _

/-- **On test profiles**: `⟪resL s₀, scat k_Q⟫ − φ(s₀)⟪resL s₀, k_Q⟫ = (2π)⁻¹ ∫ resF s₀ (reflT Q) (½ + it) dt`. -/
theorem inner_resL_sub_profL {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (Q : Profile) :
    ⟪resL s₀ hs₀, scat (profL Q)⟫_ℂ - TrackD2.phiT s₀ * ⟪resL s₀ hs₀, profL Q⟫_ℂ =
      ((2 * π)⁻¹ : ℂ) * ∫ y : ℝ, resF s₀ (reflT Q) (((1 / 2 : ℝ) : ℂ) + y * I) := by
  set c := TrackD2.phiT s₀ with hc
  rw [inner_sub_fourier, TrackG1.Rf_symm_resL, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_resE hs₀).coeFn_toLp,
    Lp.coeFn_sub (MSc (Rf.symm (profL Q))) (c • Rf.symm (profL Q)), TrackG1.coeFn_MSc (Rf.symm (profL Q)),
    Lp.coeFn_smul c (Rf.symm (profL Q)), TrackG1.coeFn_Rf_symm_profL Q] with t h1 hs h2 hsm h3
  have hre : (((1 / 2 : ℝ) : ℂ) + t * I).re = 1 / 2 := by simp
  have hne : ((1 / 2 : ℝ) : ℂ) + t * I ≠ s₀ := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    linarith
  rw [RCLike.inner_apply, h1, hs, Pi.sub_apply, h2, hsm, Pi.smul_apply, h3, smul_eq_mul, resF, resPhi_eq_gen hne,
    TrackG1.hhat_reflT, TrackG1.mSc_eq_phiT, resE, map_mul, sqc, Complex.conj_ofReal, map_inv₀, map_add,
    TrackG1.conj_resA, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hcc := TrackG1.sqc_mul_self (inv_pos.2 Real.two_pi_pos).le
  rw [sqc] at hcc
  push_cast at hcc ⊢
  have e2 : (1 / 2 : ℂ) - (1 / 2 + t * I) = -(t * I) := by ring
  have e3 : s₀ - 1 / 2 + t * -I = s₀ - (1 / 2 + t * I) := by ring
  rw [e2, e3]
  linear_combination ((s₀ - (1 / 2 + t * I))⁻¹ * (TrackD2.phiT (1 / 2 + t * I) - c) * hhat Q (-(t * I))) * hcc

/-- **The scattering identity on the resonance exponential**: for `Re s₀ > ½`, `s₀ ≠ 1`, and `g ∈ L²(−∞, 0]` with
`⟪expL, g⟫ = 0`: `⟪resL s₀, scat g⟫ = φ(s₀) ⟪resL s₀, g⟫`. -/
theorem inner_resL_scat_eq {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1) {g : L2R} (hg : g ∈ DmL2)
    (hc : ⟪expL, g⟫_ℂ = 0) : ⟪resL s₀ hs₀, scat g⟫_ℂ = TrackD2.phiT s₀ * ⟪resL s₀ hs₀, g⟫_ℂ := by
  set c := TrackD2.phiT s₀ with hcdef
  set f₀ : L2R := resL s₀ hs₀ - conj c • scat (resL s₀ hs₀) with hf₀
  have key : ∀ h : L2R, ⟪f₀, scat h⟫_ℂ = ⟪resL s₀ hs₀, scat h⟫_ℂ - c * ⟪resL s₀ hs₀, h⟫_ℂ := by
    intro h
    rw [hf₀, inner_sub_left, inner_smul_left, Complex.conj_conj, LinearIsometryEquiv.inner_map_map]
  have h0 := TrackG1.inner_scat_eq_zero_of f₀ (fun Q hQ hQ0 => ?_) hg hc
  · rw [key, sub_eq_zero] at h0
    exact h0
  · have h1 : hhat (reflT Q) 1 = 0 := by
      rw [TrackG1.hhat_reflT, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, ← TrackG1.inner_expL_profL hQ]
      exact hQ0
    rw [key, inner_resL_sub_profL hs₀, res_line_eq_zero_gen hs₀ hs₀1 (TrackG1.reflT_supp hQ) h1, mul_zero]

/-- The case `φ(s₀) = 0`, for every `Re s₀ > ½`, `s₀ ≠ 1` (G1's `res_orth_of` needs `Re s₀ < 1`). -/
theorem inner_resL_scat_eq_zero_of_phiT {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1)
    (h0 : TrackD2.phiT s₀ = 0) {g : L2R} (hg : g ∈ DmL2) (hc : ⟪expL, g⟫_ℂ = 0) :
    ⟪resL s₀ hs₀, scat g⟫_ℂ = 0 := by
  rw [inner_resL_scat_eq hs₀ hs₀1 hg hc, h0, zero_mul]

end RH.WaveSystem.TrackH2
