import Vendor.Whole.Dec30.WaveSystem.TrackF2.TransRep
import Vendor.Whole.Dec30.WaveSystem.TrackG1.Decay

/-!
# Wave system, layer L5, Track G1, module 5: `⟪f, scat g⟫` on the critical line

**Tree hits used by name** (found-table in module 1).
* `TrackF2/TransRep.lean`: `Rf` (`= FT ∘ dil 2π`), `Rf_apply`, **`scat`**, `scat_apply`, `MSc`, `mSc` (`= uL(−s)`),
  `measurable_mSc`, `norm_mSc`. `TrackF2/Dilation.lean`: `dil`, `dil_dil`, `dil_apply`, `dilIso_eq_one`, `coeFn_dil`,
  `ae_comp_mul`, `sqc`. `TrackF2/Modulation.lean`: `coeFn_mulU`.
* `TrackF2/Outgoing.lean`: `fourierInv_kapS` (the pattern followed here with `σ = 0`).
* `TrackD2/Transform.lean`: `tilt`, `tilt_smooth`, `tilt_compact`; `TrackD2/Parseval.lean`: **`fourier_tilt`**;
  `TrackD2/Contour.lean`: `conjP`, `hhat_conjP`; `TrackD2/PhiStrip.lean`: `phiT`, `phiT_of_ne`.
* `TrackE1/Transform.lean`: `FT`, `uL`. Module 3: `halfT`, `hhat_halfT`, `reflT`, `hhat_reflT`.
* Mathlib: `SchwartzMap.toLp_fourierInv_eq`, `SchwartzMap.fourierInv_coe`, `Real.fourierInv_eq_fourier_neg`,
  `SchwartzMap.coeFn_toLp`, `LinearIsometryEquiv.inner_map_map`, `L2.inner_def`.

**Here.**
* `profS P`, `profL P`: a profile as a Schwartz function and as an element of `L²(ℝ)` (`coeFn_profL`).
* `dil_symm`: `(dil c)⁻¹ = dil c⁻¹`.
* **`coeFn_Rf_symm_profL`**: `(Rf⁻¹ k)(x) = (2π)^{−½} ∫ k(u) e^{ixu} du = (2π)^{−½} ĥ(−ix)`.
* **`inner_scat_profL`**: `⟪k_P, scat k_Q⟫ = (2π)^{−1} ∫ conj ĥ_P(−ix) · φ(½ + ix) · ĥ_Q(−ix) dx`.
* **`inner_scat_profL_line`**: the same as `(2π)^{−1} ∫ φ(½+it) ĥ_{halfT(conj P)}(½+it) ĥ_{reflT Q}(½+it) dt`, the form of
  module 4. F2's convention is confirmed: `conj (Rf⁻¹ f)` continues to the half-plane `Re s > ½` (`s = ½ + it`, `Im t < 0`)
  when `f` lives on `[0, ∞)`, and so does `Rf⁻¹ g` when `g` lives on `(−∞, 0]`; the pole of `φ` at `s = 1` meets
  `ĥ_{reflT Q}(1) = ĥ_Q(−½) = ∫ k_Q(u) e^{u/2} du`, i.e. the constraint `e^{u/2}` falls on `g`, as the plan has it.

**What is not here.** `scat_orth` itself (module 6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open MeasureTheory Set Filter Complex
open scoped Topology Real FourierTransform ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R)
open RH.WaveSystem.TrackF2 (Rf scat MSc mSc dil sqc)
open RH.WaveSystem (Profile hhat)
open RH.Paths.Scattering (phi)

/-! ## 1. Profiles in `L²(ℝ)` -/

/-- A profile as a Schwartz function (`k = k e^{−0·u}`). -/
def profS (P : Profile) : SchwartzMap ℝ ℂ := (TrackD2.tilt_compact P 0).toSchwartzMap (TrackD2.tilt_smooth P 0)

theorem tilt_zero (P : Profile) : TrackD2.tilt P 0 = P.k := by
  funext u
  simp [TrackD2.tilt]

theorem coe_profS (P : Profile) : (profS P : ℝ → ℂ) = P.k := tilt_zero P

/-- A profile as an element of `L²(ℝ)`. -/
def profL (P : Profile) : L2R := (profS P).toLp 2

theorem coeFn_profL (P : Profile) : (profL P : ℝ → ℂ) =ᵐ[volume] P.k := by
  have h := (profS P).coeFn_toLp 2 (volume : Measure ℝ)
  rw [coe_profS] at h
  exact h

/-- `𝓕⁻ k (x) = ĥ(−2πx i)`. -/
theorem fourierInv_profS (P : Profile) (x : ℝ) :
    𝓕⁻ (profS P) x = hhat P (-(((2 * π * x : ℝ) : ℂ) * I)) := by
  rw [SchwartzMap.fourierInv_coe, show ((profS P : ℝ → ℂ)) = TrackD2.tilt P 0 from rfl,
    Real.fourierInv_eq_fourier_neg, TrackD2.fourier_tilt]
  congr 1
  push_cast
  ring

/-! ## 2. `Rf⁻¹` of a profile -/

theorem dil_symm {c : ℝ} (hc : 0 < c) (f : L2R) : (dil c hc).symm f = dil c⁻¹ (inv_pos.2 hc) f := by
  rw [LinearIsometryEquiv.symm_apply_eq, TrackF2.dil_dil, TrackF2.dil_apply]
  exact (TrackF2.dilIso_eq_one _ (mul_inv_cancel₀ hc.ne') f).symm

/-- **`(Rf⁻¹ k)(x) = (2π)^{−½} ĥ(−ix) = (2π)^{−½} ∫ k(u) e^{ixu} du`.** -/
theorem coeFn_Rf_symm_profL (P : Profile) :
    (Rf.symm (profL P) : ℝ → ℂ) =ᵐ[volume] fun x => sqc (2 * π)⁻¹ * hhat P (-((x : ℂ) * I)) := by
  have hpos : (0 : ℝ) < (2 * π)⁻¹ := inv_pos.2 Real.two_pi_pos
  have e1 : Rf.symm (profL P) = dil (2 * π)⁻¹ hpos ((𝓕⁻ (profS P)).toLp 2) := by
    rw [LinearIsometryEquiv.symm_apply_eq, TrackF2.Rf_apply, TrackF2.dil_dil, TrackF2.dil_apply,
      TrackF2.dilIso_eq_one _ (mul_inv_cancel₀ Real.two_pi_pos.ne'), ← SchwartzMap.toLp_fourierInv_eq]
    exact (LinearIsometryEquiv.apply_symm_apply TrackE1.FT (profL P)).symm
  rw [e1]
  filter_upwards [TrackF2.coeFn_dil hpos ((𝓕⁻ (profS P)).toLp 2),
    TrackF2.ae_comp_mul hpos ((𝓕⁻ (profS P)).coeFn_toLp 2 (volume : Measure ℝ))] with x h1 h2
  rw [h1, h2, fourierInv_profS]
  congr 3
  push_cast
  field_simp

theorem coeFn_MSc (G : L2R) : (MSc G : ℝ → ℂ) =ᵐ[volume] fun s => mSc s * G s :=
  TrackF2.coeFn_mulU mSc TrackF2.measurable_mSc TrackF2.norm_mSc G

theorem sqc_mul_self {a : ℝ} (ha : 0 ≤ a) : sqc a * sqc a = (a : ℂ) := by
  rw [sqc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]

/-! ## 3. The inner product -/

/-- **`⟪k_P, scat k_Q⟫ = (2π)^{−1} ∫ conj ĥ_P(−ix) · mSc(x) · ĥ_Q(−ix) dx`**, `mSc(x) = φ(½ + ix)`. -/
theorem inner_scat_profL (P Q : Profile) :
    ⟪profL P, scat (profL Q)⟫_ℂ =
      ((2 * π)⁻¹ : ℂ) * ∫ x : ℝ, conj (hhat P (-((x : ℂ) * I))) * mSc x * hhat Q (-((x : ℂ) * I)) := by
  have e : ⟪profL P, scat (profL Q)⟫_ℂ = ⟪Rf.symm (profL P), MSc (Rf.symm (profL Q))⟫_ℂ := by
    rw [TrackF2.scat_apply]
    calc ⟪profL P, Rf (MSc (Rf.symm (profL Q)))⟫_ℂ
        = ⟪Rf (Rf.symm (profL P)), Rf (MSc (Rf.symm (profL Q)))⟫_ℂ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
      _ = _ := LinearIsometryEquiv.inner_map_map Rf _ _
  rw [e, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_Rf_symm_profL P, coeFn_MSc (Rf.symm (profL Q)), coeFn_Rf_symm_profL Q] with x h1 h2 h3
  rw [RCLike.inner_apply, h1, h2, h3, map_mul, sqc, Complex.conj_ofReal]
  have hcc := sqc_mul_self (inv_pos.2 Real.two_pi_pos).le
  rw [sqc] at hcc
  push_cast at hcc
  linear_combination (conj (hhat P (-((x : ℂ) * I))) * mSc x * hhat Q (-((x : ℂ) * I))) * hcc

theorem mSc_eq {x : ℝ} (hx : x ≠ 0) : mSc x = phi (1 / 2 + x * I) := by
  have e : mSc x = TrackD2.phiT (1 / 2 + x * I) := by
    unfold TrackF2.mSc TrackE1.uL
    congr 1
    push_cast
    ring
  rw [e]
  refine TrackD2.phiT_of_ne fun h => hx ?_
  have := congrArg Complex.im h
  simpa using this

/-- **The inner product in the form of module 4**:
`⟪k_P, scat k_Q⟫ = (2π)^{−1} ∫ φ(½+it) ĥ_{halfT(conj P)}(½+it) ĥ_{reflT Q}(½+it) dt`. -/
theorem inner_scat_profL_line (P Q : Profile) :
    ⟪profL P, scat (profL Q)⟫_ℂ = ((2 * π)⁻¹ : ℂ) *
      ∫ t : ℝ, phi (1 / 2 + t * I) * hhat (halfT (TrackD2.conjP P)) (1 / 2 + t * I) *
        hhat (reflT Q) (1 / 2 + t * I) := by
  rw [inner_scat_profL]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [TrackE1.ae_ne_zero] with t ht
  rw [mSc_eq ht, hhat_halfT, hhat_reflT, TrackD2.hhat_conjP]
  have e1 : conj ((1 / 2 : ℂ) + t * I - 1 / 2) = -((t : ℂ) * I) := by
    rw [add_sub_cancel_left, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have e2 : (1 / 2 : ℂ) - (1 / 2 + t * I) = -((t : ℂ) * I) := by ring
  rw [e1, e2]
  ring

end RH.WaveSystem.TrackG1
