import Vendor.Whole.Dec30.WaveSystem.TrackC2.Truncation
import Vendor.Whole.Dec30.WaveSystem.TrackC1.EveryS
import Vendor.Whole.Dec30.WaveSystem.TrackA.CuspDecay
import Vendor.Whole.Dec21.BilliardBound.Laplace

/-!
# The vertical derivative of the Eisenstein series grows at most polynomially in the cusp

Track C2 of the wave system, layer L2b. The flux of Green's identity at height `Y` involves `∂ᵧE`; Track A bounds `E`, not its
derivatives. Here the derivative is bounded by the smoothing operator: `E*` is a point-pair eigenfunction, so
`E* = hsel(k, s)⁻¹ · op (Phi k) E*` for a profile with `hsel(k, s) ≠ 0`, and `∂ᵧ` falls on the kernel.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec30/WaveSystem/TrackC1/LaplaceEigen.lean` | `exists_hsel_ne`, `prf_of_prof`, `op_Phi_coe` | some smooth profile has `hsel k s ≠ 0`; `op (Phi k) = opk k` |
| `Vendor/Whole/Dec30/WaveSystem/TrackC1/EveryS.lean` | `opk_eisStar`, `contDiffOn_eisStar` | `opk k E*(·, s) = hsel k s · E*(·, s)`; `E*` smooth |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Kernel.lean` | `Prof`, `Phi`, `good_Phi`, `py_Phi_le`, `b1`, `b1_cut` | `y |∂ᵧ Phi| ≤ b1(uu z w)` |
| `Vendor/Whole/Dec21/BilliardBound/Smoothing.lean` | `py_op`, `op_contDiffOn` | `∂ᵧ op Φ F = ∫ F ∂ᵧΦ` |
| `Vendor/Whole/Dec21/BilliardBound/Kernel.lean` | `kernel_mass`, `dist_le_of_uu` | the mass of a cut-off kernel; `uu < 1 ⇒ d ≤ 1` |
| `Vendor/Whole/Dec21/BilliardBound/Laplace.lean` | `locInt_of_continuous` | continuous functions are locally integrable |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/CuspDecay.lean`, `JointContinuity.lean` | `cusp_bound_waves`, `continuous_eisStar_left` | `E*` minus its constant term is `O(√y e^{−2πy})` |
| Mathlib | `UpperHalfPlane.im_le_im_mul_exp_dist` | `Im z ≤ Im w · e^{d(z,w)}` |

**Here.** `Fs s w = E*(w, s)` on `ℂ`; **`py_eisStar_le`**: for `s ∉ {0, ½, 1}` there are `C`, `K` with
`|∂ᵧE*(x + iy, s)| ≤ C y^K` for `y ≥ e`.

**What is not here.** Bounds on `∂ₓ` (not needed: the walls carry no flux, `GreenNeumann.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Topology Real ENNReal
open RH.BilliardBound (px py upper mem_upper hasDerivAt_py op LocInt py_op op_contDiffOn kernel_mass dist_le_of_uu
  locInt_of_continuous uu uu_nonneg)
open RH.GravityLaw.WaveBasis (Prof Phi good_Phi py_Phi_le b1 b1_cut)
open RH.Paths.Scattering (eisStar)
open RH.GravityLaw.ClassicalLimit (hsel opk)

/-- `E*(w, s)` as a function of `w ∈ ℂ`. -/
def Fs (s : ℂ) (w : ℂ) : ℂ := eisStar (ofComplex w) s

theorem Fs_coe (s : ℂ) (z : ℍ) : Fs s z = eisStar z s := by rw [Fs, ofComplex_apply]

/-- **`E*` reproduces itself under a smoothing kernel**, on the upper half plane. -/
theorem Fs_eq_op {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) {k : Prof} (hk : hsel k.f s ≠ 0) {w : ℂ}
    (hw : w ∈ upper) : Fs s w = (hsel k.f s)⁻¹ * op (Phi k) (fun v : ℍ => eisStar v s) w := by
  have e : (w : ℂ) = ((⟨w, hw⟩ : ℍ) : ℂ) := rfl
  rw [e, RH.WaveSystem.TrackC1.op_Phi_coe, RH.WaveSystem.TrackC1.opk_eisStar (RH.WaveSystem.TrackC1.prf_of_prof k) h0 h12 h1, Fs_coe,
    inv_mul_cancel_left₀ hk]

/-- `∂ᵧE* = hsel⁻¹ · ∂ᵧ (op (Phi k) E*)`. -/
theorem py_Fs {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) {k : Prof} (hk : hsel k.f s ≠ 0) {p : ℝ × ℝ}
    (hp : 0 < p.2) : py (Fs s) p = (hsel k.f s)⁻¹ * py (op (Phi k) (fun v : ℍ => eisStar v s)) p := by
  have hloc : LocInt (fun v : ℍ => eisStar v s) := locInt_of_continuous (RH.WaveSystem.TrackA.continuous_eisStar_left h0 h12 h1)
  have hop : ContDiffOn ℝ 1 (op (Phi k) (fun v : ℍ => eisStar v s)) upper := by
    exact_mod_cast op_contDiffOn hloc 1 (good_Phi k)
  have hFs : ContDiffOn ℝ 1 (Fs s) upper := by
    exact_mod_cast RH.WaveSystem.TrackC1.contDiffOn_eisStar h0 h12 h1 1
  have ha := (hasDerivAt_py hop hp p.1).const_mul (hsel k.f s)⁻¹
  have heq : (fun y : ℝ => Fs s (p.1 + y * I)) =ᶠ[𝓝 p.2]
      fun y : ℝ => (hsel k.f s)⁻¹ * op (Phi k) (fun v : ℍ => eisStar v s) (p.1 + y * I) := by
    filter_upwards [lt_mem_nhds hp] with y hy
    exact Fs_eq_op h0 h12 h1 hk (mem_upper hy)
  exact (hasDerivAt_py hFs hp p.1).unique (ha.congr_of_eventuallyEq heq)

/-- `E*` is bounded by a power of the height on the part of the cusp within distance `1` of height `y ≥ e`. -/
theorem eisStar_le_pow {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℍ, 1 ≤ w.im → ‖eisStar w s‖ ≤ C * w.im ^ K := by
  obtain ⟨C, hC, h⟩ := RH.WaveSystem.TrackA.cusp_bound_waves s.re s.re
  set K : ℝ := |s.re| + |1 - s.re|
  refine ⟨C + ‖completedRiemannZeta (2 * s)‖ + ‖completedRiemannZeta (2 * s - 1)‖, K, by positivity, by positivity,
    fun w hw => ?_⟩
  have hb := h w hw s le_rfl le_rfl h0 h12 h1
  have hy0 : 0 < w.im := w.im_pos
  have hK1 : 1 ≤ w.im ^ K := Real.one_le_rpow hw (by positivity)
  have hp1 : ‖(w.im : ℂ) ^ s‖ ≤ w.im ^ K := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow_of_exponent_le hw (le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _)))
  have hp2 : ‖(w.im : ℂ) ^ (1 - s)‖ ≤ w.im ^ K := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    refine Real.rpow_le_rpow_of_exponent_le hw ?_
    simp only [Complex.sub_re, Complex.one_re]
    exact le_trans (le_abs_self _) (le_add_of_nonneg_left (abs_nonneg _))
  have hd : C * Real.sqrt w.im * Real.exp (-(2 * π) * w.im) ≤ C := by
    have := mul_le_mul_of_nonneg_left (sqrt_mul_exp_le_one hw) hC
    linarith [show C * Real.sqrt w.im * Real.exp (-(2 * π) * w.im) =
      C * (Real.sqrt w.im * Real.exp (-(2 * π) * w.im)) by ring]
  calc ‖eisStar w s‖ ≤ ‖eisStar w s - (completedRiemannZeta (2 * s) * (w.im : ℂ) ^ s +
        completedRiemannZeta (2 * s - 1) * (w.im : ℂ) ^ (1 - s))‖ +
        ‖completedRiemannZeta (2 * s) * (w.im : ℂ) ^ s + completedRiemannZeta (2 * s - 1) * (w.im : ℂ) ^ (1 - s)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ C + (‖completedRiemannZeta (2 * s)‖ * w.im ^ K + ‖completedRiemannZeta (2 * s - 1)‖ * w.im ^ K) := by
        gcongr
        · exact hb.trans hd
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          gcongr
    _ ≤ (C + ‖completedRiemannZeta (2 * s)‖ + ‖completedRiemannZeta (2 * s - 1)‖) * w.im ^ K := by
        nlinarith [norm_nonneg (completedRiemannZeta (2 * s)), norm_nonneg (completedRiemannZeta (2 * s - 1))]

/-- **The vertical derivative of `E*` grows at most polynomially in the cusp.** -/
theorem py_Fs_le {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ p : ℝ × ℝ, Real.exp 1 ≤ p.2 → ‖py (Fs s) p‖ ≤ C * p.2 ^ K := by
  obtain ⟨k, hk⟩ := RH.WaveSystem.TrackC1.exists_hsel_ne s
  obtain ⟨A, K, hA, hK, hE⟩ := eisStar_le_pow h0 h12 h1
  obtain ⟨M, hM, hmass⟩ := kernel_mass (b1_cut k)
  have hloc : LocInt (fun v : ℍ => eisStar v s) := locInt_of_continuous (RH.WaveSystem.TrackA.continuous_eisStar_left h0 h12 h1)
  refine ⟨‖(hsel k.f s)⁻¹‖ * (A * Real.exp K) * M.toReal, K, by positivity, hK, fun p hp => ?_⟩
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hp1 : 1 ≤ p.2 := le_trans he1 hp
  have hp0 : 0 < p.2 := by linarith
  set z : ℍ := ⟨p.1 + p.2 * I, by simpa using hp0⟩ with hz
  have hzim : z.im = p.2 := by simp [hz, UpperHalfPlane.im]
  set c : ℝ := A * (Real.exp 1 * p.2) ^ K / p.2 with hcdef
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ w : ℍ, ‖eisStar w s * py (fun z => Phi k (z, w)) p‖ ≤ c * |b1 k (uu z w)| := by
    intro w
    have hb := py_Phi_le k w hp0
    have hb0 : 0 ≤ b1 k (uu z w) := by unfold b1; positivity
    rw [norm_mul]
    rcases lt_or_ge (uu z w) (1 / 100) with hu | hu
    · have hd : dist z w ≤ 1 := dist_le_of_uu (by linarith)
      have hed : Real.exp (dist z w) ≤ Real.exp 1 := Real.exp_le_exp.2 hd
      have hw1 : p.2 ≤ w.im * Real.exp 1 := by
        have := im_le_im_mul_exp_dist z w
        rw [hzim] at this
        exact this.trans (by gcongr)
      have hw2 : w.im ≤ Real.exp 1 * p.2 := by
        have := im_le_im_mul_exp_dist w z
        rw [hzim, dist_comm] at this
        calc w.im ≤ p.2 * Real.exp (dist z w) := this
          _ ≤ p.2 * Real.exp 1 := by gcongr
          _ = Real.exp 1 * p.2 := mul_comm _ _
      have hwge : 1 ≤ w.im := by
        by_contra hlt
        push Not at hlt
        have : w.im * Real.exp 1 < Real.exp 1 := by nlinarith [Real.exp_pos 1]
        linarith
      have hEw : ‖eisStar w s‖ ≤ A * (Real.exp 1 * p.2) ^ K :=
        (hE w hwge).trans (by gcongr)
      have hPy : ‖py (fun z => Phi k (z, w)) p‖ ≤ b1 k (uu z w) / p.2 := by
        rw [le_div_iff₀ hp0, mul_comm]; exact hb
      calc ‖eisStar w s‖ * ‖py (fun z => Phi k (z, w)) p‖ ≤ (A * (Real.exp 1 * p.2) ^ K) * (b1 k (uu z w) / p.2) := by
            gcongr
        _ = c * |b1 k (uu z w)| := by rw [abs_of_nonneg hb0, hcdef]; ring
    · have h0b : b1 k (uu z w) = 0 := (b1_cut k).2 _ hu
      have : ‖py (fun z => Phi k (z, w)) p‖ = 0 := by
        have h2 : p.2 * ‖py (fun z => Phi k (z, w)) p‖ ≤ 0 := by
          have := hb
          rw [show (p.1 + p.2 * I : ℂ) = (z : ℂ) from rfl, h0b] at this
          exact this
        have h3 := norm_nonneg (py (fun z => Phi k (z, w)) p)
        nlinarith
      rw [this, mul_zero]
      positivity
  have hI : ‖∫ w : ℍ, eisStar w s * py (fun z => Phi k (z, w)) p‖ ≤ c * M.toReal := by
    have h1 : ‖∫ w : ℍ, eisStar w s * py (fun z => Phi k (z, w)) p‖ₑ ≤ ENNReal.ofReal c * M := by
      calc _ ≤ ∫⁻ w : ℍ, ‖eisStar w s * py (fun z => Phi k (z, w)) p‖ₑ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ w : ℍ, ENNReal.ofReal c * ENNReal.ofReal |b1 k (uu z w)| := lintegral_mono fun w => by
              rw [← ofReal_norm, ← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hpt w)
        _ = ENNReal.ofReal c * ∫⁻ w : ℍ, ENNReal.ofReal |b1 k (uu z w)| :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal c * M := by gcongr; exact hmass z
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2
  rw [py_Fs h0 h12 h1 hk hp0, norm_mul, py_op (good_Phi k) hloc hp0]
  have hpow : (Real.exp 1 * p.2) ^ K = Real.exp K * p.2 ^ K := by
    rw [Real.mul_rpow (Real.exp_pos 1).le hp0.le, Real.exp_one_rpow]
  have hdiv : c ≤ A * Real.exp K * p.2 ^ K := by
    rw [hcdef, hpow, div_le_iff₀ hp0]
    have : 0 ≤ A * (Real.exp K * p.2 ^ K) := by positivity
    nlinarith
  calc ‖(hsel k.f s)⁻¹‖ * ‖∫ w : ℍ, eisStar w s * py (fun z => Phi k (z, w)) p‖
      ≤ ‖(hsel k.f s)⁻¹‖ * (c * M.toReal) := by gcongr
    _ ≤ ‖(hsel k.f s)⁻¹‖ * ((A * Real.exp K * p.2 ^ K) * M.toReal) := by gcongr
    _ = ‖(hsel k.f s)⁻¹‖ * (A * Real.exp K) * M.toReal * p.2 ^ K := by ring

end RH.WaveSystem.TrackC2
