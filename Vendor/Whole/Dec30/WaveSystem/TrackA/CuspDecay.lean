import Vendor.Whole.Dec30.WaveSystem.TrackA.JointContinuity

/-!
# Track A, 8 (target 1d): in the cusp `E*(z, s)` is its constant term up to `O(√y e^{−2πy})`, uniformly in vertical strips

**Tree hits used by name.** `RH.Paths.Scattering.eisStar`, `phi` (`EisensteinTheta.lean`, `Vendor/Nov01/Scattering.lean`);
`eisStar_split`, `ctPair`, `rPair_Λ`, `mellinConvergent_rTheta` (`TrackA/ThetaPairs.lean`); `norm_rTheta_le_cusp`
(`TrackA/RemainderDomination.lean`); `ctPair_Λ_eq`, `ctWaves` (`TrackA/ConstantTerm.lean`); `rpow_le_rpow_add`
(`TrackA/JointContinuity.lean`). Mathlib: `norm_integral_le_integral_norm`, `setIntegral_mono_on`.

**Here.** `E*(z, s) − Λ_ct(y, s)/2 = Λ_r(z, s)/2 = ½ ∫₀^∞ t^{s−1} rTheta z t dt`, and for `y ≥ 1` the remainder is at most
`√y e^{−2π(y − 1)}` times the remainder at `i`, whose Mellin integrands at `a` and `b` are integrable (a strong pair):
* **`cusp_bound`**: for every vertical strip `a ≤ Re s ≤ b` there is `C` with
  `‖E*(z, s) − Λ_ct(y, s)/2‖ ≤ C √y e^{−2πy}` for all `z` with `y = Im z ≥ 1` (so uniformly in `x`) and all `s` in the strip;
* **`cusp_bound_waves`**: so, off `s = 0, ½, 1`, `‖E*(z, s) − Λ(2s) y^s − Λ(2s − 1) y^{1−s}‖ ≤ C √y e^{−2πy}`;
* `cusp_bound_eis`: and, where `Λ(2s) ≠ 0`, `‖E(z, s) − y^s − φ(s) y^{1−s}‖ ≤ C √y e^{−2πy}/|Λ(2s)|`.

**What it teaches.** High in the cusp the Eisenstein series is its two waves `y^s` and `φ(s) y^{1−s}` plus a remainder of size
`e^{−2πy}`: the first off-axis mode `m = k = ±1` of the lattice, the lightest closed geodesic winding of the torus `ℤ + zℤ`.
The truncated Eisenstein series of Maass–Selberg is therefore square-integrable, the input of layer 2.

**What is not here.** Bounds on derivatives in `z` (the same argument with `∂ₓ`, `∂_y` of the modes), the Maass–Selberg
relations (layer 2b).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering
open UpperHalfPlane hiding I

/-- **1d: the cusp bound**, uniform in `x` and in vertical strips of `s`. -/
theorem cusp_bound (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 ≤ z.im → ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖eisStar z s - (ctPair z.im_pos).Λ s / 2‖ ≤ C * Real.sqrt z.im * rexp (-(2 * π) * z.im) := by
  set R : ℝ → ℂ := rTheta (pt one_pos 0)
  have hA := (mellinConvergent_rTheta (pt one_pos 0) (a : ℂ)).norm
  have hB := (mellinConvergent_rTheta (pt one_pos 0) (b : ℂ)).norm
  set Ma : ℝ := ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((a : ℂ) - 1) • R t‖
  set Mb : ℝ := ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((b : ℂ) - 1) • R t‖
  have hMa : 0 ≤ Ma := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hMb : 0 ≤ Mb := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  refine ⟨(Ma + Mb) * rexp (2 * π) / 2, by positivity, fun z hz s ha hb => ?_⟩
  set K : ℝ := Real.sqrt z.im * rexp (-(2 * π) * (z.im - 1))
  have hK : 0 ≤ K := by positivity
  have key : ‖mellin (rTheta z) s‖ ≤ K * (Ma + Mb) := by
    unfold mellin
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • rTheta z t‖
        ≤ ∫ t in Ioi (0 : ℝ), K * (‖(t : ℂ) ^ ((a : ℂ) - 1) • R t‖ + ‖(t : ℂ) ^ ((b : ℂ) - 1) • R t‖) := by
          refine setIntegral_mono_on (mellinConvergent_rTheta z s).norm ((hA.add hB).const_mul K)
            measurableSet_Ioi fun t (ht : 0 < t) => ?_
          have hR := norm_rTheta_le_cusp z hz ht
          have hpow := rpow_le_rpow_add ht ha hb
          rw [norm_smul, norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
            Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos ht]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
          calc t ^ (s.re - 1) * ‖rTheta z t‖ ≤ (t ^ (a - 1) + t ^ (b - 1)) * (K * ‖R t‖) :=
                mul_le_mul hpow hR (norm_nonneg _) (by positivity)
            _ = K * (t ^ (a - 1) * ‖R t‖ + t ^ (b - 1) * ‖R t‖) := by ring
      _ = K * (Ma + Mb) := by rw [integral_const_mul, integral_add hA hB]
  rw [eisStar_split z s, add_sub_cancel_left, rPair_Λ, norm_div, Complex.norm_ofNat]
  have hexp : rexp (-(2 * π) * (z.im - 1)) = rexp (2 * π) * rexp (-(2 * π) * z.im) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖mellin (rTheta z) s‖ / 2 ≤ K * (Ma + Mb) / 2 := by linarith
    _ = (Ma + Mb) * rexp (2 * π) / 2 * Real.sqrt z.im * rexp (-(2 * π) * z.im) := by
        simp only [K]; rw [hexp]; ring

/-- **The cusp bound against the two waves**, off `s = 0, ½, 1`. -/
theorem cusp_bound_waves (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 ≤ z.im → ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    s ≠ 0 → s ≠ 1 / 2 → s ≠ 1 →
    ‖eisStar z s - (completedRiemannZeta (2 * s) * (z.im : ℂ) ^ s +
      completedRiemannZeta (2 * s - 1) * (z.im : ℂ) ^ (1 - s))‖ ≤ C * Real.sqrt z.im * rexp (-(2 * π) * z.im) := by
  obtain ⟨C, hC, h⟩ := cusp_bound a b
  refine ⟨C, hC, fun z hz s ha hb h0 h12 h1 => ?_⟩
  have e := ctPair_Λ_eq z.im_pos h0 h12 h1
  unfold ctWaves at e
  rw [← e]
  exact h z hz s ha hb

/-- **The cusp bound for `E = E*/Λ(2s)`**: `‖E(z, s) − y^s − φ(s) y^{1−s}‖ ≤ C √y e^{−2πy}/|Λ(2s)|`. -/
theorem cusp_bound_eis (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 ≤ z.im → ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    s ≠ 0 → s ≠ 1 / 2 → s ≠ 1 → completedRiemannZeta (2 * s) ≠ 0 →
    ‖eisStar z s / completedRiemannZeta (2 * s) - ((z.im : ℂ) ^ s + phi s * (z.im : ℂ) ^ (1 - s))‖ ≤
      C * Real.sqrt z.im * rexp (-(2 * π) * z.im) / ‖completedRiemannZeta (2 * s)‖ := by
  obtain ⟨C, hC, h⟩ := cusp_bound_waves a b
  refine ⟨C, hC, fun z hz s ha hb h0 h12 h1 hΛ => ?_⟩
  have e : eisStar z s / completedRiemannZeta (2 * s) - ((z.im : ℂ) ^ s + phi s * (z.im : ℂ) ^ (1 - s)) =
      (eisStar z s - (completedRiemannZeta (2 * s) * (z.im : ℂ) ^ s +
        completedRiemannZeta (2 * s - 1) * (z.im : ℂ) ^ (1 - s))) / completedRiemannZeta (2 * s) := by
    unfold phi
    field_simp
  rw [e, norm_div]
  exact div_le_div_of_nonneg_right (h z hz s ha hb h0 h12 h1) (norm_nonneg _)

end RH.WaveSystem.TrackA
