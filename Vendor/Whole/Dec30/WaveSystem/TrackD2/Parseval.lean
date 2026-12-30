import Vendor.Whole.Dec30.WaveSystem.TrackD2.Transform
import Vendor.P2M.Theorems.Thm_Zeta23_paperFT_ofReal_eq_fourier

/-!
# Layer 2c, Track D2, stage 1: Plancherel on the line `Re s = ½`

**Tree hits used by name.**
* `RH.WaveSystem.TrackD2.tilt`, `tilt_smooth`, `tilt_compact`, `paperFT_tilt` (`TrackD2/Transform.lean`): the tilted
  profile `k(u)e^{−σu}`, smooth with compact support, whose paper transform is `hhat` on the line `σ`.
* `Zeta23.paperFT_ofReal_eq_fourier` (`Vendor/P2M/Theorems/Thm_Zeta23_paperFT_ofReal_eq_fourier.lean`):
  `paperFT f s = 𝓕 f (−s/2π)` for real `s`.
* `parseval_translate` (`Vendor/Nov02/LevyEnergy.lean:78`): the template, Mathlib's Schwartz Plancherel
  `SchwartzMap.integral_inner_fourier_fourier` on `HasCompactSupport.toSchwartzMap`.

**Here.**
* **`fourier_tilt`**: `𝓕 (k e^{−σ·}) ξ = hhat P (σ + 2πξ i)`.
* **`parseval_half`**: `∫ conj k_g(u) k_h(u) e^{−u} du = (1/2π) ∫ hhat h (½ + it) conj (hhat g (½ + it)) dt`, the first
  term of `ipLine` read on the critical line: Plancherel for `u ↦ k(u)e^{−u/2}`, whose Fourier transform at `t/2π` is
  `hhat(½ + it)`.

**What is not here.** The second term of `ipLine` (the contour, `TrackD2/Contour.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD2

open Complex MeasureTheory
open scoped ComplexConjugate Real FourierTransform

/-- **The Fourier transform of the tilted profile is the transform on the line**: `𝓕 (k e^{−σ·}) ξ = hhat P (σ + 2πξ i)`. -/
theorem fourier_tilt (P : Profile) (σ ξ : ℝ) :
    𝓕 (tilt P σ) ξ = hhat P ((σ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) := by
  have h := Zeta23.paperFT_ofReal_eq_fourier (tilt P σ) (-(2 * π * ξ))
  have hξ : -(-(2 * π * ξ)) / (2 * π) = ξ := by field_simp
  rw [hξ, paperFT_tilt] at h
  rw [← h, neg_neg]

/-- `conj(k_g(u)e^{−u/2}) · k_h(u)e^{−u/2} = conj k_g(u) · k_h(u) · e^{−u}`. -/
theorem conj_tilt_mul_tilt (g h : Profile) (u : ℝ) :
    conj (tilt g (1 / 2) u) * tilt h (1 / 2) u = conj (g.k u) * h.k u * (Real.exp (-u) : ℂ) := by
  unfold tilt
  rw [map_mul, ← Complex.exp_conj]
  have e1 : conj (-(((1 / 2 : ℝ) : ℂ) * (u : ℂ))) = -(((1 / 2 : ℝ) : ℂ) * (u : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.conj_ofReal]
  rw [e1]
  have e2 : cexp (-(((1 / 2 : ℝ) : ℂ) * (u : ℂ))) * cexp (-(((1 / 2 : ℝ) : ℂ) * (u : ℂ))) =
      (Real.exp (-u) : ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [← e2]
  ring

/-- **Plancherel on the critical line**:
`∫ conj k_g(u) k_h(u) e^{−u} du = (1/2π) ∫ hhat h (½ + it) conj (hhat g (½ + it)) dt`. -/
theorem parseval_half (g h : Profile) :
    ∫ u : ℝ, conj (g.k u) * h.k u * (Real.exp (-u) : ℂ) =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 + t * I)) := by
  set Sg : SchwartzMap ℝ ℂ := (tilt_compact g (1 / 2)).toSchwartzMap (tilt_smooth g (1 / 2)) with hSg
  set Sh : SchwartzMap ℝ ℂ := (tilt_compact h (1 / 2)).toSchwartzMap (tilt_smooth h (1 / 2)) with hSh
  have hP := SchwartzMap.integral_inner_fourier_fourier Sg Sh
  have hSgc : (⇑Sg) = tilt g (1 / 2) := rfl
  have hShc : (⇑Sh) = tilt h (1 / 2) := rfl
  have hL : ∀ ξ : ℝ, inner ℂ ((𝓕 Sg) ξ) ((𝓕 Sh) ξ) =
      (fun t : ℝ => hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 + t * I))) (2 * π * ξ) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hSgc, hShc, fourier_tilt, fourier_tilt,
      RCLike.inner_apply]
    have e : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    simp only [e]
  have hR : ∀ u : ℝ, inner ℂ (Sg u) (Sh u) = conj (g.k u) * h.k u * (Real.exp (-u) : ℂ) := by
    intro u
    rw [RCLike.inner_apply, hSgc, hShc, mul_comm]
    exact conj_tilt_mul_tilt g h u
  simp_rw [hL, hR] at hP
  rw [← hP, Measure.integral_comp_mul_left
    (fun t : ℝ => hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 + t * I))) (2 * π)]
  have hpos : 0 < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos), Complex.real_smul]
  congr 1
  push_cast
  ring

end RH.WaveSystem.TrackD2
